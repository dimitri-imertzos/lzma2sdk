unit XzDecoder;

{ Native Delphi xz container decoder (port of the logic in XzDec.c / Xz.c).

  TXzBlockHeader    - parsed block header
  TXzBlockDecoder   - push-style decoder for one block: LZMA2 + up to three
                      BCJ/Delta filters, check (CRC32/CRC64/SHA-256), size
                      validation.  Shared by the single- and multi-threaded
                      decoders.
  TXzIndexHash      - accumulates block records to validate the xz index
  TLzInBuffer       - buffered reader over a TStream
  TXzDecoder        - single-threaded pull decoder: Read(Dest, Count)

  Supports concatenated streams and stream padding.  Data after the last
  complete stream that is not another xz stream ends decoding without an
  error (DataAfterEnd = True), like the SDK.  When the input stream is
  seekable, bytes that were read ahead are given back at the end, so the
  input is positioned exactly after the xz data. }

{$IFDEF FPC}{$MODE DELPHI}{$ENDIF}
{$Q-}{$R-}
{$POINTERMATH ON}

interface

uses
  SysUtils, Classes, LzmaTypes, LzmaDecoder, LzmaChecks, LzmaFilters;

const
  XZ_SIG: array[0..5] of Byte = ($FD, Ord('7'), Ord('z'), Ord('X'), Ord('Z'), 0);
  XZ_SIG_SIZE            = 6;
  XZ_STREAM_FLAGS_SIZE   = 2;
  XZ_STREAM_HEADER_SIZE  = 12;
  XZ_STREAM_FOOTER_SIZE  = 12;
  XZ_BLOCK_HEADER_SIZE_MAX = 1024;
  XZ_NUM_FILTERS_MAX     = 4;
  XZ_FILTER_PROPS_SIZE_MAX = 20;
  XZ_BF_NUM_FILTERS_MASK = 3;
  XZ_BF_PACK_SIZE        = 1 shl 6;
  XZ_BF_UNPACK_SIZE      = 1 shl 7;

  XZ_SIZE_UNKNOWN = Int64(-1);

type
  TXzFilterDesc = record
    Id       : UInt64;
    PropsSize: Cardinal;
    Props    : array[0..XZ_FILTER_PROPS_SIZE_MAX - 1] of Byte;
  end;

  TXzBlockHeader = record
    HeaderSize: Cardinal;   // total bytes including size byte and CRC32
    Flags     : Byte;
    PackSize  : Int64;      // XZ_SIZE_UNKNOWN if not stored
    UnpackSize: Int64;      // XZ_SIZE_UNKNOWN if not stored
    NumFilters: Cardinal;
    Filters   : array[0..XZ_NUM_FILTERS_MAX - 1] of TXzFilterDesc;
    function Lzma2Prop: Byte;
    function LzmaOnly: Boolean;   // single LZMA2 filter
  end;

  { Decodes the compressed data of one block. }
  TXzBlockDecoder = class
  private
    FLzma2      : TLzma2Dec;
    FFilters    : array[0..XZ_NUM_FILTERS_MAX - 2] of TXzFilter;  // decode order
    FNumFilters : Integer;
    FBuf        : PByte;
    FBufSize    : SizeT;
    FBufTotal   : SizeT;
    FOutPos     : SizeT;
    FConv       : array[0..XZ_NUM_FILTERS_MAX - 2] of SizeT;
    FLzmaDone   : Boolean;
    FFinished   : Boolean;
    FHeader     : TXzBlockHeader;
    FCheckType  : Cardinal;
    FCheck      : TXzCheck;
    FPackSize   : Int64;
    FUnpackSize : Int64;
    procedure FreeFilters;
    procedure RunFilters(Final: Boolean);
    function  ReadyBytes: SizeT;
  public
    constructor Create;
    destructor  Destroy; override;

    { Prepare for a block.  Raises ELzmaError for unsupported headers. }
    procedure Init(const AHeader: TXzBlockHeader; ACheckType: Cardinal);

    { Feed compressed bytes, receive decompressed bytes.
      SrcLen/DestLen are in/out.  When Finished becomes True the compressed
      data of the block is complete (padding and check follow). }
    function  Code(Dest: PByte; var DestLen: SizeT;
                   Src: PByte; var SrcLen: SizeT): SRes;

    { Validates the stored check value (CheckSize bytes) }
    function  VerifyCheck(Stored: PByte): Boolean;

    function  CheckSize: Cardinal;
    function  PaddingSize: Cardinal;
    function  UnpaddedSize: UInt64;

    property Finished: Boolean read FFinished;
    property PackSize: Int64 read FPackSize;      // compressed bytes consumed
    property UnpackSize: Int64 read FUnpackSize;  // bytes produced
    property Header: TXzBlockHeader read FHeader;
  end;

  { Collects (unpadded size, unpacked size) records to compare a block
    sequence with the xz index, without storing every record. }
  TXzIndexHash = record
    Sha        : TSha256;
    NumBlocks  : UInt64;
    IndexSize  : UInt64;    // size of the records part in bytes
    procedure Init;
    procedure Add(Unpadded, Unpacked: UInt64);
    procedure Final(Digest: PByte);
  end;

  TLzInBuffer = class
  private
    FStream : TStream;
    FBuf    : PByte;
    FSize   : Integer;
    FPos    : Integer;
    FLen    : Integer;
    FEof    : Boolean;
    FTotal  : Int64;      // bytes consumed by the decoder
  public
    constructor Create(AStream: TStream; ASize: Integer = 256 * 1024);
    destructor  Destroy; override;
    function  Fill: Boolean;               // ensures Avail > 0 unless EOF
    function  Avail: Integer; inline;
    function  Data: PByte; inline;
    procedure Skip(N: Integer);
    function  ReadByte(out B: Byte): Boolean;
    function  ReadExact(Dest: PByte; N: Integer): Boolean;
    function  PeekByte(out B: Byte): Boolean;
    { Seeks the underlying stream back over read-ahead bytes, if possible }
    procedure GiveBackUnused;
    property  Eof: Boolean read FEof;
    property  Total: Int64 read FTotal;
    property  Stream: TStream read FStream;
  end;

  TXzDecState = (xdStreamHeader, xdBlockHeader, xdBlock, xdBlockFooter,
                 xdIndex, xdFinished);

  { Single-threaded streaming xz decoder }
  TXzDecoder = class
  private
    FIn          : TLzInBuffer;
    FState       : TXzDecState;
    FStreamFlags : Word;
    FCheckType   : Cardinal;
    FBlock       : TXzBlockDecoder;
    FHash        : TXzIndexHash;
    FNumStreams  : Integer;
    FNumBlocks   : Int64;
    FOutSize     : Int64;
    FDataAfterEnd: Boolean;
    FSingleStream: Boolean;
    procedure ReadStreamHeader;
    procedure ReadBlockHeaderOrIndex;
    procedure ReadBlockFooter;
    procedure ReadIndexAndFooter;
    procedure ReadStreamPadding;
  public
    constructor Create(AInput: TStream; AInBufSize: Integer = 256 * 1024);
    destructor  Destroy; override;
    { Returns number of bytes decoded; 0 at the end of the xz data }
    function Read(Dest: PByte; Count: SizeT): SizeT;
    function GetInSize: Int64;
    property InSize: Int64 read GetInSize;
    property OutSize: Int64 read FOutSize;
    property NumStreams: Integer read FNumStreams;
    property NumBlocks: Int64 read FNumBlocks;
    property DataAfterEnd: Boolean read FDataAfterEnd;
    { Stop after the first stream instead of looking for concatenated ones }
    property SingleStream: Boolean read FSingleStream write FSingleStream;
  end;

{ Variable-length integers used by xz }
function XzReadVarInt(P: PByte; MaxSize: SizeT; out Value: UInt64): Cardinal;
function XzWriteVarInt(Buf: PByte; V: UInt64): Cardinal;

function XzParseStreamHeader(Buf: PByte; out Flags: Word): SRes;
function XzParseBlockHeader(Buf: PByte; out H: TXzBlockHeader): SRes;
function XzBlockFiltersSupported(const H: TXzBlockHeader): Boolean;
{ Footer check: returns True if valid for the given flags and index size }
function XzCheckFooter(Buf: PByte; Flags: Word; IndexSize: UInt64): Boolean;

implementation

{ ---------------------------------------------------------------------------
  Varints, headers
  --------------------------------------------------------------------------- }

function XzReadVarInt(P: PByte; MaxSize: SizeT; out Value: UInt64): Cardinal;
var
  I, Limit: Cardinal;
  B: Cardinal;
begin
  Value := 0;
  if MaxSize > 9 then Limit := 9 else Limit := Cardinal(MaxSize);
  I := 0;
  while I < Limit do
  begin
    B := P[I];
    Value := Value or (UInt64(B and $7F) shl (7 * I));
    Inc(I);
    if (B and $80) = 0 then
    begin
      if (B = 0) and (I <> 1) then
        Exit(0);
      Exit(I);
    end;
  end;
  Result := 0;
end;

function XzWriteVarInt(Buf: PByte; V: UInt64): Cardinal;
begin
  Result := 0;
  repeat
    Buf[Result] := Byte(V) or $80;
    Inc(Result);
    V := V shr 7;
  until V = 0;
  Buf[Result - 1] := Buf[Result - 1] and $7F;
end;

function XzParseStreamHeader(Buf: PByte; out Flags: Word): SRes;
var
  I: Integer;
begin
  for I := 0 to XZ_SIG_SIZE - 1 do
    if Buf[I] <> XZ_SIG[I] then
      Exit(SZ_ERROR_NO_ARCHIVE);
  Flags := (Word(Buf[6]) shl 8) or Buf[7];
  if CrcCalc(Buf + XZ_SIG_SIZE, XZ_STREAM_FLAGS_SIZE) <> GetUi32(Buf + 8) then
    Exit(SZ_ERROR_NO_ARCHIVE);
  if Flags > $F then
    Exit(SZ_ERROR_UNSUPPORTED);
  Result := SZ_OK;
end;

function XzCheckFooter(Buf: PByte; Flags: Word; IndexSize: UInt64): Boolean;
begin
  Result := (IndexSize = ((UInt64(GetUi32(Buf + 4)) + 1) shl 2)) and
            (GetUi32(Buf) = CrcCalc(Buf + 4, 6)) and
            (Flags = ((Word(Buf[8]) shl 8) or Buf[9])) and
            (Buf[10] = Ord('Y')) and (Buf[11] = Ord('Z'));
end;

function XzParseBlockHeader(Buf: PByte; out H: TXzBlockHeader): SRes;
var
  Pos, HeaderSize, I, S: Cardinal;
  V, Size: UInt64;
begin
  FillChar(H, SizeOf(H), 0);
  HeaderSize := Cardinal(Buf[0]) shl 2;   // without the 4-byte CRC
  if HeaderSize = 0 then
    Exit(SZ_ERROR_ARCHIVE);
  H.HeaderSize := HeaderSize + 4;
  if CrcCalc(Buf, HeaderSize) <> GetUi32(Buf + HeaderSize) then
    Exit(SZ_ERROR_ARCHIVE);

  Pos := 1;
  H.Flags := Buf[Pos];
  Inc(Pos);

  H.PackSize := XZ_SIZE_UNKNOWN;
  if (H.Flags and XZ_BF_PACK_SIZE) <> 0 then
  begin
    S := XzReadVarInt(Buf + Pos, HeaderSize - Pos, V);
    if S = 0 then Exit(SZ_ERROR_ARCHIVE);
    Inc(Pos, S);
    if (V = 0) or (V + HeaderSize >= UInt64(1) shl 63) then
      Exit(SZ_ERROR_ARCHIVE);
    H.PackSize := Int64(V);
  end;

  H.UnpackSize := XZ_SIZE_UNKNOWN;
  if (H.Flags and XZ_BF_UNPACK_SIZE) <> 0 then
  begin
    S := XzReadVarInt(Buf + Pos, HeaderSize - Pos, V);
    if S = 0 then Exit(SZ_ERROR_ARCHIVE);
    Inc(Pos, S);
    if V >= UInt64(1) shl 63 then
      Exit(SZ_ERROR_ARCHIVE);
    H.UnpackSize := Int64(V);
  end;

  H.NumFilters := (H.Flags and XZ_BF_NUM_FILTERS_MASK) + 1;
  for I := 0 to H.NumFilters - 1 do
  begin
    S := XzReadVarInt(Buf + Pos, HeaderSize - Pos, H.Filters[I].Id);
    if S = 0 then Exit(SZ_ERROR_ARCHIVE);
    Inc(Pos, S);
    S := XzReadVarInt(Buf + Pos, HeaderSize - Pos, Size);
    if S = 0 then Exit(SZ_ERROR_ARCHIVE);
    Inc(Pos, S);
    if (Size > HeaderSize - Pos) or (Size > XZ_FILTER_PROPS_SIZE_MAX) then
      Exit(SZ_ERROR_ARCHIVE);
    H.Filters[I].PropsSize := Cardinal(Size);
    if Size > 0 then
      Move(Buf[Pos], H.Filters[I].Props[0], Size);
    Inc(Pos, Cardinal(Size));
  end;

  if (H.Flags and not (XZ_BF_NUM_FILTERS_MASK or XZ_BF_PACK_SIZE or XZ_BF_UNPACK_SIZE)) <> 0 then
    Exit(SZ_ERROR_UNSUPPORTED);

  while Pos < HeaderSize do
  begin
    if Buf[Pos] <> 0 then
      Exit(SZ_ERROR_ARCHIVE);
    Inc(Pos);
  end;
  Result := SZ_OK;
end;

function XzBlockFiltersSupported(const H: TXzBlockHeader): Boolean;
var
  I, Last: Integer;
begin
  Last := H.NumFilters - 1;
  with H.Filters[Last] do
    if (Id <> XZ_ID_LZMA2) or (PropsSize <> 1) or (Props[0] > 40) then
      Exit(False);
  for I := 0 to Last - 1 do
    if XzFilterCheckProps(H.Filters[I].Id, @H.Filters[I].Props[0],
                          H.Filters[I].PropsSize) <> SZ_OK then
      Exit(False);
  Result := True;
end;

function TXzBlockHeader.Lzma2Prop: Byte;
begin
  Result := Filters[NumFilters - 1].Props[0];
end;

function TXzBlockHeader.LzmaOnly: Boolean;
begin
  Result := NumFilters = 1;
end;

{ ---------------------------------------------------------------------------
  TXzBlockDecoder
  --------------------------------------------------------------------------- }

const
  FILTER_BUF_SIZE = 64 * 1024;

constructor TXzBlockDecoder.Create;
begin
  inherited Create;
  FLzma2 := TLzma2Dec.Create;
end;

destructor TXzBlockDecoder.Destroy;
begin
  FreeFilters;
  if FBuf <> nil then
    FreeMem(FBuf);
  FLzma2.Free;
  inherited;
end;

procedure TXzBlockDecoder.FreeFilters;
var
  I: Integer;
begin
  for I := 0 to FNumFilters - 1 do
    FreeAndNil(FFilters[I]);
  FNumFilters := 0;
end;

procedure TXzBlockDecoder.Init(const AHeader: TXzBlockHeader; ACheckType: Cardinal);
var
  I: Integer;
  F: Integer;
begin
  if not XzBlockFiltersSupported(AHeader) then
    LzmaRaise(SZ_ERROR_UNSUPPORTED, 'xz block filters');
  FHeader := AHeader;
  FCheckType := ACheckType;

  FreeFilters;
  { header lists filters in encoding order; LZMA2 is last.
    Decoding applies them in reverse: LZMA2 first, then filter[n-2] ... [0] }
  F := 0;
  for I := Integer(AHeader.NumFilters) - 2 downto 0 do
  begin
    FFilters[F] := TXzFilter.Create(AHeader.Filters[I].Id,
      @AHeader.Filters[I].Props[0], AHeader.Filters[I].PropsSize, False);
    FConv[F] := 0;
    Inc(F);
  end;
  FNumFilters := F;
  if (FNumFilters > 0) and (FBuf = nil) then
  begin
    GetMem(FBuf, FILTER_BUF_SIZE);
    FBufSize := FILTER_BUF_SIZE;
  end;
  FBufTotal := 0;
  FOutPos := 0;

  LzmaCheck(FLzma2.Allocate(AHeader.Lzma2Prop), 'xz lzma2');
  if AHeader.UnpackSize <> XZ_SIZE_UNKNOWN then
    FLzma2.LimitDicToOutputSize(UInt64(AHeader.UnpackSize));
  FLzma2.Init;

  FCheck.Init(ACheckType);
  FLzmaDone := False;
  FFinished := False;
  FPackSize := 0;
  FUnpackSize := 0;
end;

function TXzBlockDecoder.ReadyBytes: SizeT;
begin
  Result := FConv[FNumFilters - 1] - FOutPos;
end;

procedure TXzBlockDecoder.RunFilters(Final: Boolean);
var
  K: Integer;
  Start, Limit, P: SizeT;
begin
  for K := 0 to FNumFilters - 1 do
  begin
    Start := FConv[K];
    if K = 0 then Limit := FBufTotal else Limit := FConv[K - 1];
    if Start < Limit then
    begin
      P := FFilters[K].Convert(FBuf + Start, Limit - Start);
      Inc(Start, P);
      if Final then
        Start := Limit;   // remaining tail passes through unconverted
      FConv[K] := Start;
    end;
  end;
end;

function TXzBlockDecoder.Code(Dest: PByte; var DestLen: SizeT;
  Src: PByte; var SrcLen: SizeT): SRes;
var
  DestRem, SrcRem, InCur, OutCur, N, Shift: SizeT;
  St: TLzmaStatus;
  Res: SRes;
  K: Integer;
  OrigDest: PByte;
begin
  DestRem := DestLen;
  SrcRem := SrcLen;
  DestLen := 0;
  SrcLen := 0;
  OrigDest := Dest;
  Result := SZ_OK;

  if FFinished then
    Exit;

  if FNumFilters = 0 then
  begin
    { LZMA2 decodes straight into the caller buffer }
    while (DestRem > 0) and not FLzmaDone do
    begin
      InCur := SrcRem;
      if (FHeader.PackSize <> XZ_SIZE_UNKNOWN) and
         (UInt64(InCur) > UInt64(FHeader.PackSize - FPackSize)) then
        InCur := SizeT(FHeader.PackSize - FPackSize);
      OutCur := DestRem;
      Res := FLzma2.DecodeToBuf(Dest, OutCur, Src, InCur, lfAny, St);
      Inc(Src, InCur); Dec(SrcRem, InCur); Inc(SrcLen, InCur);
      Inc(FPackSize, InCur);
      Inc(Dest, OutCur); Dec(DestRem, OutCur); Inc(DestLen, OutCur);
      Inc(FUnpackSize, OutCur);
      if Res <> SZ_OK then
        Exit(Res);
      if St = lsFinishedWithMark then
        FLzmaDone := True
      else if (InCur = 0) and (OutCur = 0) then
        Break;   // needs more input
    end;
    if FLzmaDone then
      FFinished := True;
  end
  else
  begin
    while DestRem > 0 do
    begin
      N := ReadyBytes;
      if N > 0 then
      begin
        if N > DestRem then N := DestRem;
        Move((FBuf + FOutPos)^, Dest^, N);
        Inc(FOutPos, N);
        Inc(Dest, N); Dec(DestRem, N); Inc(DestLen, N);
        Inc(FUnpackSize, N);
        Continue;
      end;

      { compact the buffer }
      if FOutPos > 0 then
      begin
        Shift := FOutPos;
        if FBufTotal > Shift then
          Move((FBuf + Shift)^, FBuf^, FBufTotal - Shift);
        Dec(FBufTotal, Shift);
        for K := 0 to FNumFilters - 1 do
          Dec(FConv[K], Shift);
        FOutPos := 0;
      end;

      if FLzmaDone then
      begin
        if FBufTotal = 0 then
        begin
          FFinished := True;
          Break;
        end;
        RunFilters(True);
        Continue;
      end;

      { decode more LZMA2 data into the filter buffer }
      InCur := SrcRem;
      if (FHeader.PackSize <> XZ_SIZE_UNKNOWN) and
         (UInt64(InCur) > UInt64(FHeader.PackSize - FPackSize)) then
        InCur := SizeT(FHeader.PackSize - FPackSize);
      OutCur := FBufSize - FBufTotal;
      Res := FLzma2.DecodeToBuf(FBuf + FBufTotal, OutCur, Src, InCur, lfAny, St);
      Inc(Src, InCur); Dec(SrcRem, InCur); Inc(SrcLen, InCur);
      Inc(FPackSize, InCur);
      Inc(FBufTotal, OutCur);
      if Res <> SZ_OK then
        Exit(Res);
      if St = lsFinishedWithMark then
        FLzmaDone := True;
      if OutCur > 0 then
        RunFilters(False)
      else if (InCur = 0) and not FLzmaDone then
        Break;  // needs more input
    end;
  end;

  if DestLen > 0 then
    FCheck.Update(OrigDest, DestLen);

  { size validation }
  if (FHeader.UnpackSize <> XZ_SIZE_UNKNOWN) and (FUnpackSize > FHeader.UnpackSize) then
    Exit(SZ_ERROR_DATA);
  if FHeader.PackSize <> XZ_SIZE_UNKNOWN then
  begin
    if (FPackSize = FHeader.PackSize) and not FLzmaDone then
      Exit(SZ_ERROR_DATA);
  end;
  if FFinished then
  begin
    if (FHeader.PackSize <> XZ_SIZE_UNKNOWN) and (FPackSize <> FHeader.PackSize) then
      Exit(SZ_ERROR_DATA);
    if (FHeader.UnpackSize <> XZ_SIZE_UNKNOWN) and (FUnpackSize <> FHeader.UnpackSize) then
      Exit(SZ_ERROR_DATA);
  end;
end;

function TXzBlockDecoder.CheckSize: Cardinal;
begin
  Result := XzCheckSize(FCheckType);
end;

function TXzBlockDecoder.PaddingSize: Cardinal;
begin
  Result := Cardinal((4 - (FPackSize and 3)) and 3);
end;

function TXzBlockDecoder.UnpaddedSize: UInt64;
begin
  Result := UInt64(FHeader.HeaderSize) + UInt64(FPackSize) + CheckSize;
end;

function TXzBlockDecoder.VerifyCheck(Stored: PByte): Boolean;
var
  Digest: array[0..XZ_CHECK_SIZE_MAX - 1] of Byte;
  N: Cardinal;
begin
  N := FCheck.Final(@Digest[0]);
  if N = 0 then
    Exit(True);   // unknown check type: cannot verify (same as SDK)
  Result := CompareMem(@Digest[0], Stored, N);
end;

{ ---------------------------------------------------------------------------
  TXzIndexHash
  --------------------------------------------------------------------------- }

procedure TXzIndexHash.Init;
begin
  Sha.Init;
  NumBlocks := 0;
  IndexSize := 0;
end;

procedure TXzIndexHash.Add(Unpadded, Unpacked: UInt64);
var
  Temp: array[0..31] of Byte;
  N: Cardinal;
begin
  N := XzWriteVarInt(@Temp[0], Unpadded);
  Inc(N, XzWriteVarInt(@Temp[N], Unpacked));
  Sha.Update(@Temp[0], N);
  Inc(IndexSize, N);
  Inc(NumBlocks);
end;

procedure TXzIndexHash.Final(Digest: PByte);
begin
  Sha.Final(Digest);
end;

{ ---------------------------------------------------------------------------
  TLzInBuffer
  --------------------------------------------------------------------------- }

constructor TLzInBuffer.Create(AStream: TStream; ASize: Integer);
begin
  inherited Create;
  FStream := AStream;
  if ASize < 4096 then ASize := 4096;
  FSize := ASize;
  GetMem(FBuf, FSize);
end;

destructor TLzInBuffer.Destroy;
begin
  FreeMem(FBuf);
  inherited;
end;

function TLzInBuffer.Avail: Integer;
begin
  Result := FLen - FPos;
end;

function TLzInBuffer.Data: PByte;
begin
  Result := FBuf + FPos;
end;

function TLzInBuffer.Fill: Boolean;
var
  Got: Integer;
begin
  if FPos < FLen then
    Exit(True);
  FPos := 0;
  FLen := 0;
  if FEof then
    Exit(False);
  Got := FStream.Read(FBuf^, FSize);
  if Got <= 0 then
  begin
    FEof := True;
    Exit(False);
  end;
  FLen := Got;
  Result := True;
end;

procedure TLzInBuffer.Skip(N: Integer);
begin
  Inc(FPos, N);
  Inc(FTotal, N);
end;

function TLzInBuffer.ReadByte(out B: Byte): Boolean;
begin
  if not Fill then
    Exit(False);
  B := FBuf[FPos];
  Inc(FPos);
  Inc(FTotal);
  Result := True;
end;

function TLzInBuffer.PeekByte(out B: Byte): Boolean;
begin
  if not Fill then
    Exit(False);
  B := FBuf[FPos];
  Result := True;
end;

function TLzInBuffer.ReadExact(Dest: PByte; N: Integer): Boolean;
var
  C: Integer;
begin
  while N > 0 do
  begin
    if not Fill then
      Exit(False);
    C := FLen - FPos;
    if C > N then C := N;
    Move(FBuf[FPos], Dest^, C);
    Inc(FPos, C);
    Inc(FTotal, C);
    Inc(Dest, C);
    Dec(N, C);
  end;
  Result := True;
end;

procedure TLzInBuffer.GiveBackUnused;
var
  Unused: Integer;
begin
  Unused := FLen - FPos;
  if Unused <= 0 then Exit;
  try
    FStream.Seek(-Int64(Unused), soCurrent);
    FLen := FPos;
  except
    { non-seekable input: nothing we can do, bytes stay consumed }
  end;
end;

{ ---------------------------------------------------------------------------
  TXzDecoder
  --------------------------------------------------------------------------- }

constructor TXzDecoder.Create(AInput: TStream; AInBufSize: Integer);
begin
  inherited Create;
  FIn := TLzInBuffer.Create(AInput, AInBufSize);
  FBlock := TXzBlockDecoder.Create;
  FState := xdStreamHeader;
end;

destructor TXzDecoder.Destroy;
begin
  FBlock.Free;
  FIn.Free;
  inherited;
end;

procedure TXzDecoder.ReadStreamHeader;
var
  Buf: array[0..XZ_STREAM_HEADER_SIZE - 1] of Byte;
  Res: SRes;
begin
  if not FIn.ReadExact(@Buf[0], XZ_STREAM_HEADER_SIZE) then
  begin
    if FNumStreams = 0 then
      LzmaRaise(SZ_ERROR_NO_ARCHIVE, 'xz');
    LzmaRaise(SZ_ERROR_INPUT_EOF, 'xz stream header');
  end;
  Res := XzParseStreamHeader(@Buf[0], FStreamFlags);
  LzmaCheck(Res, 'xz stream header');
  FCheckType := FStreamFlags and $F;
  Inc(FNumStreams);
  FHash.Init;
  FState := xdBlockHeader;
end;

procedure TXzDecoder.ReadBlockHeaderOrIndex;
var
  Buf: array[0..XZ_BLOCK_HEADER_SIZE_MAX - 1] of Byte;
  H: TXzBlockHeader;
  Size: Integer;
begin
  if not FIn.ReadByte(Buf[0]) then
    LzmaRaise(SZ_ERROR_INPUT_EOF, 'xz block header');
  if Buf[0] = 0 then
  begin
    FState := xdIndex;
    Exit;
  end;
  Size := (Integer(Buf[0]) + 1) shl 2;
  if not FIn.ReadExact(@Buf[1], Size - 1) then
    LzmaRaise(SZ_ERROR_INPUT_EOF, 'xz block header');
  LzmaCheck(XzParseBlockHeader(@Buf[0], H), 'xz block header');
  FBlock.Init(H, FCheckType);
  Inc(FNumBlocks);
  FState := xdBlock;
end;

procedure TXzDecoder.ReadBlockFooter;
var
  Pad: Cardinal;
  B: Byte;
  Check: array[0..XZ_CHECK_SIZE_MAX - 1] of Byte;
  CS: Cardinal;
begin
  Pad := FBlock.PaddingSize;
  while Pad > 0 do
  begin
    if not FIn.ReadByte(B) then
      LzmaRaise(SZ_ERROR_INPUT_EOF, 'xz block padding');
    if B <> 0 then
      LzmaRaise(SZ_ERROR_DATA, 'xz block padding');
    Dec(Pad);
  end;
  CS := FBlock.CheckSize;
  if CS > 0 then
  begin
    if not FIn.ReadExact(@Check[0], CS) then
      LzmaRaise(SZ_ERROR_INPUT_EOF, 'xz block check');
    if not FBlock.VerifyCheck(@Check[0]) then
      LzmaRaise(SZ_ERROR_CRC, 'xz block check');
  end;
  FHash.Add(FBlock.UnpaddedSize, UInt64(FBlock.UnpackSize));
  FState := xdBlockHeader;
end;

procedure TXzDecoder.ReadIndexAndFooter;
var
  Crc: UInt32;
  IndexSize: UInt64;
  B: Byte;
  Tmp: array[0..15] of Byte;
  Footer: array[0..XZ_STREAM_FOOTER_SIZE - 1] of Byte;
  Count, I, Unpadded, Unpacked: UInt64;
  Hash2: TXzIndexHash;
  D1, D2: array[0..31] of Byte;

  function ReadVli(out V: UInt64): Boolean;
  var
    N: Integer;
  begin
    N := 0;
    repeat
      if (N >= 9) or not FIn.ReadByte(Tmp[N]) then
        Exit(False);
      Inc(N);
    until (Tmp[N - 1] and $80) = 0;
    Result := XzReadVarInt(@Tmp[0], N, V) = Cardinal(N);
    if Result then
    begin
      Crc := CrcUpdate(Crc, @Tmp[0], N);
      Inc(IndexSize, N);
    end;
  end;

begin
  { the 0x00 indicator byte was already consumed }
  Tmp[0] := 0;
  Crc := CrcUpdate(CRC_INIT_VAL, @Tmp[0], 1);
  IndexSize := 1;

  if not ReadVli(Count) then
    LzmaRaise(SZ_ERROR_ARCHIVE, 'xz index');
  if Count <> FHash.NumBlocks then
    LzmaRaise(SZ_ERROR_ARCHIVE, 'xz index (block count)');

  Hash2.Init;
  I := 0;
  while I < Count do
  begin
    if not ReadVli(Unpadded) or not ReadVli(Unpacked) then
      LzmaRaise(SZ_ERROR_ARCHIVE, 'xz index');
    Hash2.Add(Unpadded, Unpacked);
    Inc(I);
  end;
  FHash.Final(@D1[0]);
  Hash2.Final(@D2[0]);
  if not CompareMem(@D1[0], @D2[0], 32) then
    LzmaRaise(SZ_ERROR_ARCHIVE, 'xz index (records)');

  while (IndexSize and 3) <> 0 do
  begin
    if not FIn.ReadByte(B) then
      LzmaRaise(SZ_ERROR_INPUT_EOF, 'xz index');
    if B <> 0 then
      LzmaRaise(SZ_ERROR_ARCHIVE, 'xz index padding');
    Crc := CrcUpdate(Crc, @B, 1);
    Inc(IndexSize);
  end;

  if not FIn.ReadExact(@Tmp[0], 4) then
    LzmaRaise(SZ_ERROR_INPUT_EOF, 'xz index');
  if GetUi32(@Tmp[0]) <> (Crc xor CRC_INIT_VAL) then
    LzmaRaise(SZ_ERROR_CRC, 'xz index');
  Inc(IndexSize, 4);

  if not FIn.ReadExact(@Footer[0], XZ_STREAM_FOOTER_SIZE) then
    LzmaRaise(SZ_ERROR_INPUT_EOF, 'xz stream footer');
  if not XzCheckFooter(@Footer[0], FStreamFlags, IndexSize) then
    LzmaRaise(SZ_ERROR_ARCHIVE, 'xz stream footer');
end;

procedure TXzDecoder.ReadStreamPadding;
var
  B: Byte;
  Pad: Integer;
begin
  { zero padding in multiples of 4, then EOF, another stream, or foreign data }
  if FSingleStream then
  begin
    FState := xdFinished;
    FIn.GiveBackUnused;
    Exit;
  end;
  Pad := 0;
  while FIn.PeekByte(B) and (B = 0) do
  begin
    FIn.Skip(1);
    Inc(Pad);
  end;
  if not FIn.PeekByte(B) then
  begin
    { EOF }
    if (Pad and 3) <> 0 then
      LzmaRaise(SZ_ERROR_DATA, 'xz stream padding');
    FState := xdFinished;
    Exit;
  end;
  if ((Pad and 3) = 0) and (B = XZ_SIG[0]) then
  begin
    FState := xdStreamHeader;
    Exit;
  end;
  { not an xz stream: stop here, leave the rest to the caller }
  FDataAfterEnd := True;
  FState := xdFinished;
  FIn.GiveBackUnused;
end;

function TXzDecoder.GetInSize: Int64;
begin
  Result := FIn.Total;
end;

function TXzDecoder.Read(Dest: PByte; Count: SizeT): SizeT;
var
  InLen, OutLen: SizeT;
  Res: SRes;
begin
  Result := 0;
  while (Count > 0) and (FState <> xdFinished) do
  begin
    case FState of
      xdStreamHeader:
        ReadStreamHeader;
      xdBlockHeader:
        ReadBlockHeaderOrIndex;
      xdBlock:
        begin
          FIn.Fill;
          InLen := FIn.Avail;
          OutLen := Count;
          Res := FBlock.Code(Dest, OutLen, FIn.Data, InLen);
          FIn.Skip(InLen);
          Inc(Dest, OutLen);
          Dec(Count, OutLen);
          Inc(Result, OutLen);
          Inc(FOutSize, OutLen);
          LzmaCheck(Res, 'xz block');
          if FBlock.Finished then
            FState := xdBlockFooter
          else if (InLen = 0) and (OutLen = 0) then
          begin
            if FIn.Eof then
              LzmaRaise(SZ_ERROR_INPUT_EOF, 'xz block');
            if FIn.Avail > 0 then
              LzmaRaise(SZ_ERROR_FAIL, 'xz block (no progress)');
          end;
        end;
      xdBlockFooter:
        ReadBlockFooter;
      xdIndex:
        begin
          ReadIndexAndFooter;
          ReadStreamPadding;
        end;
    end;
  end;
end;

end.
