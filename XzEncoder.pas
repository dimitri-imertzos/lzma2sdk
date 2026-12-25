unit XzEncoder;

{ Native Delphi port of XzEnc.c (LZMA SDK 24.x).

  TXzEncProps   same fields/normalisation as CXzProps
  TXzEncoder    complete xz stream encoder:
                  Encode(Out, Reader)   pull mode, single- or multi-threaded
                  BeginStream / Write / EndStream for push mode (used by
                  TXZCompressStream) with the same output.
  Filters: one optional BCJ/Delta filter before LZMA2, like the SDK. }

{$IFDEF FPC}{$MODE DELPHI}{$ENDIF}
{$Q-}{$R-}
{$POINTERMATH ON}

interface

uses
  SysUtils, Classes, LzmaTypes, LzmaMatchFinder, LzmaEncoder, Lzma2Encoder,
  LzmaChecks, LzmaFilters, LzmaMtEncoder;

const
  XZ_PROPS_BLOCK_SIZE_AUTO  = UInt64(0);
  XZ_PROPS_BLOCK_SIZE_SOLID = UInt64($FFFFFFFFFFFFFFFF);
  XZ_BLOCK_HEADER_SIZE_MAX_ENC = 1024;

type
  TXzFilterProps = record
    Id       : UInt32;    // 0 = none, XZ_ID_X86, XZ_ID_Delta, ...
    Delta    : UInt32;    // for Delta: distance 1..256
    Ip       : UInt32;    // BCJ start offset
    IpDefined: UInt32;    // <> 0: Ip is written to the filter props
    procedure Init;
  end;

  TXzEncProps = record
    Lzma2Props             : TLzma2EncProps;
    FilterProps            : TXzFilterProps;
    CheckId                : Cardinal;
    NumThreadGroups        : Cardinal;   // compatibility, not used
    BlockSize              : UInt64;
    NumBlockThreads_Reduced: Integer;
    NumBlockThreads_Max    : Integer;
    NumTotalThreads        : Integer;
    ForceWriteSizesInHeader: Integer;
    ReduceSize             : UInt64;
    procedure Init;
    procedure Normalize;
  end;

  TXzEncBlockInfo = TMtEncBlockInfo;

  { CLzma2WithFilters + Xz_CompressBlock }
  TXzBlockCoder = class
  private
    FLzma2       : TLzma2Encoder;
    { check input stream }
    FCheck       : TXzCheck;
    FCheckReader : TLzInputReader;
    FCheckData   : PByte;
    FCheckLimit  : UInt64;
    FCheckDone   : UInt64;
    FCheckEof    : Boolean;
    { filter input stream }
    FFilter      : TXzFilter;
    FFiltBuf     : PByte;
    FFiltPos     : SizeT;
    FFiltConv    : SizeT;
    FFiltTotal   : SizeT;
    FFiltSrcEnd  : Boolean;
    { size output stream }
    FOutReal     : TLzOutStream;
    FOutBuf      : PByte;
    FOutLimit    : SizeT;
    FOutDone     : UInt64;
    function CheckRead(Buf: PByte; Size: SizeT): SizeT;
    function FilterRead(Buf: PByte; Size: SizeT): SizeT;
    function SizeWrite(Data: PByte; Size: SizeT): Boolean;
  public
    constructor Create;
    destructor  Destroy; override;
    { Stream mode: OutStream <> nil, header without sizes written first.
      Buffer mode: OutStream = nil, OutBufHeader receives the header with
      sizes, OutBufData the data. Reader = nil means InBuf/InBufSize. }
    function CompressBlock(OutStream: TLzOutStream; OutBufHeader: PByte;
      OutBufData: PByte; OutBufDataLimit: SizeT;
      Reader: TLzInputReader; InBuf: PByte; InBufSize: SizeT;
      const Props: TXzEncProps; out InStreamFinished: Boolean;
      out BlockSizes: TXzEncBlockInfo): SRes;
  end;

  TXzEncoder = class
  private
    FProps       : TXzEncProps;
    FIndex       : TBytes;
    FIndexSize   : SizeT;
    FNumBlocks   : UInt64;
    FCoders      : array[0..MTCODER_THREADS_MAX - 1] of TXzBlockCoder;
    FOut         : TLzOutStream;
    FMt          : TLzmaMtEncoder;
    FPipeBuf     : TBytes;
    procedure AddIndexRecord(UnpackSize, TotalSize: UInt64);
    function  WriteHeader(Out_: TLzOutStream): SRes;
    function  WriteFooter(Out_: TLzOutStream): SRes;
    procedure MtCode(Worker: Integer; Src: PByte; SrcLen: SizeT;
      var Dest: TBytes; var DestLen: SizeT; var Info: TMtEncBlockInfo);
    procedure MtWrite(const Dest: TBytes; DestLen: SizeT; const Info: TMtEncBlockInfo);
    function  Coder(Index: Integer): TXzBlockCoder;
  public
    constructor Create;
    destructor  Destroy; override;
    function  SetProps(const Props: TXzEncProps): SRes;
    procedure SetDataSize(ExpectedDataSize: UInt64);

    { Complete stream, pull mode }
    function  Encode(Out_: TLzOutStream; Reader: TLzInputReader): SRes;

    { Push mode for multithreaded settings (IsMultiThreaded = True):
      BeginStream, any number of Write calls, EndStream. }
    function  IsMultiThreaded: Boolean;
    procedure BeginStream(Out_: TLzOutStream);
    procedure Write(Data: PByte; Size: SizeT);
    procedure EndStream;

    property  Props: TXzEncProps read FProps;
  end;

function XzWriteVarIntEnc(Buf: PByte; V: UInt64): Cardinal;

implementation

const
  XZ_SIG: array[0..5] of Byte = ($FD, Ord('7'), Ord('z'), Ord('X'), Ord('Z'), 0);
  XZ_STREAM_HEADER_SIZE = 12;
  XZ_BF_PACK_SIZE   = 1 shl 6;
  XZ_BF_UNPACK_SIZE = 1 shl 7;
  FILTER_BUF_SIZE   = 1 shl 20;

function XzGetPadSize(DataSize: UInt64): Cardinal; inline;
begin
  Result := (4 - Cardinal(DataSize and 3)) and 3;
end;

function XzGetMaxBlockPackSize(UnpackSize: UInt64): UInt64; inline;
begin
  Result := UnpackSize + (UnpackSize shr 10) + 16 + XZ_CHECK_SIZE_MAX;
end;

function XzWriteVarIntEnc(Buf: PByte; V: UInt64): Cardinal;
begin
  Result := 0;
  repeat
    Buf[Result] := Byte(V) or $80;
    Inc(Result);
    V := V shr 7;
  until V = 0;
  Buf[Result - 1] := Buf[Result - 1] and $7F;
end;

type
  TXzEncFilter = record
    Id       : UInt64;
    PropsSize: Cardinal;
    Props    : array[0..19] of Byte;
  end;

  TXzEncBlock = record
    Flags     : Byte;
    PackSize  : UInt64;
    UnpackSize: UInt64;
    Filters   : array[0..3] of TXzEncFilter;
  end;

{ builds the block header into Header, returns its size (multiple of 4, +CRC) }
function BuildBlockHeader(const B: TXzEncBlock; Header: PByte): Cardinal;
var
  Pos, NumFilters, I: Cardinal;
begin
  Pos := 1;
  Header[Pos] := B.Flags;
  Inc(Pos);
  if (B.Flags and XZ_BF_PACK_SIZE) <> 0 then
    Inc(Pos, XzWriteVarIntEnc(Header + Pos, B.PackSize));
  if (B.Flags and XZ_BF_UNPACK_SIZE) <> 0 then
    Inc(Pos, XzWriteVarIntEnc(Header + Pos, B.UnpackSize));
  NumFilters := (B.Flags and 3) + 1;
  for I := 0 to NumFilters - 1 do
  begin
    Inc(Pos, XzWriteVarIntEnc(Header + Pos, B.Filters[I].Id));
    Inc(Pos, XzWriteVarIntEnc(Header + Pos, B.Filters[I].PropsSize));
    if B.Filters[I].PropsSize > 0 then
      Move(B.Filters[I].Props[0], Header[Pos], B.Filters[I].PropsSize);
    Inc(Pos, B.Filters[I].PropsSize);
  end;
  while (Pos and 3) <> 0 do
  begin
    Header[Pos] := 0;
    Inc(Pos);
  end;
  Header[0] := Byte(Pos shr 2);
  SetUi32(Header + Pos, CrcCalc(Header, Pos));
  Result := Pos + 4;
end;

{ ---------------------------------------------------------------------------
  Props
  --------------------------------------------------------------------------- }

procedure TXzFilterProps.Init;
begin
  Id := 0;
  Delta := 0;
  Ip := 0;
  IpDefined := 0;
end;

procedure TXzEncProps.Init;
begin
  CheckId := XZ_CHECK_CRC32;
  NumThreadGroups := 0;
  BlockSize := XZ_PROPS_BLOCK_SIZE_AUTO;
  NumBlockThreads_Reduced := -1;
  NumBlockThreads_Max := -1;
  NumTotalThreads := -1;
  ReduceSize := UInt64($FFFFFFFFFFFFFFFF);
  ForceWriteSizesInHeader := 0;
  FilterProps.Init;
  Lzma2Props.Init;
end;

procedure XzEncPropsNormalizeFixed(var P: TXzEncProps);
var
  FileSize, NumBlocks: UInt64;
  T1, T1n, T2, T2r, T3: Integer;
  Tp: TLzma2EncProps;
begin
  Tp := P.Lzma2Props;
  if Tp.NumTotalThreads <= 0 then
    Tp.NumTotalThreads := P.NumTotalThreads;
  Tp.Normalize;
  T1n := Tp.NumTotalThreads;

  T1 := P.Lzma2Props.NumTotalThreads;
  T2 := P.NumBlockThreads_Max;
  T3 := P.NumTotalThreads;

  if T2 > MTCODER_THREADS_MAX then
    T2 := MTCODER_THREADS_MAX;

  if T3 <= 0 then
  begin
    if T2 <= 0 then
      T2 := 1;
    T3 := T1n * T2;
  end
  else if T2 <= 0 then
  begin
    T2 := T3 div T1n;
    if T2 = 0 then
    begin
      T1 := 1;
      T2 := T3;
    end;
    if T2 > MTCODER_THREADS_MAX then
      T2 := MTCODER_THREADS_MAX;
  end
  else if T1 <= 0 then
  begin
    T1 := T3 div T2;
    if T1 = 0 then
      T1 := 1;
  end
  else
    T3 := T1n * T2;

  P.Lzma2Props.NumTotalThreads := T1;
  T2r := T2;
  FileSize := P.ReduceSize;

  if (P.BlockSize < FileSize) or (FileSize = UInt64($FFFFFFFFFFFFFFFF)) then
    P.Lzma2Props.LzmaProps.ReduceSize := P.BlockSize;

  P.Lzma2Props.Normalize;

  T1 := P.Lzma2Props.NumTotalThreads;

  if (T2 > 1) and (FileSize <> UInt64($FFFFFFFFFFFFFFFF)) then
  begin
    NumBlocks := FileSize div P.BlockSize;
    if NumBlocks * P.BlockSize <> FileSize then
      Inc(NumBlocks);
    if NumBlocks < UInt64(T2) then
    begin
      T2r := Integer(NumBlocks);
      if T2r = 0 then
        T2r := 1;
      T3 := T1 * T2r;
    end;
  end;

  P.NumBlockThreads_Max := T2;
  P.NumBlockThreads_Reduced := T2r;
  P.NumTotalThreads := T3;
end;

procedure TXzEncProps.Normalize;
var
  Tp: TLzma2EncProps;
  R: UInt64;
begin
  if BlockSize = XZ_PROPS_BLOCK_SIZE_SOLID then
  begin
    Lzma2Props.LzmaProps.ReduceSize := ReduceSize;
    NumBlockThreads_Reduced := 1;
    NumBlockThreads_Max := 1;
    if Lzma2Props.NumTotalThreads <= 0 then
      Lzma2Props.NumTotalThreads := NumTotalThreads;
    Exit;
  end;

  if BlockSize = LZMA2_ENC_PROPS_BLOCK_SIZE_AUTO then
  begin
    Lzma2Props.LzmaProps.ReduceSize := ReduceSize;
    if Lzma2Props.BlockSize = LZMA2_ENC_PROPS_BLOCK_SIZE_SOLID then
    begin
      BlockSize := XZ_PROPS_BLOCK_SIZE_SOLID;
      NumBlockThreads_Reduced := 1;
      NumBlockThreads_Max := 1;
      if Lzma2Props.NumTotalThreads <= 0 then
        Lzma2Props.NumTotalThreads := NumTotalThreads;
    end
    else
    begin
      Tp := Lzma2Props;
      if Tp.NumTotalThreads <= 0 then
        Tp.NumTotalThreads := NumTotalThreads;
      Tp.Normalize;
      BlockSize := Tp.BlockSize;
      NumBlockThreads_Reduced := Tp.NumBlockThreads_Reduced;
      NumBlockThreads_Max := Tp.NumBlockThreads_Max;
      if Lzma2Props.BlockSize = LZMA2_ENC_PROPS_BLOCK_SIZE_AUTO then
        Lzma2Props.BlockSize := Tp.BlockSize;
      if (Lzma2Props.LzmaProps.ReduceSize > Tp.BlockSize) and
         (Tp.BlockSize <> LZMA2_ENC_PROPS_BLOCK_SIZE_SOLID) then
        Lzma2Props.LzmaProps.ReduceSize := Tp.BlockSize;
      Lzma2Props.NumBlockThreads_Reduced := 1;
      Lzma2Props.NumBlockThreads_Max := 1;
    end;
  end
  else
  begin
    Lzma2Props.LzmaProps.ReduceSize := ReduceSize;
    R := ReduceSize;
    if (R > BlockSize) or (R = UInt64($FFFFFFFFFFFFFFFF)) then
      R := BlockSize;
    Lzma2Props.LzmaProps.ReduceSize := R;
    if Lzma2Props.BlockSize = LZMA2_ENC_PROPS_BLOCK_SIZE_AUTO then
      Lzma2Props.BlockSize := LZMA2_ENC_PROPS_BLOCK_SIZE_SOLID
    else if (Lzma2Props.BlockSize > BlockSize) and
            (Lzma2Props.BlockSize <> LZMA2_ENC_PROPS_BLOCK_SIZE_SOLID) then
      Lzma2Props.BlockSize := BlockSize;
    XzEncPropsNormalizeFixed(Self);
  end;
end;

{ ---------------------------------------------------------------------------
  TXzBlockCoder
  --------------------------------------------------------------------------- }

constructor TXzBlockCoder.Create;
begin
  inherited Create;
  FLzma2 := TLzma2Encoder.Create;
end;

destructor TXzBlockCoder.Destroy;
begin
  FLzma2.Free;
  FFilter.Free;
  if FFiltBuf <> nil then
    FreeMem(FFiltBuf);
  inherited;
end;

function TXzBlockCoder.CheckRead(Buf: PByte; Size: SizeT): SizeT;
var
  Rem: UInt64;
begin
  if FCheckLimit <> UInt64($FFFFFFFFFFFFFFFF) then
  begin
    Rem := FCheckLimit - FCheckDone;
    if Size > Rem then
      Size := SizeT(Rem);
  end;
  if Size <> 0 then
  begin
    if Assigned(FCheckReader) then
    begin
      Size := FCheckReader(Buf, Size);
      FCheckEof := Size = 0;
    end
    else
      Move((FCheckData + SizeT(FCheckDone))^, Buf^, Size);
    FCheck.Update(Buf, Size);
    Inc(FCheckDone, Size);
  end;
  Result := Size;
end;

function TXzBlockCoder.FilterRead(Buf: PByte; Size: SizeT): SizeT;
var
  N, Got: SizeT;
begin
  Result := 0;
  if Size = 0 then
    Exit;
  while True do
  begin
    if FFiltPos < FFiltConv then
    begin
      N := FFiltConv - FFiltPos;
      if N > Size then N := Size;
      Move(FFiltBuf[FFiltPos], Buf^, N);
      Inc(FFiltPos, N);
      Exit(N);
    end;
    { compact: drop what was delivered, keep the unconverted tail }
    if FFiltPos > 0 then
    begin
      if FFiltTotal > FFiltPos then
        Move(FFiltBuf[FFiltPos], FFiltBuf^, FFiltTotal - FFiltPos);
      Dec(FFiltTotal, FFiltPos);
      FFiltPos := 0;
      FFiltConv := 0;
    end;
    if not FFiltSrcEnd then
    begin
      Got := CheckRead(FFiltBuf + FFiltTotal, FILTER_BUF_SIZE - FFiltTotal);
      if Got = 0 then
        FFiltSrcEnd := True;
      Inc(FFiltTotal, Got);
    end;
    if FFiltTotal = 0 then
      Exit(0);
    FFiltConv := FFilter.Convert(FFiltBuf, FFiltTotal);
    if FFiltConv = 0 then
      if FFiltSrcEnd or (FFiltTotal = FILTER_BUF_SIZE) then
        FFiltConv := FFiltTotal;   // tail passes through unconverted
  end;
end;

function TXzBlockCoder.SizeWrite(Data: PByte; Size: SizeT): Boolean;
begin
  if FOutReal <> nil then
  begin
    if FOutReal.Write(Data, Size) <> Size then
      Exit(False);
  end
  else
  begin
    if Size > FOutLimit - SizeT(FOutDone) then
      Exit(False);
    Move(Data^, FOutBuf[SizeT(FOutDone)], Size);
  end;
  Inc(FOutDone, Size);
  Result := True;
end;

type
  { adapter: lets the LZMA2 encoder write through SizeWrite }
  TSizeOut = class(TLzOutStream)
  public
    Owner: TXzBlockCoder;
    function Write(Data: PByte; Size: SizeT): SizeT; override;
  end;

function TSizeOut.Write(Data: PByte; Size: SizeT): SizeT;
begin
  if Owner.SizeWrite(Data, Size) then
    Result := Size
  else
    Result := 0;
end;

function TXzBlockCoder.CompressBlock(OutStream: TLzOutStream; OutBufHeader: PByte;
  OutBufData: PByte; OutBufDataLimit: SizeT; Reader: TLzInputReader; InBuf: PByte;
  InBufSize: SizeT; const Props: TXzEncProps; out InStreamFinished: Boolean;
  out BlockSizes: TXzEncBlockInfo): SRes;
var
  Block: TXzEncBlock;
  FilterIndex: Cardinal;
  HasFilter, UseStream: Boolean;
  Header: array[0..XZ_BLOCK_HEADER_SIZE_MAX_ENC - 1] of Byte;
  HSize: Cardinal;
  OutSize: SizeT;
  Buf: array[0..4 + XZ_CHECK_SIZE_MAX - 1] of Byte;
  PadSize: Cardinal;
  PackSize: UInt64;
  SizeOut: TSizeOut;
  Rd: TLzInputReader;
begin
  InStreamFinished := False;
  FillChar(BlockSizes, SizeOf(BlockSizes), 0);
  FillChar(Block, SizeOf(Block), 0);

  Result := FLzma2.SetProps(Props.Lzma2Props);
  if Result <> SZ_OK then Exit;

  HasFilter := Props.FilterProps.Id <> 0;
  if HasFilter then
    Block.Flags := 1
  else
    Block.Flags := 0;

  FilterIndex := 0;
  if HasFilter then
  begin
    Block.Filters[0].Id := Props.FilterProps.Id;
    Block.Filters[0].PropsSize := 0;
    if Props.FilterProps.Id = XZ_ID_Delta then
    begin
      Block.Filters[0].Props[0] := Byte(Props.FilterProps.Delta - 1);
      Block.Filters[0].PropsSize := 1;
    end
    else if Props.FilterProps.IpDefined <> 0 then
    begin
      SetUi32(@Block.Filters[0].Props[0], Props.FilterProps.Ip);
      Block.Filters[0].PropsSize := 4;
    end;
    FilterIndex := 1;
  end;
  Block.Filters[FilterIndex].Id := XZ_ID_LZMA2;
  Block.Filters[FilterIndex].PropsSize := 1;
  Block.Filters[FilterIndex].Props[0] := FLzma2.WriteProperties;

  FOutReal := OutStream;
  FOutBuf := OutBufData;
  FOutLimit := OutBufDataLimit;
  FOutDone := 0;

  if OutStream <> nil then
  begin
    HSize := BuildBlockHeader(Block, @Header[0]);
    if not SizeWrite(@Header[0], HSize) then
      Exit(SZ_ERROR_WRITE);
  end;

  FCheck.Init(Props.CheckId);
  FCheckReader := Reader;
  FCheckData := InBuf;
  FCheckDone := 0;
  FCheckEof := False;
  if Assigned(Reader) then
    FCheckLimit := Props.BlockSize
  else
    FCheckLimit := InBufSize;

  if HasFilter then
  begin
    if FFiltBuf = nil then
      GetMem(FFiltBuf, FILTER_BUF_SIZE);
    FFiltPos := 0;
    FFiltConv := 0;
    FFiltTotal := 0;
    FFiltSrcEnd := False;
    FreeAndNil(FFilter);
    FFilter := TXzFilter.Create(Block.Filters[0].Id, @Block.Filters[0].Props[0],
      Block.Filters[0].PropsSize, True);
  end;

  UseStream := HasFilter or Assigned(Reader);
  if not UseStream then
  begin
    FCheck.Update(InBuf, InBufSize);
    FCheckDone := InBufSize;
  end;

  if HasFilter then
    Rd := FilterRead
  else
    Rd := CheckRead;

  SizeOut := TSizeOut.Create;
  try
    SizeOut.Owner := Self;
    if OutStream <> nil then
    begin
      { stream out (always with a stream in, as in the SDK) }
      Result := FLzma2.Encode(SizeOut, Rd);
    end
    else
    begin
      OutSize := OutBufDataLimit;
      if UseStream then
        Result := FLzma2.EncodeStreamToBuf(Rd, OutBufData, OutSize)
      else
        Result := FLzma2.EncodeBlock(InBuf, InBufSize, OutBufData, OutSize, True);
      Inc(FOutDone, OutSize);
    end;
  finally
    SizeOut.Free;
  end;
  if Result <> SZ_OK then
    Exit;

  BlockSizes.UnpackSize := FCheckDone;

  PadSize := XzGetPadSize(FOutDone);
  PackSize := FOutDone;
  Buf[0] := 0; Buf[1] := 0; Buf[2] := 0; Buf[3] := 0;
  FCheck.Final(@Buf[4]);
  if not SizeWrite(@Buf[4 - PadSize], PadSize + XzCheckSize(Props.CheckId)) then
    Exit(SZ_ERROR_WRITE);

  BlockSizes.TotalSize := FOutDone - PadSize;

  if OutStream = nil then
  begin
    Block.UnpackSize := BlockSizes.UnpackSize;
    Block.PackSize := PackSize;
    Block.Flags := Block.Flags or XZ_BF_UNPACK_SIZE or XZ_BF_PACK_SIZE;
    HSize := BuildBlockHeader(Block, OutBufHeader);
    BlockSizes.HeaderSize := HSize;
    Inc(BlockSizes.TotalSize, HSize);
  end;

  if Assigned(Reader) then
    InStreamFinished := FCheckEof
  else
  begin
    InStreamFinished := False;
    if FCheckDone <> InBufSize then
      Exit(SZ_ERROR_FAIL);
  end;
  Result := SZ_OK;
end;

{ ---------------------------------------------------------------------------
  TXzEncoder
  --------------------------------------------------------------------------- }

constructor TXzEncoder.Create;
begin
  inherited Create;
  FProps.Init;
  FProps.Normalize;
end;

destructor TXzEncoder.Destroy;
var
  I: Integer;
begin
  FMt.Free;
  for I := 0 to High(FCoders) do
    FCoders[I].Free;
  inherited;
end;

function TXzEncoder.Coder(Index: Integer): TXzBlockCoder;
begin
  if FCoders[Index] = nil then
    FCoders[Index] := TXzBlockCoder.Create;
  Result := FCoders[Index];
end;

function TXzEncoder.SetProps(const Props: TXzEncProps): SRes;
begin
  FProps := Props;
  FProps.Normalize;
  Result := SZ_OK;
end;

procedure TXzEncoder.SetDataSize(ExpectedDataSize: UInt64);
begin
  { kept for API compatibility: the SDK passes it to MtCoder only }
end;

procedure TXzEncoder.AddIndexRecord(UnpackSize, TotalSize: UInt64);
var
  Buf: array[0..31] of Byte;
  Pos: Cardinal;
begin
  Pos := XzWriteVarIntEnc(@Buf[0], TotalSize);
  Inc(Pos, XzWriteVarIntEnc(@Buf[Pos], UnpackSize));
  if FIndexSize + Pos > SizeT(Length(FIndex)) then
    SetLength(FIndex, (FIndexSize + Pos) * 2 + 64);
  Move(Buf[0], FIndex[FIndexSize], Pos);
  Inc(FIndexSize, Pos);
  Inc(FNumBlocks);
end;

function TXzEncoder.WriteHeader(Out_: TLzOutStream): SRes;
var
  Header: array[0..XZ_STREAM_HEADER_SIZE - 1] of Byte;
begin
  Move(XZ_SIG[0], Header[0], 6);
  Header[6] := 0;
  Header[7] := Byte(FProps.CheckId and $FF);
  SetUi32(@Header[8], CrcCalc(@Header[6], 2));
  if Out_.Write(@Header[0], XZ_STREAM_HEADER_SIZE) <> XZ_STREAM_HEADER_SIZE then
    Exit(SZ_ERROR_WRITE);
  Result := SZ_OK;
end;

function TXzEncoder.WriteFooter(Out_: TLzOutStream): SRes;
var
  Buf: array[0..31] of Byte;
  GlobalPos: UInt64;
  Crc: UInt32;
  Pos: Cardinal;
begin
  Crc := CRC_INIT_VAL;
  Pos := 1 + XzWriteVarIntEnc(@Buf[1], FNumBlocks);
  GlobalPos := Pos;
  Buf[0] := 0;
  Crc := CrcUpdate(Crc, @Buf[0], Pos);
  if Out_.Write(@Buf[0], Pos) <> Pos then Exit(SZ_ERROR_WRITE);
  if FIndexSize > 0 then
  begin
    Crc := CrcUpdate(Crc, @FIndex[0], FIndexSize);
    if Out_.Write(@FIndex[0], FIndexSize) <> FIndexSize then Exit(SZ_ERROR_WRITE);
  end;
  Inc(GlobalPos, FIndexSize);

  Pos := XzGetPadSize(GlobalPos);
  Buf[1] := 0; Buf[2] := 0; Buf[3] := 0;
  Inc(GlobalPos, Pos);
  Crc := CrcUpdate(Crc, @Buf[4 - Pos], Pos);
  SetUi32(@Buf[4], Crc xor CRC_INIT_VAL);

  SetUi32(@Buf[8 + 4], UInt32(GlobalPos shr 2));
  Buf[8 + 8] := 0;
  Buf[8 + 9] := Byte(FProps.CheckId and $FF);
  SetUi32(@Buf[8], CrcCalc(@Buf[8 + 4], 6));
  Buf[8 + 10] := Ord('Y');
  Buf[8 + 11] := Ord('Z');
  if Out_.Write(@Buf[4 - Pos], Pos + 4 + 12) <> Pos + 4 + 12 then
    Exit(SZ_ERROR_WRITE);
  Result := SZ_OK;
end;

procedure TXzEncoder.MtCode(Worker: Integer; Src: PByte; SrcLen: SizeT;
  var Dest: TBytes; var DestLen: SizeT; var Info: TMtEncBlockInfo);
var
  Need: UInt64;
  Fin: Boolean;
  Res: SRes;
begin
  FillChar(Info, SizeOf(Info), 0);
  DestLen := 0;
  if SrcLen = 0 then
    Exit;
  Need := XZ_BLOCK_HEADER_SIZE_MAX_ENC + XzGetMaxBlockPackSize(SrcLen);
  if UInt64(Length(Dest)) < Need then
  begin
    SetLength(Dest, 0);
    SetLength(Dest, SizeT(Need));
  end;
  Res := Coder(Worker).CompressBlock(nil, @Dest[0], @Dest[XZ_BLOCK_HEADER_SIZE_MAX_ENC],
    SizeT(Need) - XZ_BLOCK_HEADER_SIZE_MAX_ENC, nil, Src, SrcLen, FProps, Fin, Info);
  LzmaCheck(Res, 'xz block');
  DestLen := SizeT(Need);
end;

procedure TXzEncoder.MtWrite(const Dest: TBytes; DestLen: SizeT; const Info: TMtEncBlockInfo);
var
  TotalPackFull: UInt64;
  N: SizeT;
begin
  if Info.UnpackSize = 0 then
    Exit;
  if FOut.Write(@Dest[0], SizeT(Info.HeaderSize)) <> SizeT(Info.HeaderSize) then
    LzmaRaise(SZ_ERROR_WRITE, 'xz');
  TotalPackFull := Info.TotalSize + XzGetPadSize(Info.TotalSize);
  N := SizeT(TotalPackFull - Info.HeaderSize);
  if FOut.Write(@Dest[XZ_BLOCK_HEADER_SIZE_MAX_ENC], N) <> N then
    LzmaRaise(SZ_ERROR_WRITE, 'xz');
  AddIndexRecord(Info.UnpackSize, Info.TotalSize);
end;

function TXzEncoder.IsMultiThreaded: Boolean;
begin
  Result := FProps.NumBlockThreads_Reduced > 1;
end;

procedure TXzEncoder.BeginStream(Out_: TLzOutStream);
begin
  FOut := Out_;
  FIndexSize := 0;
  FNumBlocks := 0;
  LzmaCheck(WriteHeader(Out_), 'xz');
  if IsMultiThreaded then
  begin
    if (FProps.BlockSize = XZ_PROPS_BLOCK_SIZE_SOLID) or
       (FProps.BlockSize = XZ_PROPS_BLOCK_SIZE_AUTO) or
       (FProps.BlockSize > UInt64(High(Integer))) then
      LzmaRaise(SZ_ERROR_PARAM, 'xz MT block size');
    FreeAndNil(FMt);
    FMt := TLzmaMtEncoder.Create(FProps.NumBlockThreads_Max, SizeT(FProps.BlockSize),
      MtCode, MtWrite);
  end;
end;

procedure TXzEncoder.Write(Data: PByte; Size: SizeT);
begin
  if FMt = nil then
    LzmaRaise(SZ_ERROR_PARAM, 'xz push mode needs a multithreaded setting');
  FMt.Write(Data, Size);
end;

procedure TXzEncoder.EndStream;
begin
  if FMt <> nil then
  begin
    FMt.Finish;
    FreeAndNil(FMt);
  end;
  LzmaCheck(WriteFooter(FOut), 'xz');
end;

function TXzEncoder.Encode(Out_: TLzOutStream; Reader: TLzInputReader): SRes;
var
  WriteStartSizes, Fin: Boolean;
  BufData: PByte;
  BufSize, T, N: SizeT;
  Buf0: TBytes;
  Bs: TXzEncBlockInfo;
  TotalPackFull: UInt64;
begin
  if IsMultiThreaded then
  begin
    BeginStream(Out_);
    try
      SetLength(FPipeBuf, 1 shl 20);
      repeat
        N := Reader(@FPipeBuf[0], Length(FPipeBuf));
        if N > 0 then
          FMt.Write(@FPipeBuf[0], N);
      until N = 0;
      EndStream;
    finally
      FreeAndNil(FMt);
      SetLength(FPipeBuf, 0);
    end;
    Exit(SZ_OK);
  end;

  FIndexSize := 0;
  FNumBlocks := 0;
  Result := WriteHeader(Out_);
  if Result <> SZ_OK then Exit;

  WriteStartSizes := False;
  BufData := nil;
  BufSize := 0;
  if FProps.BlockSize <> XZ_PROPS_BLOCK_SIZE_SOLID then
  begin
    WriteStartSizes := FProps.ForceWriteSizesInHeader > 0;
    if WriteStartSizes then
    begin
      T := SizeT(XzGetMaxBlockPackSize(FProps.BlockSize));
      SetLength(Buf0, XZ_BLOCK_HEADER_SIZE_MAX_ENC + T);
      BufData := @Buf0[XZ_BLOCK_HEADER_SIZE_MAX_ENC];
      BufSize := T;
    end;
  end;

  repeat
    if WriteStartSizes then
      Result := Coder(0).CompressBlock(nil, @Buf0[0], BufData, BufSize, Reader, nil, 0,
        FProps, Fin, Bs)
    else
      Result := Coder(0).CompressBlock(Out_, nil, nil, 0, Reader, nil, 0, FProps, Fin, Bs);
    if Result <> SZ_OK then
      Exit;
    TotalPackFull := Bs.TotalSize + XzGetPadSize(Bs.TotalSize);
    if WriteStartSizes then
    begin
      if Out_.Write(@Buf0[0], SizeT(Bs.HeaderSize)) <> SizeT(Bs.HeaderSize) then
        Exit(SZ_ERROR_WRITE);
      N := SizeT(TotalPackFull - Bs.HeaderSize);
      if Out_.Write(BufData, N) <> N then
        Exit(SZ_ERROR_WRITE);
    end;
    AddIndexRecord(Bs.UnpackSize, Bs.TotalSize);
  until Fin;

  Result := WriteFooter(Out_);
end;

end.
