unit Lzma2Encoder;

{ Native Delphi port of Lzma2Enc.c (LZMA SDK 24.x).

  TLzma2Encoder.Encode       single-threaded streaming encoder (reader ->
                             TLzOutStream), same output as the SDK.
  TLzma2Encoder.EncodeBlock  encodes one independent block from memory
                             (used by the multithreaded encoders).
  BeginStream/Write/EndStream  push mode; block-parallel when the props
                             give NumBlockThreads_Reduced > 1 (same output
                             as the SDK's multithreaded Lzma2Enc).
  TLzma2EncProps             same fields/normalisation as CLzma2EncProps. }

{$IFDEF FPC}{$MODE DELPHI}{$ENDIF}
{$Q-}{$R-}
{$POINTERMATH ON}

interface

uses
  SysUtils, LzmaTypes, LzmaMatchFinder, LzmaEncoder, LzmaMtEncoder;

const
  LZMA2_ENC_PROPS_BLOCK_SIZE_AUTO  = UInt64(0);
  LZMA2_ENC_PROPS_BLOCK_SIZE_SOLID = UInt64($FFFFFFFFFFFFFFFF);
  MTCODER_THREADS_MAX = 64;

  LZMA2_PACK_SIZE_MAX   = 1 shl 16;
  LZMA2_UNPACK_SIZE_MAX = 1 shl 21;
  LZMA2_KEEP_WINDOW_SIZE = LZMA2_UNPACK_SIZE_MAX;
  LZMA2_CHUNK_SIZE_COMPRESSED_MAX = (1 shl 16) + 16;

type
  TLzma2EncProps = record
    LzmaProps              : TLzmaEncProps;
    BlockSize              : UInt64;
    NumBlockThreads_Reduced: Integer;
    NumBlockThreads_Max    : Integer;
    NumTotalThreads        : Integer;
    NumThreadGroups        : Cardinal;   // compatibility, not used
    procedure Init;
    procedure Normalize;
  end;

  { one LZMA2 coder: CLzma2EncInt }
  TLzma2EncInt = class
  public
    Enc          : TLzmaEncoder;
    PropsAreSet  : Boolean;
    PropsByte    : Byte;
    NeedInitState: Boolean;
    NeedInitProp : Boolean;
    SrcPos       : UInt64;
    constructor Create;
    destructor  Destroy; override;
    function  InitStream(const Props: TLzma2EncProps): SRes;
    procedure InitBlock;
    function  EncodeSubblock(OutBuf: PByte; var PackSizeRes: SizeT;
                             OutStream: TLzOutStream): SRes;
  end;

  TLzma2Encoder = class
  private
    FProps           : TLzma2EncProps;
    FExpectedDataSize: UInt64;
    FTempBuf         : PByte;
    FCoder           : TLzma2EncInt;
    { limited reader for the streaming path }
    FRealReader      : TLzInputReader;
    FLimit           : UInt64;
    FProcessed       : UInt64;
    FReadFinished    : Boolean;
    function LimitedRead(Buf: PByte; Size: SizeT): SizeT;
    function EncodeMt1(OutStream: TLzOutStream; OutBuf: PByte; OutBufSize: PSizeT;
                       Reader: TLzInputReader; InData: PByte; InDataSize: SizeT;
                       Finished: Boolean): SRes;
  private
    { push / multithreaded mode }
    FMt       : TLzmaMtEncoder;
    FMtOut    : TLzOutStream;
    FWorkers  : array of TLzma2Encoder;
    procedure MtCode(Worker: Integer; Src: PByte; SrcLen: SizeT;
      var Dest: TBytes; var DestLen: SizeT; var Info: TMtEncBlockInfo);
    procedure MtWrite(const Dest: TBytes; DestLen: SizeT; const Info: TMtEncBlockInfo);
  public
    constructor Create;
    destructor  Destroy; override;
    function  SetProps(const Props: TLzma2EncProps): SRes;
    procedure SetDataSize(ExpectedDataSize: UInt64);
    function  WriteProperties: Byte;

    { Single-threaded: honours Props.BlockSize (dictionary reset between
      blocks), ignores the thread settings. Writes the end marker. }
    function  Encode(OutStream: TLzOutStream; Reader: TLzInputReader): SRes;
    { Encodes Src as one independent block into Dest (Dest must hold
      SrcLen + SrcLen div 1024 + 16 bytes).  WriteEnd appends the 0x00 end
      marker. }
    function  EncodeBlock(Src: PByte; SrcLen: SizeT; Dest: PByte; var DestLen: SizeT;
                          WriteEnd: Boolean): SRes;
    { Same as EncodeBlock, but reading the block through a reader (used by the
      xz encoder when a filter is in front of LZMA2) }
    function  EncodeStreamToBuf(Reader: TLzInputReader; Dest: PByte; var DestLen: SizeT): SRes;

    { True when the normalised props ask for block-parallel encoding }
    function  IsMultiThreaded: Boolean;
    { Push mode (multithreaded props only): BeginStream, Write..., EndStream.
      EndStream writes the end marker.  Raises ELzmaError on failure. }
    procedure BeginStream(OutStream: TLzOutStream);
    procedure Write(Data: PByte; Size: SizeT);
    procedure EndStream;

    property  Props: TLzma2EncProps read FProps;
  end;

function Lzma2DicSizeFromPropEnc(P: Cardinal): UInt32;
function Lzma2PropFromDictSize(DicSize: UInt32): Byte;

implementation

const
  LZMA2_CONTROL_LZMA          = 1 shl 7;
  LZMA2_CONTROL_COPY_NO_RESET = 2;
  LZMA2_CONTROL_COPY_RESET_DIC= 1;
  LZMA2_CONTROL_EOF           = 0;
  LZMA2_LCLP_MAX              = 4;
  LZMA2_COPY_CHUNK_SIZE       = LZMA2_PACK_SIZE_MAX;

function Lzma2DicSizeFromPropEnc(P: Cardinal): UInt32;
begin
  Result := (UInt32(2) or (P and 1)) shl (P div 2 + 11);
end;

function Lzma2PropFromDictSize(DicSize: UInt32): Byte;
var
  I: Cardinal;
begin
  I := 0;
  while I < 40 do
  begin
    if DicSize <= Lzma2DicSizeFromPropEnc(I) then
      Break;
    Inc(I);
  end;
  Result := Byte(I);
end;

{ ---------------------------------------------------------------------------
  Props
  --------------------------------------------------------------------------- }

procedure TLzma2EncProps.Init;
begin
  LzmaProps.Init;
  BlockSize := LZMA2_ENC_PROPS_BLOCK_SIZE_AUTO;
  NumBlockThreads_Reduced := -1;
  NumBlockThreads_Max := -1;
  NumTotalThreads := -1;
  NumThreadGroups := 0;
end;

procedure TLzma2EncProps.Normalize;
var
  FileSize, BlockSz, NumBlocks: UInt64;
  T1, T1n, T2, T2r, T3: Integer;
  LP: TLzmaEncProps;
  DictSize: UInt32;
const
  kMinSize = UInt32(1) shl 20;
  kMaxSize = UInt32(1) shl 28;
begin
  LP := LzmaProps;
  LP.Normalize;
  T1n := LP.NumThreads;

  T1 := LzmaProps.NumThreads;
  T2 := NumBlockThreads_Max;
  T3 := NumTotalThreads;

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

  LzmaProps.NumThreads := T1;
  T2r := T2;

  FileSize := LzmaProps.ReduceSize;

  if (BlockSize <> LZMA2_ENC_PROPS_BLOCK_SIZE_SOLID) and
     (BlockSize <> LZMA2_ENC_PROPS_BLOCK_SIZE_AUTO) and
     ((BlockSize < FileSize) or (FileSize = UInt64($FFFFFFFFFFFFFFFF))) then
    LzmaProps.ReduceSize := BlockSize;

  LzmaProps.Normalize;
  LzmaProps.ReduceSize := FileSize;

  T1 := LzmaProps.NumThreads;

  if BlockSize = LZMA2_ENC_PROPS_BLOCK_SIZE_SOLID then
  begin
    T2 := 1;
    T2r := 1;
    T3 := T1;
  end
  else if (BlockSize = LZMA2_ENC_PROPS_BLOCK_SIZE_AUTO) and (T2 <= 1) then
    BlockSize := LZMA2_ENC_PROPS_BLOCK_SIZE_SOLID
  else
  begin
    if BlockSize = LZMA2_ENC_PROPS_BLOCK_SIZE_AUTO then
    begin
      DictSize := LzmaProps.DictSize;
      BlockSz := UInt64(DictSize) shl 2;
      if BlockSz < kMinSize then BlockSz := kMinSize;
      if BlockSz > kMaxSize then BlockSz := kMaxSize;
      if BlockSz < DictSize then BlockSz := DictSize;
      BlockSz := BlockSz + (kMinSize - 1);
      BlockSz := BlockSz and not UInt64(kMinSize - 1);
      BlockSize := BlockSz;
    end;
    if (T2 > 1) and (FileSize <> UInt64($FFFFFFFFFFFFFFFF)) then
    begin
      NumBlocks := FileSize div BlockSize;
      if NumBlocks * BlockSize <> FileSize then
        Inc(NumBlocks);
      if NumBlocks < UInt64(T2) then
      begin
        T2r := Integer(NumBlocks);
        if T2r = 0 then
          T2r := 1;
        T3 := T1 * T2r;
      end;
    end;
  end;

  NumBlockThreads_Max := T2;
  NumBlockThreads_Reduced := T2r;
  NumTotalThreads := T3;
end;

{ ---------------------------------------------------------------------------
  TLzma2EncInt
  --------------------------------------------------------------------------- }

constructor TLzma2EncInt.Create;
begin
  inherited Create;
  Enc := TLzmaEncoder.Create;
end;

destructor TLzma2EncInt.Destroy;
begin
  Enc.Free;
  inherited;
end;

function TLzma2EncInt.InitStream(const Props: TLzma2EncProps): SRes;
var
  PropsSize: SizeT;
  PropsEncoded: array[0..LZMA_PROPS_SIZE - 1] of Byte;
begin
  if not PropsAreSet then
  begin
    PropsSize := LZMA_PROPS_SIZE;
    Result := Enc.SetProps(Props.LzmaProps);
    if Result <> SZ_OK then Exit;
    Result := Enc.WriteProperties(@PropsEncoded[0], PropsSize);
    if Result <> SZ_OK then Exit;
    PropsByte := PropsEncoded[0];
    PropsAreSet := True;
  end;
  Result := SZ_OK;
end;

procedure TLzma2EncInt.InitBlock;
begin
  SrcPos := 0;
  NeedInitState := True;
  NeedInitProp := True;
end;

function TLzma2EncInt.EncodeSubblock(OutBuf: PByte; var PackSizeRes: SizeT;
  OutStream: TLzOutStream): SRes;
var
  PackSizeLimit, PackSize, DestPos: SizeT;
  UnpackSize, U, Pm: UInt32;
  LzHeaderSize, Mode: Cardinal;
  Res: SRes;
begin
  PackSizeLimit := PackSizeRes;
  PackSize := PackSizeLimit;
  UnpackSize := LZMA2_UNPACK_SIZE_MAX;
  if NeedInitProp then LzHeaderSize := 6 else LzHeaderSize := 5;

  PackSizeRes := 0;
  if PackSize < LzHeaderSize then
    Exit(SZ_ERROR_OUTPUT_EOF);
  Dec(PackSize, LzHeaderSize);

  Enc.SaveState;
  Res := Enc.CodeOneMemBlock(NeedInitState, OutBuf + LzHeaderSize, PackSize,
    LZMA2_PACK_SIZE_MAX, UnpackSize);

  if UnpackSize = 0 then
    Exit(Res);

  if (Res = SZ_ERROR_OUTPUT_EOF) or
     ((Res = SZ_OK) and ((PackSize + 2 >= UnpackSize) or (PackSize > (1 shl 16)))) then
  begin
    { store uncompressed }
    DestPos := 0;
    while UnpackSize <> 0 do
    begin
      if UnpackSize < LZMA2_COPY_CHUNK_SIZE then U := UnpackSize else U := LZMA2_COPY_CHUNK_SIZE;
      if PackSizeLimit - DestPos < U + 3 then
        Exit(SZ_ERROR_OUTPUT_EOF);
      if SrcPos = 0 then
        OutBuf[DestPos] := LZMA2_CONTROL_COPY_RESET_DIC
      else
        OutBuf[DestPos] := LZMA2_CONTROL_COPY_NO_RESET;
      Inc(DestPos);
      OutBuf[DestPos] := Byte((U - 1) shr 8); Inc(DestPos);
      OutBuf[DestPos] := Byte(U - 1); Inc(DestPos);
      Move((Enc.GetCurBuf - UnpackSize)^, OutBuf[DestPos], U);
      Dec(UnpackSize, U);
      Inc(DestPos, U);
      Inc(SrcPos, U);
      if OutStream <> nil then
      begin
        Inc(PackSizeRes, DestPos);
        if OutStream.Write(OutBuf, DestPos) <> DestPos then
          Exit(SZ_ERROR_WRITE);
        DestPos := 0;
      end
      else
        PackSizeRes := DestPos;
    end;
    Enc.RestoreState;
    Exit(SZ_OK);
  end;

  if Res <> SZ_OK then
    Exit(Res);

  DestPos := 0;
  U := UnpackSize - 1;
  Pm := UInt32(PackSize - 1);
  if SrcPos = 0 then
    Mode := 3
  else if NeedInitState then
  begin
    if NeedInitProp then Mode := 2 else Mode := 1;
  end
  else
    Mode := 0;

  OutBuf[DestPos] := Byte(LZMA2_CONTROL_LZMA or (Mode shl 5) or ((U shr 16) and $1F)); Inc(DestPos);
  OutBuf[DestPos] := Byte(U shr 8); Inc(DestPos);
  OutBuf[DestPos] := Byte(U); Inc(DestPos);
  OutBuf[DestPos] := Byte(Pm shr 8); Inc(DestPos);
  OutBuf[DestPos] := Byte(Pm); Inc(DestPos);
  if NeedInitProp then
  begin
    OutBuf[DestPos] := PropsByte;
    Inc(DestPos);
  end;
  NeedInitProp := False;
  NeedInitState := False;
  Inc(DestPos, PackSize);
  Inc(SrcPos, UnpackSize);

  if OutStream <> nil then
    if OutStream.Write(OutBuf, DestPos) <> DestPos then
      Exit(SZ_ERROR_WRITE);

  PackSizeRes := DestPos;
  Result := SZ_OK;
end;

{ ---------------------------------------------------------------------------
  TLzma2Encoder
  --------------------------------------------------------------------------- }

constructor TLzma2Encoder.Create;
begin
  inherited Create;
  FProps.Init;
  FProps.Normalize;
  FExpectedDataSize := UInt64($FFFFFFFFFFFFFFFF);
  FCoder := TLzma2EncInt.Create;
end;

destructor TLzma2Encoder.Destroy;
var
  I: Integer;
begin
  FMt.Free;
  for I := 0 to High(FWorkers) do
    FWorkers[I].Free;
  FCoder.Free;
  if FTempBuf <> nil then
    FreeMem(FTempBuf);
  inherited;
end;

function TLzma2Encoder.SetProps(const Props: TLzma2EncProps): SRes;
var
  LP: TLzmaEncProps;
begin
  LP := Props.LzmaProps;
  LP.Normalize;
  if LP.Lc + LP.Lp > LZMA2_LCLP_MAX then
    Exit(SZ_ERROR_PARAM);
  FProps := Props;
  FProps.Normalize;
  FCoder.PropsAreSet := False;
  Result := SZ_OK;
end;

procedure TLzma2Encoder.SetDataSize(ExpectedDataSize: UInt64);
begin
  FExpectedDataSize := ExpectedDataSize;
end;

function TLzma2Encoder.WriteProperties: Byte;
begin
  Result := Lzma2PropFromDictSize(FProps.LzmaProps.GetDictSize);
end;

function TLzma2Encoder.LimitedRead(Buf: PByte; Size: SizeT): SizeT;
var
  Rem: UInt64;
begin
  if FLimit <> UInt64($FFFFFFFFFFFFFFFF) then
  begin
    Rem := FLimit - FProcessed;
    if Size > Rem then
      Size := SizeT(Rem);
  end;
  Result := 0;
  if Size <> 0 then
  begin
    Result := FRealReader(Buf, Size);
    FReadFinished := Result = 0;
    Inc(FProcessed, Result);
  end;
end;

function TLzma2Encoder.EncodeMt1(OutStream: TLzOutStream; OutBuf: PByte; OutBufSize: PSizeT;
  Reader: TLzInputReader; InData: PByte; InDataSize: SizeT; Finished: Boolean): SRes;
var
  UnpackTotal, PackTotal, Expected: UInt64;
  OutLim, InSizeCur, PackSize, DestPos: SizeT;
  Res: SRes;
  B: Byte;
  P: TLzma2EncInt;
  Fin: Boolean;
begin
  UnpackTotal := 0;
  PackTotal := 0;
  OutLim := 0;
  P := FCoder;

  if OutBuf <> nil then
  begin
    OutLim := OutBufSize^;
    OutBufSize^ := 0;
  end;

  FRealReader := Reader;

  if OutBuf = nil then
    if FTempBuf = nil then
      GetMem(FTempBuf, LZMA2_CHUNK_SIZE_COMPRESSED_MAX);

  Result := P.InitStream(FProps);
  if Result <> SZ_OK then
    Exit;

  while True do
  begin
    Res := SZ_OK;
    InSizeCur := 0;

    P.InitBlock;
    FLimit := FProps.BlockSize;
    FProcessed := 0;
    FReadFinished := False;

    if Assigned(Reader) then
    begin
      Expected := UInt64($FFFFFFFFFFFFFFFF);
      if (FExpectedDataSize <> UInt64($FFFFFFFFFFFFFFFF)) and (FExpectedDataSize >= UnpackTotal) then
        Expected := FExpectedDataSize - UnpackTotal;
      if (FProps.BlockSize <> LZMA2_ENC_PROPS_BLOCK_SIZE_SOLID) and (Expected > FProps.BlockSize) then
        Expected := FProps.BlockSize;
      P.Enc.SetDataSize(Expected);
      Result := P.Enc.PrepareForLzma2(LimitedRead, LZMA2_KEEP_WINDOW_SIZE);
      if Result <> SZ_OK then
        Exit;
    end
    else
    begin
      InSizeCur := InDataSize - SizeT(UnpackTotal);
      if (FProps.BlockSize <> LZMA2_ENC_PROPS_BLOCK_SIZE_SOLID) and (InSizeCur > FProps.BlockSize) then
        InSizeCur := SizeT(FProps.BlockSize);
      Result := P.Enc.MemPrepare(InData + SizeT(UnpackTotal), InSizeCur, LZMA2_KEEP_WINDOW_SIZE);
      if Result <> SZ_OK then
        Exit;
    end;

    while True do
    begin
      PackSize := LZMA2_CHUNK_SIZE_COMPRESSED_MAX;
      if OutBuf <> nil then
        PackSize := OutLim - SizeT(PackTotal);
      if OutBuf <> nil then
        Res := P.EncodeSubblock(OutBuf + SizeT(PackTotal), PackSize, nil)
      else
        Res := P.EncodeSubblock(FTempBuf, PackSize, OutStream);
      if Res <> SZ_OK then
        Break;
      Inc(PackTotal, PackSize);
      if OutBuf <> nil then
        OutBufSize^ := SizeT(PackTotal);
      if PackSize = 0 then
        Break;
    end;

    Inc(UnpackTotal, P.SrcPos);

    if Res <> SZ_OK then
      Exit(Res);

    if Assigned(Reader) then
    begin
      if P.SrcPos <> FProcessed then
        Exit(SZ_ERROR_FAIL);
      Fin := FReadFinished;
    end
    else
    begin
      if P.SrcPos <> InSizeCur then
        Exit(SZ_ERROR_FAIL);
      Fin := UnpackTotal = InDataSize;
    end;

    if Fin then
    begin
      if Finished then
      begin
        if OutBuf <> nil then
        begin
          DestPos := OutBufSize^;
          if DestPos >= OutLim then
            Exit(SZ_ERROR_OUTPUT_EOF);
          OutBuf[DestPos] := LZMA2_CONTROL_EOF;
          OutBufSize^ := DestPos + 1;
        end
        else
        begin
          B := LZMA2_CONTROL_EOF;
          if OutStream.Write(@B, 1) <> 1 then
            Exit(SZ_ERROR_WRITE);
        end;
      end;
      Exit(SZ_OK);
    end;
  end;
end;

function TLzma2Encoder.Encode(OutStream: TLzOutStream; Reader: TLzInputReader): SRes;
var
  Buf: TBytes;
  N: SizeT;
begin
  if IsMultiThreaded then
  begin
    try
      BeginStream(OutStream);
      SetLength(Buf, 1 shl 20);
      repeat
        N := Reader(@Buf[0], Length(Buf));
        if N > 0 then
          Write(@Buf[0], N);
      until N = 0;
      EndStream;
      Result := SZ_OK;
    except
      on E: ELzmaError do
      begin
        FreeAndNil(FMt);
        Result := E.Code;
      end;
    end;
    Exit;
  end;
  FCoder.PropsAreSet := False;
  Result := EncodeMt1(OutStream, nil, nil, Reader, nil, 0, True);
end;

function TLzma2Encoder.IsMultiThreaded: Boolean;
begin
  Result := (FProps.NumBlockThreads_Reduced > 1) and
            (FProps.BlockSize <> LZMA2_ENC_PROPS_BLOCK_SIZE_SOLID) and
            (FProps.BlockSize <> LZMA2_ENC_PROPS_BLOCK_SIZE_AUTO) and
            (FProps.BlockSize <= UInt64(High(Integer)));
end;

procedure TLzma2Encoder.MtCode(Worker: Integer; Src: PByte; SrcLen: SizeT;
  var Dest: TBytes; var DestLen: SizeT; var Info: TMtEncBlockInfo);
var
  Need: SizeT;
  W: TLzma2Encoder;
  P: TLzma2EncProps;
begin
  FillChar(Info, SizeOf(Info), 0);
  Need := SrcLen + SrcLen shr 10 + 16;
  if SizeT(Length(Dest)) < Need then
  begin
    SetLength(Dest, 0);
    SetLength(Dest, Need);
  end;
  W := FWorkers[Worker];
  if W = nil then
  begin
    W := TLzma2Encoder.Create;
    P := FProps;
    P.NumBlockThreads_Reduced := 1;
    P.NumBlockThreads_Max := 1;
    W.FProps := P;            // already normalised, keep as is
    FWorkers[Worker] := W;
  end;
  DestLen := Need;
  LzmaCheck(W.EncodeBlock(Src, SrcLen, @Dest[0], DestLen, False), 'LZMA2 block');
  Info.UnpackSize := SrcLen;
  Info.TotalSize := DestLen;
end;

procedure TLzma2Encoder.MtWrite(const Dest: TBytes; DestLen: SizeT; const Info: TMtEncBlockInfo);
begin
  if DestLen > 0 then
    if FMtOut.Write(@Dest[0], DestLen) <> DestLen then
      LzmaRaise(SZ_ERROR_WRITE, 'LZMA2');
end;

procedure TLzma2Encoder.BeginStream(OutStream: TLzOutStream);
var
  I: Integer;
begin
  if not IsMultiThreaded then
    LzmaRaise(SZ_ERROR_PARAM, 'LZMA2 push mode needs a multithreaded setting');
  FMtOut := OutStream;
  FreeAndNil(FMt);
  if Length(FWorkers) <> FProps.NumBlockThreads_Max then
  begin
    for I := 0 to High(FWorkers) do
      FreeAndNil(FWorkers[I]);
    SetLength(FWorkers, FProps.NumBlockThreads_Max);
  end;
  FMt := TLzmaMtEncoder.Create(FProps.NumBlockThreads_Max, SizeT(FProps.BlockSize),
    MtCode, MtWrite);
end;

procedure TLzma2Encoder.Write(Data: PByte; Size: SizeT);
begin
  if FMt = nil then
    LzmaRaise(SZ_ERROR_PARAM, 'LZMA2: BeginStream not called');
  FMt.Write(Data, Size);
end;

procedure TLzma2Encoder.EndStream;
var
  B: Byte;
begin
  if FMt = nil then
    LzmaRaise(SZ_ERROR_PARAM, 'LZMA2: BeginStream not called');
  try
    FMt.Finish;
  finally
    FreeAndNil(FMt);
  end;
  B := LZMA2_CONTROL_EOF;
  if FMtOut.Write(@B, 1) <> 1 then
    LzmaRaise(SZ_ERROR_WRITE, 'LZMA2');
end;

function TLzma2Encoder.EncodeBlock(Src: PByte; SrcLen: SizeT; Dest: PByte;
  var DestLen: SizeT; WriteEnd: Boolean): SRes;
begin
  Result := EncodeMt1(nil, Dest, @DestLen, nil, Src, SrcLen, WriteEnd);
end;

function TLzma2Encoder.EncodeStreamToBuf(Reader: TLzInputReader; Dest: PByte;
  var DestLen: SizeT): SRes;
begin
  Result := EncodeMt1(nil, Dest, @DestLen, Reader, nil, 0, True);
end;

end.
