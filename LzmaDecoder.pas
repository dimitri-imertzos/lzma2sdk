unit LzmaDecoder;

{ Native Delphi port of LzmaDec.c and Lzma2Dec.c (LZMA SDK 24.x).

  TLzmaDec   - LZMA1 decoder (same algorithm and state machine as the SDK)
  TLzma2Dec  - LZMA2 chunk decoder built on top of TLzmaDec

  Differences from the C version:
  * Plain Delphi classes, no ISzAlloc, no C structs, no .obj files.
  * GROWING DICTIONARY: the dictionary buffer starts small and is grown
    (doubled) on demand until it reaches the size declared in the stream
    properties.  A small file compressed with a 64 MB or 1.5 GB dictionary
    (or LZMA2 prop 40 = 4 GB) therefore only allocates about as much memory
    as it actually decompresses to.  The C decoder allocates the full
    declared size up front, which is what produced the "mem alloc" failures.
    Growing is only done before the ring buffer wraps for the first time,
    so the ring logic of the SDK stays untouched and bit-exact.
  * Memory errors are returned as SZ_ERROR_MEM instead of raising inside
    the hot loop.
  * x64: the inner loop (LzmaDec_DecodeReal_3) can run the SDK's hand-written
    asm from LzmaDecOpt.obj (see LZMA_DEC_ASM below), about 2x faster than
    the Pascal loop.  The hot state lives in TLzmaDecCore, laid out like
    CLzmaDec, so both loops share it; a layout check at start-up falls back
    to Pascal if the record does not match. }

{$IFDEF FPC}{$MODE DELPHI}{$GOTO ON}{$ENDIF}
{$Q-}{$R-}{$O+}{$A8}
{$POINTERMATH ON}

{ ---------------------------------------------------------------------------
  LZMA_DEC_ASM: use the LZMA SDK's hand-written x64 decoder loop
  (Asm/x86/LzmaDecOpt.asm, public domain, Igor Pavlov) for LzmaDec_DecodeReal.
  It is linked from LzmaDecOpt.obj (Win64 COFF) / LzmaDecOpt.o (FPC, ELF64).
  Only the inner loop is asm; everything else stays Pascal.  32-bit targets
  and non-Windows Delphi always use the Pascal loop.  Remove the define to
  build without the object file.
  --------------------------------------------------------------------------- }
{$IFDEF CPUX64}
  {$IFDEF FPC}
    {$DEFINE LZMA_DEC_ASM}
  {$ELSE}
    {$IFDEF MSWINDOWS}{$DEFINE LZMA_DEC_ASM}{$ENDIF}
  {$ENDIF}
{$ENDIF}

interface

uses
  SysUtils, LzmaTypes;

const
  LZMA_PROPS_SIZE         = 5;
  LZMA_REQUIRED_INPUT_MAX = 20;
  LZMA_DIC_MIN            = 1 shl 12;

type
  TLzmaProps = record
    lc, lp, pb: Byte;
    DicSize   : UInt32;
  end;

  { Hot decoder state.  The layout is EXACTLY CLzmaDec of the C SDK (the part
    LzmaDecOpt.asm reads, see CLzmaDec_Asm there): do not reorder fields.
    Offsets on 64-bit: Prop 0, Probs 8, Probs1664 16, Dic 24, DicBufSize 32,
    DicPos 40, Buf 48, Range 56, Code 60, ProcessedPos 64, CheckDicSize 68,
    Reps 72, State 88, RemainLen 92. }
  TLzmaDecCore = record
    Prop        : TLzmaProps;     // lc, lp, pb, (pad), DicSize
    Probs       : PWord;
    Probs1664   : PWord;          // Probs + 1664 (the asm addresses from here)
    Dic         : PByte;
    DicBufSize  : SizeT;
    DicPos      : SizeT;
    Buf         : PByte;
    Range       : UInt32;
    Code        : UInt32;
    ProcessedPos: UInt32;
    CheckDicSize: UInt32;
    Reps        : array[0..3] of UInt32;
    State       : UInt32;
    RemainLen   : UInt32;
  end;

  TLzmaDec = class
  private
    FC           : TLzmaDecCore;   // hot state, shared with the asm loop
    FNumProbs    : UInt32;
    FDicFullSize : SizeT;    // target size; we grow up to this
    FOwnsDic     : Boolean;
    FTempBufSize : UInt32;
    FTempBuf     : array[0..LZMA_REQUIRED_INPUT_MAX - 1] of Byte;

    function  AllocateProbs2(const NewProp: TLzmaProps): SRes;
    procedure FreeProbs;
    procedure FreeDic;
    function  DecodeReal(Limit: SizeT; BufLimit: PByte): SRes;
    function  DecodeReal2(Limit: SizeT; BufLimit: PByte): SRes;
    procedure WriteRem(Limit: SizeT);
    function  TryDummy(Buf: PByte; var BufOut: PByte): Integer;
    procedure UpdateWithUncompressed(Src: PByte; Size: SizeT);
  public
    destructor Destroy; override;

    { Decodes 5 props bytes and allocates probabilities + (growing) dictionary }
    function  Allocate(PropData: PByte; PropSize: Cardinal): SRes;
    { Allocates probabilities only; use with SetExternalDic }
    function  AllocateProbs(PropData: PByte; PropSize: Cardinal): SRes;
    { Use a caller-owned buffer as the dictionary (one-shot / known-size
      decoding, no copy).  The buffer must hold the whole output. }
    procedure SetExternalDic(Dest: PByte; Size: SizeT);
    { Limits the dictionary to the known total output size (optional; saves
      memory when the output size is known up front). }
    procedure LimitDicToOutputSize(OutSize: UInt64);

    procedure Init;
    procedure InitDicAndState(InitDic, InitState: Boolean);

    { Low-level: decode into the internal dictionary up to DicLimit }
    function  DecodeToDic(DicLimit: SizeT; Src: PByte; var SrcLen: SizeT;
                          FinishMode: TLzmaFinishMode;
                          out Status: TLzmaStatus): SRes;
    { Decode into a caller buffer (dictionary is managed internally) }
    function  DecodeToBuf(Dest: PByte; var DestLen: SizeT;
                          Src: PByte; var SrcLen: SizeT;
                          FinishMode: TLzmaFinishMode;
                          out Status: TLzmaStatus): SRes;
    { Called when FDicPos reached FDicBufSize: grow or wrap. }
    function  PrepareDicWrap: Boolean;

    property Props: TLzmaProps read FC.Prop;
    property Dic: PByte read FC.Dic;
    property DicPos: SizeT read FC.DicPos;
    property DicBufSize: SizeT read FC.DicBufSize;
  end;

  TLzma2State = (
    l2Control, l2Unpack0, l2Unpack1, l2Pack0, l2Pack1,
    l2Prop, l2Data, l2DataCont, l2Finished, l2Error
  );

  TLzma2Dec = class
  private
    FDec          : TLzmaDec;
    FState        : TLzma2State;
    FControl      : Byte;
    FNeedInitLevel: Byte;
    FIsExtraMode  : Boolean;
    FPackSize     : UInt32;
    FUnpackSize   : UInt32;
    function UpdateState(B: Byte): TLzma2State;
  public
    constructor Create;
    destructor  Destroy; override;

    function  Allocate(Prop: Byte): SRes;
    function  AllocateProbs(Prop: Byte): SRes;
    procedure SetExternalDic(Dest: PByte; Size: SizeT);
    procedure LimitDicToOutputSize(OutSize: UInt64);
    procedure Init;

    function  DecodeToDic(DicLimit: SizeT; Src: PByte; var SrcLen: SizeT;
                          FinishMode: TLzmaFinishMode;
                          out Status: TLzmaStatus): SRes;
    function  DecodeToBuf(Dest: PByte; var DestLen: SizeT;
                          Src: PByte; var SrcLen: SizeT;
                          FinishMode: TLzmaFinishMode;
                          out Status: TLzmaStatus): SRes;

    { True when the decoder is between chunks (used by the MT decoder to
      verify that an independently decoded segment ended cleanly). }
    function  AtChunkBoundary: Boolean;
    function  Finished: Boolean;

    property Decoder: TLzmaDec read FDec;
  end;

function LzmaPropsDecode(out P: TLzmaProps; Data: PByte; Size: Cardinal): SRes;
function Lzma2DicSizeFromProp(Prop: Byte): UInt32;

{ One-call buffer decoders (output buffer is used as dictionary, no copy) }
function LzmaDecode(Dest: PByte; var DestLen: SizeT;
                    Src: PByte; var SrcLen: SizeT;
                    PropData: PByte; PropSize: Cardinal;
                    FinishMode: TLzmaFinishMode;
                    out Status: TLzmaStatus): SRes;

function Lzma2Decode(Dest: PByte; var DestLen: SizeT;
                     Src: PByte; var SrcLen: SizeT;
                     Prop: Byte;
                     FinishMode: TLzmaFinishMode;
                     out Status: TLzmaStatus): SRes;

var
  { True when the asm loop is linked and its record layout check passed.
    Can be set to False at run time (e.g. to compare speeds). }
  LzmaDecUseAsm: Boolean = False;

implementation

const
  kTopValue             = UInt32(1) shl 24;
  kNumBitModelTotalBits = 11;
  kBitModelTotal        = 1 shl kNumBitModelTotalBits;
  kNumMoveBits          = 5;
  RC_INIT_SIZE          = 5;

  kNumPosBitsMax     = 4;
  kNumPosStatesMax   = 1 shl kNumPosBitsMax;
  kLenNumLowBits     = 3;
  kLenNumLowSymbols  = 1 shl kLenNumLowBits;
  kLenNumHighBits    = 8;
  kLenNumHighSymbols = 1 shl kLenNumHighBits;

  LenLow      = 0;
  LenHigh     = LenLow + 2 * (kNumPosStatesMax shl kLenNumLowBits);  // 256
  kNumLenProbs= LenHigh + kLenNumHighSymbols;                       // 512
  LenChoice   = LenLow;
  LenChoice2  = LenLow + (1 shl kLenNumLowBits);                    // 8

  kNumStates          = 12;
  kNumStates2         = 16;
  kNumLitStates       = 7;
  kStartPosModelIndex = 4;
  kEndPosModelIndex   = 14;
  kNumFullDistances   = 1 shl (kEndPosModelIndex shr 1);            // 128
  kNumPosSlotBits     = 6;
  kNumLenToPosStates  = 4;
  kNumAlignBits       = 4;
  kAlignTableSize     = 1 shl kNumAlignBits;
  kMatchMinLen        = 2;
  kMatchSpecLenStart  = kMatchMinLen + kLenNumLowSymbols * 2 + kLenNumHighSymbols; // 274
  kMatchSpecLen_Error_Data = 1 shl 9;                               // 512
  kMatchSpecLen_Error_Fail = kMatchSpecLen_Error_Data - 1;          // 511

  { Probability array layout - identical to the SDK, but based at 0
    (the SDK addresses it from probs+1664 for code-size reasons). }
  SpecPos     = 0;
  IsRep0Long  = SpecPos + kNumFullDistances;                         // 128
  RepLenCoder = IsRep0Long + (kNumStates2 shl kNumPosBitsMax);       // 384
  LenCoder    = RepLenCoder + kNumLenProbs;                          // 896
  IsMatch     = LenCoder + kNumLenProbs;                             // 1408
  Align       = IsMatch + (kNumStates2 shl kNumPosBitsMax);          // 1664
  IsRep       = Align + kAlignTableSize;                             // 1680
  IsRepG0     = IsRep + kNumStates;
  IsRepG1     = IsRepG0 + kNumStates;
  IsRepG2     = IsRepG1 + kNumStates;
  PosSlot     = IsRepG2 + kNumStates;                                // 1728
  Literal     = PosSlot + (kNumLenToPosStates shl kNumPosSlotBits);  // 1984
  NUM_BASE_PROBS = Literal;                                          // 1984
  LZMA_LIT_SIZE  = $300;

  kBadRepCode = UInt32($C0000000 - $400);

  DUMMY_INPUT_EOF = 0;
  DUMMY_LIT       = 1;
  DUMMY_MATCH     = 2;
  DUMMY_REP       = 3;

  DIC_INITIAL_SIZE = 256 * 1024;

{$IFDEF LZMA_DEC_ASM}
  {$IFDEF MSWINDOWS}
    {$L LzmaDecOpt.obj}
  {$ELSE}
    {$L LzmaDecOpt.o}
  {$ENDIF}

{ LzmaDecOpt.asm: decodes symbols until DicPos >= Limit or Buf >= BufLimit.
  Returns 0, or 1 (SZ_ERROR_DATA) with RemainLen >= kMatchSpecLen_Error_Data.
  The object is built for the Windows x64 ABI; FPC on other x86-64 systems
  is told so with ms_abi_default. }
function LzmaDec_DecodeReal_3(P: Pointer; Limit: SizeT; BufLimit: PByte): Integer;
  {$IFDEF FPC}ms_abi_default; external name 'LzmaDec_DecodeReal_3';{$ELSE}external;{$ENDIF}

{ The asm reads TLzmaDecCore by fixed offsets: only enable it when the
  compiler laid the record out like CLzmaDec. }
function AsmLayoutOk: Boolean;
var
  C: TLzmaDecCore;
  B: NativeUInt;
begin
  B := NativeUInt(@C);
  Result := (SizeOf(Pointer) = 8) and
    (NativeUInt(@C.Prop.lc) - B = 0) and (NativeUInt(@C.Prop.lp) - B = 1) and
    (NativeUInt(@C.Prop.pb) - B = 2) and (NativeUInt(@C.Prop.DicSize) - B = 4) and
    (NativeUInt(@C.Probs) - B = 8) and (NativeUInt(@C.Probs1664) - B = 16) and
    (NativeUInt(@C.Dic) - B = 24) and (NativeUInt(@C.DicBufSize) - B = 32) and
    (NativeUInt(@C.DicPos) - B = 40) and (NativeUInt(@C.Buf) - B = 48) and
    (NativeUInt(@C.Range) - B = 56) and (NativeUInt(@C.Code) - B = 60) and
    (NativeUInt(@C.ProcessedPos) - B = 64) and (NativeUInt(@C.CheckDicSize) - B = 68) and
    (NativeUInt(@C.Reps[0]) - B = 72) and (NativeUInt(@C.State) - B = 88) and
    (NativeUInt(@C.RemainLen) - B = 92);
end;
{$ENDIF}

{ ---------------------------------------------------------------------------
  Props
  --------------------------------------------------------------------------- }

function LzmaPropsDecode(out P: TLzmaProps; Data: PByte; Size: Cardinal): SRes;
var
  DicSize: UInt32;
  D: Byte;
begin
  if Size < LZMA_PROPS_SIZE then
    Exit(SZ_ERROR_UNSUPPORTED);
  DicSize := GetUi32(Data + 1);
  if DicSize < LZMA_DIC_MIN then
    DicSize := LZMA_DIC_MIN;
  P.DicSize := DicSize;
  D := Data[0];
  if D >= 9 * 5 * 5 then
    Exit(SZ_ERROR_UNSUPPORTED);
  P.lc := D mod 9;
  D := D div 9;
  P.pb := D div 5;
  P.lp := D mod 5;
  Result := SZ_OK;
end;

function LzmaNumProbs(const P: TLzmaProps): UInt32; inline;
begin
  Result := NUM_BASE_PROBS + (UInt32(LZMA_LIT_SIZE) shl (P.lc + P.lp));
end;

function Lzma2DicSizeFromProp(Prop: Byte): UInt32;
begin
  if Prop >= 40 then
    Result := $FFFFFFFF
  else
    Result := (UInt32(2) or (Prop and 1)) shl (Prop div 2 + 11);
end;

function FullDicBufSize(DictSize: UInt32): SizeT;
var
  Mask, V: UInt64;
begin
  Mask := (1 shl 12) - 1;
  if DictSize >= (UInt32(1) shl 30) then
    Mask := (1 shl 22) - 1
  else if DictSize >= (UInt32(1) shl 22) then
    Mask := (1 shl 20) - 1;
  V := (UInt64(DictSize) + Mask) and not Mask;
  if V > UInt64(High(SizeT)) then
    V := High(SizeT);
  Result := SizeT(V);
end;

{ ---------------------------------------------------------------------------
  TLzmaDec : allocation
  --------------------------------------------------------------------------- }

destructor TLzmaDec.Destroy;
begin
  FreeProbs;
  FreeDic;
  inherited;
end;

procedure TLzmaDec.FreeProbs;
begin
  if FC.Probs <> nil then
    FreeMem(FC.Probs);
  FC.Probs := nil;
  FC.Probs1664 := nil;
  FNumProbs := 0;
end;

procedure TLzmaDec.FreeDic;
begin
  if FOwnsDic and (FC.Dic <> nil) then
    FreeMem(FC.Dic);
  FC.Dic := nil;
  FC.DicBufSize := 0;
  FDicFullSize := 0;
  FOwnsDic := False;
end;

function TLzmaDec.AllocateProbs2(const NewProp: TLzmaProps): SRes;
var
  NumProbs: UInt32;
begin
  NumProbs := LzmaNumProbs(NewProp);
  if (FC.Probs = nil) or (NumProbs <> FNumProbs) then
  begin
    FreeProbs;
    try
      GetMem(FC.Probs, NumProbs * SizeOf(Word));
    except
      on EOutOfMemory do
      begin
        FC.Probs := nil;
        Exit(SZ_ERROR_MEM);
      end;
    end;
    FNumProbs := NumProbs;
    FC.Probs1664 := FC.Probs + Align;   // Align = 1664
  end;
  Result := SZ_OK;
end;

function TLzmaDec.AllocateProbs(PropData: PByte; PropSize: Cardinal): SRes;
var
  NewProp: TLzmaProps;
begin
  Result := LzmaPropsDecode(NewProp, PropData, PropSize);
  if Result <> SZ_OK then Exit;
  Result := AllocateProbs2(NewProp);
  if Result <> SZ_OK then Exit;
  FC.Prop := NewProp;
end;

function TLzmaDec.Allocate(PropData: PByte; PropSize: Cardinal): SRes;
var
  NewProp: TLzmaProps;
  Full, Init: SizeT;
begin
  Result := LzmaPropsDecode(NewProp, PropData, PropSize);
  if Result <> SZ_OK then Exit;
  Result := AllocateProbs2(NewProp);
  if Result <> SZ_OK then Exit;

  Full := FullDicBufSize(NewProp.DicSize);

  if not FOwnsDic then
  begin
    { switching from external-buffer mode back to owned mode }
    FC.Dic := nil;
    FC.DicBufSize := 0;
    FOwnsDic := True;
  end;
  FDicFullSize := Full;

  if FC.Dic = nil then
  begin
    Init := DIC_INITIAL_SIZE;
    if Init > Full then
      Init := Full;
    try
      GetMem(FC.Dic, Init);
    except
      on EOutOfMemory do
      begin
        FC.Dic := nil;
        FreeProbs;
        Exit(SZ_ERROR_MEM);
      end;
    end;
    FC.DicBufSize := Init;
  end;
  { An existing buffer larger than Full is fine: it just wraps later. }
  FC.Prop := NewProp;
end;

procedure TLzmaDec.SetExternalDic(Dest: PByte; Size: SizeT);
begin
  FreeDic;
  FC.Dic := Dest;
  FC.DicBufSize := Size;
  FDicFullSize := Size;
  FOwnsDic := False;
end;

procedure TLzmaDec.LimitDicToOutputSize(OutSize: UInt64);
var
  Lim: SizeT;
begin
  if not FOwnsDic then Exit;
  if OutSize < LZMA_DIC_MIN then OutSize := LZMA_DIC_MIN;
  if OutSize > UInt64(High(SizeT)) then Exit;
  Lim := SizeT(OutSize);
  if Lim < FDicFullSize then
  begin
    if Lim < FC.DicBufSize then
      Lim := FC.DicBufSize;   // never shrink a live buffer
    FDicFullSize := Lim;
  end;
end;

function TLzmaDec.PrepareDicWrap: Boolean;
var
  NewSize: SizeT;
begin
  Result := True;
  if FOwnsDic and (FC.DicBufSize < FDicFullSize) then
  begin
    { No wrap has happened yet: every byte written since Init() is at its
      linear position, so a realloc keeps all match distances valid. }
    if FC.DicBufSize >= FDicFullSize div 2 then
      NewSize := FDicFullSize
    else
    begin
      NewSize := FC.DicBufSize * 2;
      if NewSize < 64 * 1024 then NewSize := 64 * 1024;
      if NewSize > FDicFullSize then NewSize := FDicFullSize;
    end;
    try
      ReallocMem(FC.Dic, NewSize);
    except
      on EOutOfMemory do
        Exit(False);
    end;
    FC.DicBufSize := NewSize;
  end
  else
    FC.DicPos := 0;
end;

{ ---------------------------------------------------------------------------
  TLzmaDec : init
  --------------------------------------------------------------------------- }

procedure TLzmaDec.InitDicAndState(InitDic, InitState: Boolean);
begin
  FC.RemainLen := kMatchSpecLenStart + 1;
  FTempBufSize := 0;
  if InitDic then
  begin
    FC.ProcessedPos := 0;
    FC.CheckDicSize := 0;
    FC.RemainLen := kMatchSpecLenStart + 2;
  end;
  if InitState then
    FC.RemainLen := kMatchSpecLenStart + 2;
end;

procedure TLzmaDec.Init;
begin
  FC.DicPos := 0;
  InitDicAndState(True, True);
end;

{ ---------------------------------------------------------------------------
  TLzmaDec : the main decoding loop  (LZMA_DECODE_REAL)
  --------------------------------------------------------------------------- }

function TLzmaDec.DecodeReal(Limit: SizeT; BufLimit: PByte): SRes;
var
  probs, prob, probLit, probLen: PWord;
  state, posState, symbol, matchByte, offs, bit, ttt, len, curLen,
  numDirectBits, posSlotV, t: Cardinal;
  rep0, rep1, rep2, rep3, distance, m, i: UInt32;
  pbMask, lc, lpMask: Cardinal;
  dic, dest, lim: PByte;
  dicBufSize, dicPos, rem, pos: SizeT;
  srcOfs: NativeInt;
  processedPos, checkDicSize: UInt32;
  buf: PByte;
  range, code, bound: UInt32;
  prevByte: Cardinal;
begin
  probs := FC.Probs;
  state := FC.State;
  rep0 := FC.Reps[0]; rep1 := FC.Reps[1]; rep2 := FC.Reps[2]; rep3 := FC.Reps[3];
  pbMask := (Cardinal(1) shl FC.Prop.pb) - 1;
  lc := FC.Prop.lc;
  lpMask := (Cardinal($100) shl FC.Prop.lp) - (Cardinal($100) shr lc);

  dic := FC.Dic;
  dicBufSize := FC.DicBufSize;
  dicPos := FC.DicPos;

  processedPos := FC.ProcessedPos;
  checkDicSize := FC.CheckDicSize;
  len := 0;

  buf := FC.Buf;
  range := FC.Range;
  code := FC.Code;

  repeat
    posState := (processedPos and pbMask) shl 4;

    prob := probs + (IsMatch + posState + state);
    ttt := prob^;
    if range < kTopValue then begin range := range shl 8; code := (code shl 8) or buf^; Inc(buf); end;
    bound := (range shr kNumBitModelTotalBits) * ttt;
    if code < bound then
    begin
      { ---------------- literal ---------------- }
      range := bound;
      prob^ := Word(ttt + ((kBitModelTotal - ttt) shr kNumMoveBits));
      prob := probs + Literal;
      if (processedPos <> 0) or (checkDicSize <> 0) then
      begin
        if dicPos = 0 then
          prevByte := dic[dicBufSize - 1]
        else
          prevByte := dic[dicPos - 1];
        Inc(prob, 3 * ((((processedPos shl 8) + prevByte) and lpMask) shl lc));
      end;
      Inc(processedPos);

      if state < kNumLitStates then
      begin
        if state < 4 then state := 0 else Dec(state, 3);
        symbol := 1;
        repeat
          ttt := prob[symbol];
          if range < kTopValue then begin range := range shl 8; code := (code shl 8) or buf^; Inc(buf); end;
          bound := (range shr kNumBitModelTotalBits) * ttt;
          if code < bound then
          begin
            range := bound;
            prob[symbol] := Word(ttt + ((kBitModelTotal - ttt) shr kNumMoveBits));
            symbol := symbol + symbol;
          end
          else
          begin
            Dec(range, bound); Dec(code, bound);
            prob[symbol] := Word(ttt - (ttt shr kNumMoveBits));
            symbol := symbol + symbol + 1;
          end;
        until symbol >= $100;
      end
      else
      begin
        if dicPos < rep0 then
          matchByte := dic[dicPos - rep0 + dicBufSize]
        else
          matchByte := dic[dicPos - rep0];
        offs := $100;
        if state < 10 then Dec(state, 3) else Dec(state, 6);
        symbol := 1;
        repeat
          matchByte := matchByte + matchByte;
          bit := offs;
          offs := offs and matchByte;
          probLit := prob + (offs + bit + symbol);
          ttt := probLit^;
          if range < kTopValue then begin range := range shl 8; code := (code shl 8) or buf^; Inc(buf); end;
          bound := (range shr kNumBitModelTotalBits) * ttt;
          if code < bound then
          begin
            range := bound;
            probLit^ := Word(ttt + ((kBitModelTotal - ttt) shr kNumMoveBits));
            symbol := symbol + symbol;
            offs := offs xor bit;
          end
          else
          begin
            Dec(range, bound); Dec(code, bound);
            probLit^ := Word(ttt - (ttt shr kNumMoveBits));
            symbol := symbol + symbol + 1;
          end;
        until symbol >= $100;
      end;

      dic[dicPos] := Byte(symbol);
      Inc(dicPos);
      Continue;
    end;

    { ---------------- match / rep ---------------- }
    Dec(range, bound); Dec(code, bound);
    prob^ := Word(ttt - (ttt shr kNumMoveBits));

    prob := probs + (IsRep + state);
    ttt := prob^;
    if range < kTopValue then begin range := range shl 8; code := (code shl 8) or buf^; Inc(buf); end;
    bound := (range shr kNumBitModelTotalBits) * ttt;
    if code < bound then
    begin
      range := bound;
      prob^ := Word(ttt + ((kBitModelTotal - ttt) shr kNumMoveBits));
      Inc(state, kNumStates);
      prob := probs + LenCoder;
    end
    else
    begin
      Dec(range, bound); Dec(code, bound);
      prob^ := Word(ttt - (ttt shr kNumMoveBits));

      prob := probs + (IsRepG0 + state);
      ttt := prob^;
      if range < kTopValue then begin range := range shl 8; code := (code shl 8) or buf^; Inc(buf); end;
      bound := (range shr kNumBitModelTotalBits) * ttt;
      if code < bound then
      begin
        range := bound;
        prob^ := Word(ttt + ((kBitModelTotal - ttt) shr kNumMoveBits));

        prob := probs + (IsRep0Long + posState + state);
        ttt := prob^;
        if range < kTopValue then begin range := range shl 8; code := (code shl 8) or buf^; Inc(buf); end;
        bound := (range shr kNumBitModelTotalBits) * ttt;
        if code < bound then
        begin
          range := bound;
          prob^ := Word(ttt + ((kBitModelTotal - ttt) shr kNumMoveBits));
          { short rep: one byte at rep0 }
          if dicPos < rep0 then
            dic[dicPos] := dic[dicPos - rep0 + dicBufSize]
          else
            dic[dicPos] := dic[dicPos - rep0];
          Inc(dicPos);
          Inc(processedPos);
          if state < kNumLitStates then state := 9 else state := 11;
          Continue;
        end;
        Dec(range, bound); Dec(code, bound);
        prob^ := Word(ttt - (ttt shr kNumMoveBits));
      end
      else
      begin
        Dec(range, bound); Dec(code, bound);
        prob^ := Word(ttt - (ttt shr kNumMoveBits));

        prob := probs + (IsRepG1 + state);
        ttt := prob^;
        if range < kTopValue then begin range := range shl 8; code := (code shl 8) or buf^; Inc(buf); end;
        bound := (range shr kNumBitModelTotalBits) * ttt;
        if code < bound then
        begin
          range := bound;
          prob^ := Word(ttt + ((kBitModelTotal - ttt) shr kNumMoveBits));
          distance := rep1;
        end
        else
        begin
          Dec(range, bound); Dec(code, bound);
          prob^ := Word(ttt - (ttt shr kNumMoveBits));

          prob := probs + (IsRepG2 + state);
          ttt := prob^;
          if range < kTopValue then begin range := range shl 8; code := (code shl 8) or buf^; Inc(buf); end;
          bound := (range shr kNumBitModelTotalBits) * ttt;
          if code < bound then
          begin
            range := bound;
            prob^ := Word(ttt + ((kBitModelTotal - ttt) shr kNumMoveBits));
            distance := rep2;
          end
          else
          begin
            Dec(range, bound); Dec(code, bound);
            prob^ := Word(ttt - (ttt shr kNumMoveBits));
            distance := rep3;
            rep3 := rep2;
          end;
          rep2 := rep1;
        end;
        rep1 := rep0;
        rep0 := distance;
      end;
      if state < kNumLitStates then state := 8 else state := 11;
      prob := probs + RepLenCoder;
    end;

    { ---------------- length ---------------- }
    probLen := prob + LenChoice;
    ttt := probLen^;
    if range < kTopValue then begin range := range shl 8; code := (code shl 8) or buf^; Inc(buf); end;
    bound := (range shr kNumBitModelTotalBits) * ttt;
    if code < bound then
    begin
      range := bound;
      probLen^ := Word(ttt + ((kBitModelTotal - ttt) shr kNumMoveBits));
      probLen := prob + (LenLow + posState);
      len := 1;
      repeat
        ttt := probLen[len];
        if range < kTopValue then begin range := range shl 8; code := (code shl 8) or buf^; Inc(buf); end;
        bound := (range shr kNumBitModelTotalBits) * ttt;
        if code < bound then
        begin
          range := bound;
          probLen[len] := Word(ttt + ((kBitModelTotal - ttt) shr kNumMoveBits));
          len := len + len;
        end
        else
        begin
          Dec(range, bound); Dec(code, bound);
          probLen[len] := Word(ttt - (ttt shr kNumMoveBits));
          len := len + len + 1;
        end;
      until len >= 8;
      Dec(len, 8);
    end
    else
    begin
      Dec(range, bound); Dec(code, bound);
      probLen^ := Word(ttt - (ttt shr kNumMoveBits));

      probLen := prob + LenChoice2;
      ttt := probLen^;
      if range < kTopValue then begin range := range shl 8; code := (code shl 8) or buf^; Inc(buf); end;
      bound := (range shr kNumBitModelTotalBits) * ttt;
      if code < bound then
      begin
        range := bound;
        probLen^ := Word(ttt + ((kBitModelTotal - ttt) shr kNumMoveBits));
        probLen := prob + (LenLow + posState + (1 shl kLenNumLowBits));
        len := 1;
        repeat
          ttt := probLen[len];
          if range < kTopValue then begin range := range shl 8; code := (code shl 8) or buf^; Inc(buf); end;
          bound := (range shr kNumBitModelTotalBits) * ttt;
          if code < bound then
          begin
            range := bound;
            probLen[len] := Word(ttt + ((kBitModelTotal - ttt) shr kNumMoveBits));
            len := len + len;
          end
          else
          begin
            Dec(range, bound); Dec(code, bound);
            probLen[len] := Word(ttt - (ttt shr kNumMoveBits));
            len := len + len + 1;
          end;
        until len >= 8;
        { len is now 8..15 = kLenNumLowSymbols + symbol }
      end
      else
      begin
        Dec(range, bound); Dec(code, bound);
        probLen^ := Word(ttt - (ttt shr kNumMoveBits));
        probLen := prob + LenHigh;
        len := 1;
        repeat
          ttt := probLen[len];
          if range < kTopValue then begin range := range shl 8; code := (code shl 8) or buf^; Inc(buf); end;
          bound := (range shr kNumBitModelTotalBits) * ttt;
          if code < bound then
          begin
            range := bound;
            probLen[len] := Word(ttt + ((kBitModelTotal - ttt) shr kNumMoveBits));
            len := len + len;
          end
          else
          begin
            Dec(range, bound); Dec(code, bound);
            probLen[len] := Word(ttt - (ttt shr kNumMoveBits));
            len := len + len + 1;
          end;
        until len >= kLenNumHighSymbols;
        len := len - kLenNumHighSymbols + kLenNumLowSymbols * 2;
      end;
    end;

    { ---------------- distance (non-rep match) ---------------- }
    if state >= kNumStates then
    begin
      if len < kNumLenToPosStates then t := len else t := kNumLenToPosStates - 1;
      prob := probs + (PosSlot + (t shl kNumPosSlotBits));
      distance := 1;
      repeat
        ttt := prob[distance];
        if range < kTopValue then begin range := range shl 8; code := (code shl 8) or buf^; Inc(buf); end;
        bound := (range shr kNumBitModelTotalBits) * ttt;
        if code < bound then
        begin
          range := bound;
          prob[distance] := Word(ttt + ((kBitModelTotal - ttt) shr kNumMoveBits));
          distance := distance + distance;
        end
        else
        begin
          Dec(range, bound); Dec(code, bound);
          prob[distance] := Word(ttt - (ttt shr kNumMoveBits));
          distance := distance + distance + 1;
        end;
      until distance >= $40;
      Dec(distance, $40);

      if distance >= kStartPosModelIndex then
      begin
        posSlotV := distance;
        numDirectBits := (distance shr 1) - 1;
        distance := 2 or (distance and 1);
        if posSlotV < kEndPosModelIndex then
        begin
          distance := distance shl numDirectBits;
          prob := probs + SpecPos;
          m := 1;
          Inc(distance);
          repeat
            { REV_BIT_VAR(prob, distance, m) }
            ttt := prob[distance];
            if range < kTopValue then begin range := range shl 8; code := (code shl 8) or buf^; Inc(buf); end;
            bound := (range shr kNumBitModelTotalBits) * ttt;
            if code < bound then
            begin
              range := bound;
              prob[distance] := Word(ttt + ((kBitModelTotal - ttt) shr kNumMoveBits));
              Inc(distance, m);
              m := m + m;
            end
            else
            begin
              Dec(range, bound); Dec(code, bound);
              prob[distance] := Word(ttt - (ttt shr kNumMoveBits));
              m := m + m;
              Inc(distance, m);
            end;
            Dec(numDirectBits);
          until numDirectBits = 0;
          Dec(distance, m);
        end
        else
        begin
          Dec(numDirectBits, kNumAlignBits);
          repeat
            if range < kTopValue then begin range := range shl 8; code := (code shl 8) or buf^; Inc(buf); end;
            range := range shr 1;
            if code >= range then
            begin
              Dec(code, range);
              distance := (distance shl 1) + 1;
            end
            else
              distance := distance shl 1;
            Dec(numDirectBits);
          until numDirectBits = 0;

          prob := probs + Align;
          distance := distance shl kNumAlignBits;
          i := 1;
          { REV_BIT_CONST(prob, i, 1) }
          ttt := prob[i];
          if range < kTopValue then begin range := range shl 8; code := (code shl 8) or buf^; Inc(buf); end;
          bound := (range shr kNumBitModelTotalBits) * ttt;
          if code < bound then
          begin range := bound; prob[i] := Word(ttt + ((kBitModelTotal - ttt) shr kNumMoveBits)); Inc(i, 1); end
          else
          begin Dec(range, bound); Dec(code, bound); prob[i] := Word(ttt - (ttt shr kNumMoveBits)); Inc(i, 2); end;
          { REV_BIT_CONST(prob, i, 2) }
          ttt := prob[i];
          if range < kTopValue then begin range := range shl 8; code := (code shl 8) or buf^; Inc(buf); end;
          bound := (range shr kNumBitModelTotalBits) * ttt;
          if code < bound then
          begin range := bound; prob[i] := Word(ttt + ((kBitModelTotal - ttt) shr kNumMoveBits)); Inc(i, 2); end
          else
          begin Dec(range, bound); Dec(code, bound); prob[i] := Word(ttt - (ttt shr kNumMoveBits)); Inc(i, 4); end;
          { REV_BIT_CONST(prob, i, 4) }
          ttt := prob[i];
          if range < kTopValue then begin range := range shl 8; code := (code shl 8) or buf^; Inc(buf); end;
          bound := (range shr kNumBitModelTotalBits) * ttt;
          if code < bound then
          begin range := bound; prob[i] := Word(ttt + ((kBitModelTotal - ttt) shr kNumMoveBits)); Inc(i, 4); end
          else
          begin Dec(range, bound); Dec(code, bound); prob[i] := Word(ttt - (ttt shr kNumMoveBits)); Inc(i, 8); end;
          { REV_BIT_LAST(prob, i, 8) }
          ttt := prob[i];
          if range < kTopValue then begin range := range shl 8; code := (code shl 8) or buf^; Inc(buf); end;
          bound := (range shr kNumBitModelTotalBits) * ttt;
          if code < bound then
          begin range := bound; prob[i] := Word(ttt + ((kBitModelTotal - ttt) shr kNumMoveBits)); Dec(i, 8); end
          else
          begin Dec(range, bound); Dec(code, bound); prob[i] := Word(ttt - (ttt shr kNumMoveBits)); end;

          distance := distance or i;
          if distance = $FFFFFFFF then
          begin
            len := kMatchSpecLenStart;
            Dec(state, kNumStates);
            Break;
          end;
        end;
      end;

      rep3 := rep2;
      rep2 := rep1;
      rep1 := rep0;
      rep0 := distance + 1;
      if state < kNumStates + kNumLitStates then
        state := kNumLitStates
      else
        state := kNumLitStates + 3;
      if checkDicSize = 0 then
      begin
        if distance >= processedPos then
        begin
          Inc(len, kMatchSpecLen_Error_Data + kMatchMinLen);
          Break;
        end;
      end
      else if distance >= checkDicSize then
      begin
        Inc(len, kMatchSpecLen_Error_Data + kMatchMinLen);
        Break;
      end;
    end;

    Inc(len, kMatchMinLen);

    { ---------------- copy match ---------------- }
    rem := Limit - dicPos;
    if rem = 0 then
      Break;    // resume later; remainLen keeps the pending length

    if rem < len then curLen := Cardinal(rem) else curLen := len;
    if dicPos < rep0 then
      pos := dicPos - rep0 + dicBufSize
    else
      pos := dicPos - rep0;

    Inc(processedPos, curLen);
    Dec(len, curLen);

    if curLen <= dicBufSize - pos then
    begin
      dest := dic + dicPos;
      srcOfs := NativeInt(pos) - NativeInt(dicPos);
      lim := dest + curLen;
      Inc(dicPos, curLen);
      { 8 bytes per step when every source byte of a step is already final
        (source at least 8 behind) or not yet overwritten (source ahead,
        wrapped).  Never writes past lim. }
      if (curLen >= 8) and ((srcOfs <= -8) or (srcOfs >= 0)) then
      begin
        repeat
          PUInt64(dest)^ := PUInt64(dest + srcOfs)^;
          Inc(dest, 8);
        until NativeUInt(lim) - NativeUInt(dest) < 8;
        while dest <> lim do
        begin
          dest^ := (dest + srcOfs)^;
          Inc(dest);
        end;
      end
      else
        repeat
          dest^ := (dest + srcOfs)^;
          Inc(dest);
        until dest = lim;
    end
    else
    begin
      repeat
        dic[dicPos] := dic[pos];
        Inc(dicPos);
        Inc(pos);
        if pos = dicBufSize then
          pos := 0;
        Dec(curLen);
      until curLen = 0;
    end;
  until not ((dicPos < Limit) and (NativeUInt(buf) < NativeUInt(BufLimit)));

  if range < kTopValue then begin range := range shl 8; code := (code shl 8) or buf^; Inc(buf); end;

  FC.Buf := buf;
  FC.Range := range;
  FC.Code := code;
  FC.RemainLen := len;
  FC.DicPos := dicPos;
  FC.ProcessedPos := processedPos;
  FC.Reps[0] := rep0; FC.Reps[1] := rep1; FC.Reps[2] := rep2; FC.Reps[3] := rep3;
  FC.State := state;
  if len >= kMatchSpecLen_Error_Data then
    Result := SZ_ERROR_DATA
  else
    Result := SZ_OK;
end;

procedure TLzmaDec.WriteRem(Limit: SizeT);
var
  len: Cardinal;
  dicPos, rem, rep0, dicBufSize: SizeT;
  dic: PByte;
begin
  len := FC.RemainLen;
  if len = 0 then Exit;
  dicPos := FC.DicPos;
  rem := Limit - dicPos;
  if rem < len then
  begin
    len := Cardinal(rem);
    if len = 0 then Exit;
  end;
  if (FC.CheckDicSize = 0) and (FC.Prop.DicSize - FC.ProcessedPos <= len) then
    FC.CheckDicSize := FC.Prop.DicSize;
  Inc(FC.ProcessedPos, len);
  Dec(FC.RemainLen, len);
  dic := FC.Dic;
  rep0 := FC.Reps[0];
  dicBufSize := FC.DicBufSize;
  repeat
    if dicPos < rep0 then
      dic[dicPos] := dic[dicPos - rep0 + dicBufSize]
    else
      dic[dicPos] := dic[dicPos - rep0];
    Inc(dicPos);
    Dec(len);
  until len = 0;
  FC.DicPos := dicPos;
end;

function TLzmaDec.DecodeReal2(Limit: SizeT; BufLimit: PByte): SRes;
var
  rem: UInt32;
begin
  if FC.CheckDicSize = 0 then
  begin
    rem := FC.Prop.DicSize - FC.ProcessedPos;
    if Limit - FC.DicPos > rem then
      Limit := FC.DicPos + rem;
  end;
  {$IFDEF LZMA_DEC_ASM}
  if LzmaDecUseAsm then
    Result := LzmaDec_DecodeReal_3(@FC, Limit, BufLimit)
  else
  {$ENDIF}
    Result := DecodeReal(Limit, BufLimit);
  if (FC.CheckDicSize = 0) and (FC.ProcessedPos >= FC.Prop.DicSize) then
    FC.CheckDicSize := FC.Prop.DicSize;
end;

{ Look-ahead decoder for one symbol without changing state.
  Returns DUMMY_INPUT_EOF / DUMMY_LIT / DUMMY_MATCH / DUMMY_REP }
function TLzmaDec.TryDummy(Buf: PByte; var BufOut: PByte): Integer;
var
  range, code, bound: UInt32;
  bufLimit: PByte;
  probs, prob, probLen: PWord;
  state, posState, ttt, symbol, matchByte, offs, bit, len,
  limit, offset, posSlotV, numDirectBits, i, m, t: Cardinal;
  res: Integer;
  b: Integer;
  prevByte: Cardinal;

  { decode one bit without updating probabilities:
    0 / 1, or -1 when more input is needed }
  function BitCheck(p: PWord): Integer;
  begin
    ttt := p^;
    if range < kTopValue then
    begin
      if NativeUInt(Buf) >= NativeUInt(bufLimit) then Exit(-1);
      range := range shl 8;
      code := (code shl 8) or Buf^;
      Inc(Buf);
    end;
    bound := (range shr kNumBitModelTotalBits) * ttt;
    if code < bound then
    begin
      range := bound;
      Result := 0;
    end
    else
    begin
      Dec(range, bound);
      Dec(code, bound);
      Result := 1;
    end;
  end;

label
  Eof, Done;
begin
  range := FC.Range;
  code := FC.Code;
  bufLimit := BufOut;
  probs := FC.Probs;
  state := FC.State;

  posState := (FC.ProcessedPos and ((Cardinal(1) shl FC.Prop.pb) - 1)) shl 4;

  prob := probs + (IsMatch + posState + state);
  b := BitCheck(prob); if b < 0 then goto Eof;
  if b = 0 then
  begin
    prob := probs + Literal;
    if (FC.CheckDicSize <> 0) or (FC.ProcessedPos <> 0) then
    begin
      if FC.DicPos = 0 then prevByte := FC.Dic[FC.DicBufSize - 1]
      else prevByte := FC.Dic[FC.DicPos - 1];
      Inc(prob, LZMA_LIT_SIZE *
        (((FC.ProcessedPos and ((Cardinal(1) shl FC.Prop.lp) - 1)) shl FC.Prop.lc) +
         (prevByte shr (8 - FC.Prop.lc))));
    end;
    if state < kNumLitStates then
    begin
      symbol := 1;
      repeat
        b := BitCheck(prob + symbol); if b < 0 then goto Eof;
        symbol := symbol + symbol + Cardinal(b);
      until symbol >= $100;
    end
    else
    begin
      if FC.DicPos < FC.Reps[0] then
        matchByte := FC.Dic[FC.DicPos - FC.Reps[0] + FC.DicBufSize]
      else
        matchByte := FC.Dic[FC.DicPos - FC.Reps[0]];
      offs := $100;
      symbol := 1;
      repeat
        matchByte := matchByte + matchByte;
        bit := offs;
        offs := offs and matchByte;
        b := BitCheck(prob + (offs + bit + symbol)); if b < 0 then goto Eof;
        if b = 0 then
        begin
          symbol := symbol + symbol;
          offs := offs xor bit;
        end
        else
          symbol := symbol + symbol + 1;
      until symbol >= $100;
    end;
    res := DUMMY_LIT;
  end
  else
  begin
    prob := probs + (IsRep + state);
    b := BitCheck(prob); if b < 0 then goto Eof;
    if b = 0 then
    begin
      state := 0;
      prob := probs + LenCoder;
      res := DUMMY_MATCH;
    end
    else
    begin
      res := DUMMY_REP;
      prob := probs + (IsRepG0 + state);
      b := BitCheck(prob); if b < 0 then goto Eof;
      if b = 0 then
      begin
        prob := probs + (IsRep0Long + posState + state);
        b := BitCheck(prob); if b < 0 then goto Eof;
        if b = 0 then
          goto Done;   // short rep
      end
      else
      begin
        prob := probs + (IsRepG1 + state);
        b := BitCheck(prob); if b < 0 then goto Eof;
        if b <> 0 then
        begin
          prob := probs + (IsRepG2 + state);
          b := BitCheck(prob); if b < 0 then goto Eof;
        end;
      end;
      state := kNumStates;
      prob := probs + RepLenCoder;
    end;

    probLen := prob + LenChoice;
    b := BitCheck(probLen); if b < 0 then goto Eof;
    if b = 0 then
    begin
      probLen := prob + (LenLow + posState);
      offset := 0;
      limit := 1 shl kLenNumLowBits;
    end
    else
    begin
      probLen := prob + LenChoice2;
      b := BitCheck(probLen); if b < 0 then goto Eof;
      if b = 0 then
      begin
        probLen := prob + (LenLow + posState + (1 shl kLenNumLowBits));
        offset := kLenNumLowSymbols;
        limit := 1 shl kLenNumLowBits;
      end
      else
      begin
        probLen := prob + LenHigh;
        offset := kLenNumLowSymbols * 2;
        limit := 1 shl kLenNumHighBits;
      end;
    end;
    len := 1;
    repeat
      b := BitCheck(probLen + len); if b < 0 then goto Eof;
      len := len + len + Cardinal(b);
    until len >= limit;
    len := len - limit + offset;

    if state < 4 then
    begin
      if len < kNumLenToPosStates - 1 then t := len else t := kNumLenToPosStates - 1;
      prob := probs + (PosSlot + (t shl kNumPosSlotBits));
      posSlotV := 1;
      repeat
        b := BitCheck(prob + posSlotV); if b < 0 then goto Eof;
        posSlotV := posSlotV + posSlotV + Cardinal(b);
      until posSlotV >= (1 shl kNumPosSlotBits);
      Dec(posSlotV, 1 shl kNumPosSlotBits);

      if posSlotV >= kStartPosModelIndex then
      begin
        numDirectBits := (posSlotV shr 1) - 1;
        if posSlotV < kEndPosModelIndex then
          prob := probs + (SpecPos + ((2 or (posSlotV and 1)) shl numDirectBits))
        else
        begin
          Dec(numDirectBits, kNumAlignBits);
          repeat
            if range < kTopValue then
            begin
              if NativeUInt(Buf) >= NativeUInt(bufLimit) then goto Eof;
              range := range shl 8;
              code := (code shl 8) or Buf^;
              Inc(Buf);
            end;
            range := range shr 1;
            if code >= range then
              Dec(code, range);
            Dec(numDirectBits);
          until numDirectBits = 0;
          prob := probs + Align;
          numDirectBits := kNumAlignBits;
        end;
        i := 1;
        m := 1;
        repeat
          b := BitCheck(prob + i); if b < 0 then goto Eof;
          if b = 0 then
          begin
            Inc(i, m);
            m := m + m;
          end
          else
          begin
            m := m + m;
            Inc(i, m);
          end;
          Dec(numDirectBits);
        until numDirectBits = 0;
      end;
    end;
  end;

Done:
  if range < kTopValue then
  begin
    if NativeUInt(Buf) >= NativeUInt(bufLimit) then goto Eof;
    range := range shl 8;
    code := (code shl 8) or Buf^;
    Inc(Buf);
  end;
  BufOut := Buf;
  Exit(res);

Eof:
  Result := DUMMY_INPUT_EOF;
end;

{ ---------------------------------------------------------------------------
  TLzmaDec : DecodeToDic / DecodeToBuf
  --------------------------------------------------------------------------- }

function TLzmaDec.DecodeToDic(DicLimit: SizeT; Src: PByte; var SrcLen: SizeT;
  FinishMode: TLzmaFinishMode; out Status: TLzmaStatus): SRes;
var
  inSize, processed, numProbs, k: SizeT;
  checkEndMarkNow: Boolean;
  dummyProcessed: NativeInt;
  bufLimit, bufOut, tmp: PByte;
  dummyRes: Integer;
  rem, ahead: Cardinal;
  res: SRes;
begin
  inSize := SrcLen;
  SrcLen := 0;
  Status := lsNotSpecified;

  if FC.RemainLen > kMatchSpecLenStart then
  begin
    if FC.RemainLen > kMatchSpecLenStart + 2 then
    begin
      if FC.RemainLen = kMatchSpecLen_Error_Fail then
        Exit(SZ_ERROR_FAIL)
      else
        Exit(SZ_ERROR_DATA);
    end;

    while (inSize > 0) and (FTempBufSize < RC_INIT_SIZE) do
    begin
      FTempBuf[FTempBufSize] := Src^;
      Inc(FTempBufSize);
      Inc(Src);
      Inc(SrcLen);
      Dec(inSize);
    end;
    if (FTempBufSize <> 0) and (FTempBuf[0] <> 0) then
      Exit(SZ_ERROR_DATA);
    if FTempBufSize < RC_INIT_SIZE then
    begin
      Status := lsNeedsMoreInput;
      Exit(SZ_OK);
    end;
    FC.Code := (UInt32(FTempBuf[1]) shl 24) or (UInt32(FTempBuf[2]) shl 16) or
             (UInt32(FTempBuf[3]) shl 8) or UInt32(FTempBuf[4]);

    if (FC.CheckDicSize = 0) and (FC.ProcessedPos = 0) and (FC.Code >= kBadRepCode) then
      Exit(SZ_ERROR_DATA);

    FC.Range := $FFFFFFFF;
    FTempBufSize := 0;

    if FC.RemainLen > kMatchSpecLenStart + 1 then
    begin
      numProbs := LzmaNumProbs(FC.Prop);
      for k := 0 to numProbs - 1 do
        FC.Probs[k] := kBitModelTotal shr 1;
      FC.Reps[0] := 1; FC.Reps[1] := 1; FC.Reps[2] := 1; FC.Reps[3] := 1;
      FC.State := 0;
    end;
    FC.RemainLen := 0;
  end;

  while True do
  begin
    if FC.RemainLen = kMatchSpecLenStart then
    begin
      if FC.Code <> 0 then
        Exit(SZ_ERROR_DATA);
      Status := lsFinishedWithMark;
      Exit(SZ_OK);
    end;

    WriteRem(DicLimit);

    checkEndMarkNow := False;
    if FC.DicPos >= DicLimit then
    begin
      if (FC.RemainLen = 0) and (FC.Code = 0) then
      begin
        Status := lsMaybeFinishedWithoutMark;
        Exit(SZ_OK);
      end;
      if FinishMode = lfAny then
      begin
        Status := lsNotFinished;
        Exit(SZ_OK);
      end;
      if FC.RemainLen <> 0 then
      begin
        Status := lsNotFinished;
        Exit(SZ_ERROR_DATA);
      end;
      checkEndMarkNow := True;
    end;

    if FTempBufSize = 0 then
    begin
      dummyProcessed := -1;
      if (inSize < LZMA_REQUIRED_INPUT_MAX) or checkEndMarkNow then
      begin
        bufOut := Src + inSize;
        dummyRes := TryDummy(Src, bufOut);
        if dummyRes = DUMMY_INPUT_EOF then
        begin
          if inSize >= LZMA_REQUIRED_INPUT_MAX then
            Break;
          Inc(SrcLen, inSize);
          FTempBufSize := Cardinal(inSize);
          if inSize > 0 then
            Move(Src^, FTempBuf[0], inSize);
          Status := lsNeedsMoreInput;
          Exit(SZ_OK);
        end;

        dummyProcessed := NativeInt(NativeUInt(bufOut) - NativeUInt(Src));
        if (dummyProcessed < 0) or (dummyProcessed > LZMA_REQUIRED_INPUT_MAX) then
          Break;

        if checkEndMarkNow and (dummyRes <> DUMMY_MATCH) then
        begin
          Inc(SrcLen, SizeT(dummyProcessed));
          FTempBufSize := Cardinal(dummyProcessed);
          if dummyProcessed > 0 then
            Move(Src^, FTempBuf[0], dummyProcessed);
          Status := lsNotFinished;
          Exit(SZ_ERROR_DATA);
        end;
        bufLimit := Src;   // decode only one iteration
      end
      else
        bufLimit := Src + inSize - LZMA_REQUIRED_INPUT_MAX;

      FC.Buf := Src;
      res := DecodeReal2(DicLimit, bufLimit);
      processed := SizeT(NativeUInt(FC.Buf) - NativeUInt(Src));

      if dummyProcessed < 0 then
      begin
        if processed > inSize then
          Break;
      end
      else if SizeT(dummyProcessed) <> processed then
        Break;

      Inc(Src, processed);
      Dec(inSize, processed);
      Inc(SrcLen, processed);

      if res <> SZ_OK then
      begin
        FC.RemainLen := kMatchSpecLen_Error_Data;
        Exit(SZ_ERROR_DATA);
      end;
      Continue;
    end;

    { we have some data in FTempBuf }
    rem := FTempBufSize;
    ahead := 0;
    dummyProcessed := -1;
    while (rem < LZMA_REQUIRED_INPUT_MAX) and (ahead < inSize) do
    begin
      FTempBuf[rem] := Src[ahead];
      Inc(rem);
      Inc(ahead);
    end;

    tmp := @FTempBuf[0];
    if (rem < LZMA_REQUIRED_INPUT_MAX) or checkEndMarkNow then
    begin
      bufOut := tmp + rem;
      dummyRes := TryDummy(tmp, bufOut);
      if dummyRes = DUMMY_INPUT_EOF then
      begin
        if rem >= LZMA_REQUIRED_INPUT_MAX then
          Break;
        FTempBufSize := rem;
        Inc(SrcLen, ahead);
        Status := lsNeedsMoreInput;
        Exit(SZ_OK);
      end;

      dummyProcessed := NativeInt(NativeUInt(bufOut) - NativeUInt(tmp));
      if dummyProcessed < NativeInt(FTempBufSize) then
        Break;

      if checkEndMarkNow and (dummyRes <> DUMMY_MATCH) then
      begin
        Inc(SrcLen, SizeT(dummyProcessed) - FTempBufSize);
        FTempBufSize := Cardinal(dummyProcessed);
        Status := lsNotFinished;
        Exit(SZ_ERROR_DATA);
      end;
    end;

    FC.Buf := tmp;
    res := DecodeReal2(DicLimit, FC.Buf);   // one symbol
    processed := SizeT(NativeUInt(FC.Buf) - NativeUInt(tmp));
    rem := FTempBufSize;

    if dummyProcessed < 0 then
    begin
      if processed > LZMA_REQUIRED_INPUT_MAX then
        Break;
      if processed < rem then
        Break;
    end
    else if SizeT(dummyProcessed) <> processed then
      Break;

    Dec(processed, rem);
    Inc(Src, processed);
    Dec(inSize, processed);
    Inc(SrcLen, processed);
    FTempBufSize := 0;

    if res <> SZ_OK then
    begin
      FC.RemainLen := kMatchSpecLen_Error_Data;
      Exit(SZ_ERROR_DATA);
    end;
  end;

  { unexpected internal error }
  FC.RemainLen := kMatchSpecLen_Error_Fail;
  Result := SZ_ERROR_FAIL;
end;

function TLzmaDec.DecodeToBuf(Dest: PByte; var DestLen: SizeT;
  Src: PByte; var SrcLen: SizeT; FinishMode: TLzmaFinishMode;
  out Status: TLzmaStatus): SRes;
var
  outSize, inSize, inSizeCur, outSizeCur, dicPos: SizeT;
  curFinishMode: TLzmaFinishMode;
begin
  outSize := DestLen;
  inSize := SrcLen;
  SrcLen := 0;
  DestLen := 0;
  while True do
  begin
    if FC.DicPos = FC.DicBufSize then
      if not PrepareDicWrap then
      begin
        Status := lsNotSpecified;
        Exit(SZ_ERROR_MEM);
      end;
    dicPos := FC.DicPos;
    if outSize > FC.DicBufSize - dicPos then
    begin
      outSizeCur := FC.DicBufSize;
      curFinishMode := lfAny;
    end
    else
    begin
      outSizeCur := dicPos + outSize;
      curFinishMode := FinishMode;
    end;

    inSizeCur := inSize;
    Result := DecodeToDic(outSizeCur, Src, inSizeCur, curFinishMode, Status);
    Inc(Src, inSizeCur);
    Dec(inSize, inSizeCur);
    Inc(SrcLen, inSizeCur);
    outSizeCur := FC.DicPos - dicPos;
    if outSizeCur > 0 then
      Move((FC.Dic + dicPos)^, Dest^, outSizeCur);
    Inc(Dest, outSizeCur);
    Dec(outSize, outSizeCur);
    Inc(DestLen, outSizeCur);
    if Result <> SZ_OK then
      Exit;
    if (outSizeCur = 0) or (outSize = 0) then
      Exit(SZ_OK);
  end;
end;

procedure TLzmaDec.UpdateWithUncompressed(Src: PByte; Size: SizeT);
begin
  Move(Src^, (FC.Dic + FC.DicPos)^, Size);
  Inc(FC.DicPos, Size);
  if (FC.CheckDicSize = 0) and (FC.Prop.DicSize - FC.ProcessedPos <= Size) then
    FC.CheckDicSize := FC.Prop.DicSize;
  Inc(FC.ProcessedPos, UInt32(Size));
end;

{ ---------------------------------------------------------------------------
  One-call LZMA decode (output buffer used as dictionary)
  --------------------------------------------------------------------------- }

function LzmaDecode(Dest: PByte; var DestLen: SizeT; Src: PByte; var SrcLen: SizeT;
  PropData: PByte; PropSize: Cardinal; FinishMode: TLzmaFinishMode;
  out Status: TLzmaStatus): SRes;
var
  Dec: TLzmaDec;
  outSize, inSize: SizeT;
begin
  outSize := DestLen;
  inSize := SrcLen;
  DestLen := 0;
  SrcLen := 0;
  Status := lsNotSpecified;
  if inSize < RC_INIT_SIZE then
    Exit(SZ_ERROR_INPUT_EOF);
  Dec := TLzmaDec.Create;
  try
    Result := Dec.AllocateProbs(PropData, PropSize);
    if Result <> SZ_OK then Exit;
    Dec.SetExternalDic(Dest, outSize);
    Dec.Init;
    SrcLen := inSize;
    Result := Dec.DecodeToDic(outSize, Src, SrcLen, FinishMode, Status);
    DestLen := Dec.FC.DicPos;
    if (Result = SZ_OK) and (Status = lsNeedsMoreInput) then
      Result := SZ_ERROR_INPUT_EOF;
  finally
    Dec.FC.Dic := nil;  // external buffer - not ours
    Dec.Free;
  end;
end;

{ ---------------------------------------------------------------------------
  TLzma2Dec
  --------------------------------------------------------------------------- }

const
  LZMA2_CONTROL_COPY_RESET_DIC = 1;
  LZMA2_LCLP_MAX = 4;

constructor TLzma2Dec.Create;
begin
  inherited Create;
  FDec := TLzmaDec.Create;
end;

destructor TLzma2Dec.Destroy;
begin
  FDec.Free;
  inherited;
end;

procedure Lzma2GetOldProps(Prop: Byte; out Props: array of Byte);
var
  DicSize: UInt32;
begin
  DicSize := Lzma2DicSizeFromProp(Prop);
  Props[0] := LZMA2_LCLP_MAX;
  Props[1] := Byte(DicSize);
  Props[2] := Byte(DicSize shr 8);
  Props[3] := Byte(DicSize shr 16);
  Props[4] := Byte(DicSize shr 24);
end;

function TLzma2Dec.AllocateProbs(Prop: Byte): SRes;
var
  Props: array[0..LZMA_PROPS_SIZE - 1] of Byte;
begin
  if Prop > 40 then
    Exit(SZ_ERROR_UNSUPPORTED);
  Lzma2GetOldProps(Prop, Props);
  Result := FDec.AllocateProbs(@Props[0], LZMA_PROPS_SIZE);
end;

function TLzma2Dec.Allocate(Prop: Byte): SRes;
var
  Props: array[0..LZMA_PROPS_SIZE - 1] of Byte;
begin
  if Prop > 40 then
    Exit(SZ_ERROR_UNSUPPORTED);
  Lzma2GetOldProps(Prop, Props);
  Result := FDec.Allocate(@Props[0], LZMA_PROPS_SIZE);
end;

procedure TLzma2Dec.SetExternalDic(Dest: PByte; Size: SizeT);
begin
  FDec.SetExternalDic(Dest, Size);
end;

procedure TLzma2Dec.LimitDicToOutputSize(OutSize: UInt64);
begin
  FDec.LimitDicToOutputSize(OutSize);
end;

procedure TLzma2Dec.Init;
begin
  FState := l2Control;
  FNeedInitLevel := $E0;
  FIsExtraMode := False;
  FUnpackSize := 0;
  FDec.Init;
end;

function TLzma2Dec.AtChunkBoundary: Boolean;
begin
  Result := FState = l2Control;
end;

function TLzma2Dec.Finished: Boolean;
begin
  Result := FState = l2Finished;
end;

function TLzma2Dec.UpdateState(B: Byte): TLzma2State;
var
  lc, lp: Cardinal;
begin
  case FState of
    l2Control:
      begin
        FIsExtraMode := False;
        FControl := B;
        if B = 0 then
          Exit(l2Finished);
        if (FControl and $80) = 0 then   // uncompressed chunk
        begin
          if B = LZMA2_CONTROL_COPY_RESET_DIC then
            FNeedInitLevel := $C0
          else if (B > 2) or (FNeedInitLevel = $E0) then
            Exit(l2Error);
        end
        else
        begin
          if B < FNeedInitLevel then
            Exit(l2Error);
          FNeedInitLevel := 0;
          FUnpackSize := UInt32(B and $1F) shl 16;
        end;
        Result := l2Unpack0;
      end;
    l2Unpack0:
      begin
        FUnpackSize := FUnpackSize or (UInt32(B) shl 8);
        Result := l2Unpack1;
      end;
    l2Unpack1:
      begin
        FUnpackSize := FUnpackSize or UInt32(B);
        Inc(FUnpackSize);
        if (FControl and $80) = 0 then
          Result := l2Data
        else
          Result := l2Pack0;
      end;
    l2Pack0:
      begin
        FPackSize := UInt32(B) shl 8;
        Result := l2Pack1;
      end;
    l2Pack1:
      begin
        FPackSize := FPackSize or UInt32(B);
        Inc(FPackSize);
        if (FControl and $40) <> 0 then
          Result := l2Prop
        else
          Result := l2Data;
      end;
    l2Prop:
      begin
        if B >= 9 * 5 * 5 then
          Exit(l2Error);
        lc := B mod 9;
        B := B div 9;
        FDec.FC.Prop.pb := B div 5;
        lp := B mod 5;
        if lc + lp > LZMA2_LCLP_MAX then
          Exit(l2Error);
        FDec.FC.Prop.lc := lc;
        FDec.FC.Prop.lp := lp;
        Result := l2Data;
      end;
  else
    Result := l2Error;
  end;
end;

function TLzma2Dec.DecodeToDic(DicLimit: SizeT; Src: PByte; var SrcLen: SizeT;
  FinishMode: TLzmaFinishMode; out Status: TLzmaStatus): SRes;
var
  inSize, dicPos, inCur, outCur: SizeT;
  curFinishMode: TLzmaFinishMode;
  initDic, initState: Boolean;
  res: SRes;
begin
  inSize := SrcLen;
  SrcLen := 0;
  Status := lsNotSpecified;

  while FState <> l2Error do
  begin
    if FState = l2Finished then
    begin
      Status := lsFinishedWithMark;
      Exit(SZ_OK);
    end;

    dicPos := FDec.FC.DicPos;

    if (dicPos = DicLimit) and (FinishMode = lfAny) then
    begin
      Status := lsNotFinished;
      Exit(SZ_OK);
    end;

    if (FState <> l2Data) and (FState <> l2DataCont) then
    begin
      if SrcLen = inSize then
      begin
        Status := lsNeedsMoreInput;
        Exit(SZ_OK);
      end;
      Inc(SrcLen);
      FState := UpdateState(Src^);
      Inc(Src);
      if (dicPos = DicLimit) and (FState <> l2Finished) then
        Break;
      Continue;
    end;

    inCur := inSize - SrcLen;
    outCur := DicLimit - dicPos;
    curFinishMode := lfAny;

    if outCur >= FUnpackSize then
    begin
      outCur := FUnpackSize;
      curFinishMode := lfEnd;
    end;

    if (FControl and $80) = 0 then
    begin
      { uncompressed chunk }
      if inCur = 0 then
      begin
        Status := lsNeedsMoreInput;
        Exit(SZ_OK);
      end;

      if FState = l2Data then
      begin
        initDic := FControl = LZMA2_CONTROL_COPY_RESET_DIC;
        FDec.InitDicAndState(initDic, False);
      end;

      if inCur > outCur then
        inCur := outCur;
      if inCur = 0 then
        Break;

      FDec.UpdateWithUncompressed(Src, inCur);

      Inc(Src, inCur);
      Inc(SrcLen, inCur);
      Dec(FUnpackSize, UInt32(inCur));
      if FUnpackSize = 0 then
        FState := l2Control
      else
        FState := l2DataCont;
    end
    else
    begin
      if FState = l2Data then
      begin
        initDic := FControl >= $E0;
        initState := FControl >= $A0;
        FDec.InitDicAndState(initDic, initState);
        FState := l2DataCont;
      end;

      if inCur > FPackSize then
        inCur := FPackSize;

      res := FDec.DecodeToDic(dicPos + outCur, Src, inCur, curFinishMode, Status);

      Inc(Src, inCur);
      Inc(SrcLen, inCur);
      Dec(FPackSize, UInt32(inCur));
      outCur := FDec.FC.DicPos - dicPos;
      Dec(FUnpackSize, UInt32(outCur));

      if res <> SZ_OK then
        Break;

      if Status = lsNeedsMoreInput then
      begin
        if FPackSize = 0 then
          Break;
        Exit(SZ_OK);
      end;

      if (inCur = 0) and (outCur = 0) then
      begin
        if (Status <> lsMaybeFinishedWithoutMark) or (FUnpackSize <> 0) or
           (FPackSize <> 0) then
          Break;
        FState := l2Control;
      end;

      Status := lsNotSpecified;
    end;
  end;

  Status := lsNotSpecified;
  FState := l2Error;
  Result := SZ_ERROR_DATA;
end;

function TLzma2Dec.DecodeToBuf(Dest: PByte; var DestLen: SizeT;
  Src: PByte; var SrcLen: SizeT; FinishMode: TLzmaFinishMode;
  out Status: TLzmaStatus): SRes;
var
  outSize, inSize, inCur, outCur, dicPos: SizeT;
  curFinishMode: TLzmaFinishMode;
begin
  outSize := DestLen;
  inSize := SrcLen;
  SrcLen := 0;
  DestLen := 0;

  while True do
  begin
    if FDec.FC.DicPos = FDec.FC.DicBufSize then
      if not FDec.PrepareDicWrap then
      begin
        Status := lsNotSpecified;
        Exit(SZ_ERROR_MEM);
      end;
    dicPos := FDec.FC.DicPos;
    curFinishMode := lfAny;
    outCur := FDec.FC.DicBufSize - dicPos;

    if outCur >= outSize then
    begin
      outCur := outSize;
      curFinishMode := FinishMode;
    end;

    inCur := inSize;
    Result := DecodeToDic(dicPos + outCur, Src, inCur, curFinishMode, Status);

    Inc(Src, inCur);
    Dec(inSize, inCur);
    Inc(SrcLen, inCur);
    outCur := FDec.FC.DicPos - dicPos;
    if outCur > 0 then
      Move((FDec.FC.Dic + dicPos)^, Dest^, outCur);
    Inc(Dest, outCur);
    Dec(outSize, outCur);
    Inc(DestLen, outCur);
    if Result <> SZ_OK then
      Exit;
    if (outCur = 0) or (outSize = 0) then
      Exit(SZ_OK);
  end;
end;

function Lzma2Decode(Dest: PByte; var DestLen: SizeT; Src: PByte; var SrcLen: SizeT;
  Prop: Byte; FinishMode: TLzmaFinishMode; out Status: TLzmaStatus): SRes;
var
  Dec: TLzma2Dec;
  outSize, inSize: SizeT;
begin
  outSize := DestLen;
  inSize := SrcLen;
  DestLen := 0;
  SrcLen := 0;
  Status := lsNotSpecified;
  Dec := TLzma2Dec.Create;
  try
    Result := Dec.AllocateProbs(Prop);
    if Result <> SZ_OK then Exit;
    Dec.SetExternalDic(Dest, outSize);
    Dec.Init;
    SrcLen := inSize;
    Result := Dec.DecodeToDic(outSize, Src, SrcLen, FinishMode, Status);
    DestLen := Dec.FDec.FC.DicPos;
    if (Result = SZ_OK) and (Status = lsNeedsMoreInput) then
      Result := SZ_ERROR_INPUT_EOF;
  finally
    Dec.FDec.FC.Dic := nil;  // external buffer
    Dec.Free;
  end;
end;

{$IFDEF LZMA_DEC_ASM}
initialization
  LzmaDecUseAsm := AsmLayoutOk;
{$ENDIF}
end.
