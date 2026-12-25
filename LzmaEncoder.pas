unit LzmaEncoder;

{ Native Delphi port of LzmaEnc.c (LZMA SDK 24.x), single-threaded match
  finder.  Same algorithms (optimal and fast parsing, price tables), so for
  the same settings it produces the same bytes as the SDK built with
  numThreads = 1.

  Speed note: the SDK can use a 2-thread match finder for one LZMA stream.
  This port gets its multi-core speed from block parallelism instead (MT
  LZMA2 / xz encoders), which scales far better. }

{$IFDEF FPC}{$MODE DELPHI}{$ENDIF}
{$Q-}{$R-}
{$POINTERMATH ON}

interface

uses
  SysUtils, Classes, LzmaTypes, LzmaMatchFinder;

const
  LZMA_PROPS_SIZE     = 5;
  LZMA_MATCH_LEN_MIN  = 2;
  LZMA_MATCH_LEN_MAX  = 273;
  LZMA_NUM_REPS       = 4;

type
  { Same fields and meaning as CLzmaEncProps.  -1 / 0 = "use default". }
  TLzmaEncProps = record
    Level         : Integer;   // 0..9
    DictSize      : UInt32;    // 0 = from level
    Lc, Lp, Pb    : Integer;
    Algo          : Integer;   // 0 = fast, 1 = normal (optimal parsing)
    Fb            : Integer;   // fast bytes 5..273
    BtMode        : Integer;   // 0 = hash chain, 1 = binary tree
    NumHashBytes  : Integer;   // 2..5
    NumHashOutBits: Cardinal;
    Mc            : UInt32;    // match finder cycles
    WriteEndMark  : Cardinal;
    NumThreads    : Integer;   // accepted for compatibility, not used
    ReduceSize    : UInt64;    // estimated input size, reduces dict
    { accepted for compatibility with CLzmaEncProps, not used }
    AffinityGroup  : Int32;
    Affinity       : UInt64;
    AffinityInGroup: UInt64;
    procedure Init;
    procedure Normalize;
    function  GetDictSize: UInt32;
  end;

  { Output sink used by the range coder }
  TLzOutStream = class
  public
    { Returns number of bytes accepted; less than Size means failure }
    function Write(Data: PByte; Size: SizeT): SizeT; virtual; abstract;
  end;

  TLzStreamOut = class(TLzOutStream)
  private
    FStream: TStream;
  public
    constructor Create(AStream: TStream);
    function Write(Data: PByte; Size: SizeT): SizeT; override;
    property Stream: TStream read FStream write FStream;
  end;

  TLzMemOut = class(TLzOutStream)
  public
    Data    : PByte;
    Rem     : SizeT;
    Overflow: Boolean;
    function Write(AData: PByte; Size: SizeT): SizeT; override;
  end;

  TLenEnc = record
    Low : array[0..(16 shl 4) - 1] of Word;   // LZMA_NUM_PB_STATES_MAX << (kLenNumLowBits + 1)
    High: array[0..255] of Word;
  end;

  TLenPriceEnc = record
    TableSize: Cardinal;
    Prices   : array[0..15, 0..271] of UInt32;  // [posState][len - 2]
  end;

  TOptimal = record
    Price: UInt32;
    State: Word;
    Extra: Word;
    Len  : UInt32;
    Dist : UInt32;
    Reps : array[0..LZMA_NUM_REPS - 1] of UInt32;
  end;
  POptimal = ^TOptimal;

  TLzmaSaveState = record
    LitProbs       : PWord;
    State          : Cardinal;
    Reps           : array[0..3] of UInt32;
    PosAlignEncoder: array[0..15] of Word;
    IsRep          : array[0..11] of Word;
    IsRepG0        : array[0..11] of Word;
    IsRepG1        : array[0..11] of Word;
    IsRepG2        : array[0..11] of Word;
    IsMatch        : array[0..11, 0..15] of Word;
    IsRep0Long     : array[0..11, 0..15] of Word;
    PosSlotEncoder : array[0..3, 0..63] of Word;
    PosEncoders    : array[0..127] of Word;
    LenProbs       : TLenEnc;
    RepLenProbs    : TLenEnc;
  end;

  TLzmaEncoder = class
  private
    FMf              : TLzMatchFinder;
    FOptCur          : Cardinal;
    FOptEnd          : Cardinal;
    FLongestMatchLen : Cardinal;
    FNumPairs        : Cardinal;
    FNumAvail        : UInt32;
    FState           : Cardinal;
    FNumFastBytes    : Cardinal;
    FAdditionalOffset: Cardinal;
    FReps            : array[0..3] of UInt32;
    FLpMask, FPbMask : Cardinal;
    FLitProbs        : PWord;
    { range coder }
    FRcRange         : UInt32;
    FRcCache         : Cardinal;
    FRcLow           : UInt64;
    FRcCacheSize     : UInt64;
    FRcBuf           : PByte;
    FRcBufLim        : PByte;
    FRcBufBase       : PByte;
    FRcOut           : TLzOutStream;
    FRcProcessed     : UInt64;
    FRcRes           : SRes;

    FBackRes         : UInt32;
    FLc, FLp, FPb    : Cardinal;
    FLcLp            : Cardinal;
    FFastMode        : Boolean;
    FWriteEndMark    : Boolean;
    FFinished        : Boolean;
    FNeedInit        : Boolean;
    FNowPos64        : UInt64;
    FMatchPriceCount : Cardinal;
    FRepLenEncCounter: Integer;
    FDistTableSize   : Cardinal;
    FDictSize        : UInt32;
    FResult          : SRes;

    FProbPrices      : array[0..127] of UInt32;
    FMatches         : array[0..LZMA_MATCH_LEN_MAX * 2 + 2 - 1] of UInt32;
    FAlignPrices     : array[0..15] of UInt32;
    FPosSlotPrices   : array[0..3, 0..63] of UInt32;
    FDistancesPrices : array[0..3, 0..127] of UInt32;

    FPosAlignEncoder : array[0..15] of Word;
    FIsRep           : array[0..11] of Word;
    FIsRepG0         : array[0..11] of Word;
    FIsRepG1         : array[0..11] of Word;
    FIsRepG2         : array[0..11] of Word;
    FIsMatch         : array[0..11, 0..15] of Word;
    FIsRep0Long      : array[0..11, 0..15] of Word;
    FPosSlotEncoder  : array[0..3, 0..63] of Word;
    FPosEncoders     : array[0..127] of Word;
    FLenProbs        : TLenEnc;
    FRepLenProbs     : TLenEnc;

    FFastPos         : array[0..(1 shl 14) - 1] of Byte;

    FLenEnc          : TLenPriceEnc;
    FRepLenEnc       : TLenPriceEnc;

    FOpt             : array[0..2047] of TOptimal;   // kNumOpts
    FSaveState       : TLzmaSaveState;

    FOwnedOut        : TLzOutStream;
    FProgress        : TLzmaProgressEvent;

    { range coder }
    procedure RcInit;
    procedure RcFlushStream;
    procedure RcShiftLow;
    procedure RcBit(Prob: PWord; Bit: Cardinal);
    procedure RcFlushData;
    function  RcGetProcessed: UInt64;
    procedure LitEncode(Probs: PWord; Sym: UInt32);
    procedure LitEncodeMatched(Probs: PWord; Sym, MatchByte: UInt32);
    procedure RcTreeReverseEncode(Probs: PWord; NumBits, Sym: Cardinal);
    procedure LenEncode(var P: TLenEnc; Sym, PosState: Cardinal);

    { prices }
    procedure InitPriceTables;
    function  LitGetPrice(Probs: PWord; Sym: UInt32): UInt32;
    function  LitMatchedGetPrice(Probs: PWord; Sym, MatchByte: UInt32): UInt32;
    procedure SetPrices3(Probs: PWord; StartPrice: UInt32; Prices: PUInt32);
    procedure LenPriceUpdateTables(var P: TLenPriceEnc; NumPosStates: Cardinal; const Enc: TLenEnc);
    procedure FillAlignPrices;
    procedure FillDistancesPrices;
    function  GetPricePureRep(RepIndex, State, PosState: Cardinal): UInt32;
    function  GetPriceShortRep(State, PosState: Cardinal): UInt32;
    function  GetPriceRep0(State, PosState: Cardinal): UInt32;
    function  GetPosSlot2(Pos: UInt32): Cardinal; inline;
    function  GetPosSlot(Pos: UInt32): Cardinal; inline;
    function  LitProbsAt(Pos: UInt32; PrevByte: Cardinal): PWord; inline;

    { parsing }
    procedure MovePos(Num: Cardinal);
    function  ReadMatchDistances(out NumPairsRes: Cardinal): Cardinal;
    function  Backward(Cur: Cardinal): Cardinal;
    function  GetOptimum(Position: UInt32): Cardinal;
    function  GetOptimumFast: Cardinal;
    procedure WriteEndMarker(PosState: Cardinal);
    function  CheckErrors: SRes;
    function  Flush(NowPos: UInt32): SRes;
    function  CodeOneBlock(MaxPackSize, MaxUnpackSize: UInt32): SRes;

    { setup }
    function  Alloc(KeepWindowSize: UInt32): SRes;
    procedure InitEnc;
    procedure InitPrices;
    function  AllocAndInit(KeepWindowSize: UInt32): SRes;
    function  Encode2: SRes;
    procedure FreeLits;
  public
    constructor Create;
    destructor  Destroy; override;

    function  SetProps(const Props: TLzmaEncProps): SRes;
    procedure SetDataSize(ExpectedDataSize: UInt64);
    function  WriteProperties(Props: PByte; var Size: SizeT): SRes;
    function  IsWriteEndMark: Boolean;

    { Stream encoding: pulls input from Reader, writes to OutStream }
    function  Encode(OutStream: TLzOutStream; Reader: TLzInputReader): SRes;
    { Memory to memory }
    function  MemEncode(Dest: PByte; var DestLen: SizeT; Src: PByte; SrcLen: SizeT;
                        WriteEndMark: Boolean): SRes;

    { Internal interface for the LZMA2 encoder }
    function  PrepareForLzma2(Reader: TLzInputReader; KeepWindowSize: UInt32): SRes;
    function  MemPrepare(Src: PByte; SrcLen: SizeT; KeepWindowSize: UInt32): SRes;
    function  CodeOneMemBlock(ReInit: Boolean; Dest: PByte; var DestLen: SizeT;
                              DesiredPackSize: UInt32; var UnpackSize: UInt32): SRes;
    function  GetCurBuf: PByte;
    procedure SaveState;
    procedure RestoreState;

    property  OnProgress: TLzmaProgressEvent read FProgress write FProgress;
    property  NowPos64: UInt64 read FNowPos64;
  end;

{ One-call memory encoder (like LzmaEncode in the SDK) }
function LzmaEncode(Dest: PByte; var DestLen: SizeT; Src: PByte; SrcLen: SizeT;
  const Props: TLzmaEncProps; PropsEncoded: PByte; var PropsSize: SizeT;
  WriteEndMark: Boolean): SRes;

implementation

const
  kLzmaMaxHistorySize   = UInt32(15) shl 28;
  kTopValue             = UInt32(1) shl 24;
  kNumBitModelTotalBits = 11;
  kBitModelTotal        = 1 shl kNumBitModelTotalBits;
  kNumMoveBits          = 5;
  kProbInitValue        = kBitModelTotal shr 1;
  kNumMoveReducingBits  = 4;
  kNumBitPriceShiftBits = 4;
  REP_LEN_COUNT         = 64;

  kNumLogBits           = 14;
  kNumOpts              = 1 shl 11;
  kPackReserve          = kNumOpts * 8;
  kNumLenToPosStates    = 4;
  kNumPosSlotBits       = 6;
  kDicLogSizeMax        = 32;
  kNumAlignBits         = 4;
  kAlignTableSize       = 1 shl kNumAlignBits;
  kAlignMask            = kAlignTableSize - 1;
  kStartPosModelIndex   = 4;
  kEndPosModelIndex     = 14;
  kNumFullDistances     = 1 shl (kEndPosModelIndex shr 1);

  LZMA_PB_MAX = 4;
  LZMA_LC_MAX = 8;
  LZMA_LP_MAX = 4;

  kLenNumLowBits      = 3;
  kLenNumLowSymbols   = 1 shl kLenNumLowBits;
  kLenNumHighBits     = 8;
  kLenNumHighSymbols  = 1 shl kLenNumHighBits;
  kLenNumSymbolsTotal = kLenNumLowSymbols * 2 + kLenNumHighSymbols;

  kNumStates = 12;

  kState_Start         = 0;
  kState_LitAfterMatch = 4;
  kState_LitAfterRep   = 5;
  kState_MatchAfterLit = 7;
  kState_RepAfterLit   = 8;

  kLiteralNextStates : array[0..11] of Byte = (0, 0, 0, 0, 1, 2, 3, 4,  5,  6,  4,  5);
  kMatchNextStates   : array[0..11] of Byte = (7, 7, 7, 7, 7, 7, 7, 10, 10, 10, 10, 10);
  kRepNextStates     : array[0..11] of Byte = (8, 8, 8, 8, 8, 8, 8, 11, 11, 11, 11, 11);
  kShortRepNextStates: array[0..11] of Byte = (9, 9, 9, 9, 9, 9, 9, 11, 11, 11, 11, 11);

  kInfinityPrice = UInt32(1) shl 30;
  MARK_LIT       = UInt32($FFFFFFFF);

  RC_BUF_SIZE = 1 shl 16;
  kBigHashDicLimit = UInt32(1) shl 24;

function IsLitState(S: Cardinal): Boolean; inline;
begin
  Result := S < 7;
end;

function GetLenToPosState(Len: Cardinal): Cardinal; inline;
begin
  if Len < kNumLenToPosStates + 1 then Result := Len - 2 else Result := kNumLenToPosStates - 1;
end;

function GetLenToPosState2(Len: Cardinal): Cardinal; inline;
begin
  if Len < kNumLenToPosStates - 1 then Result := Len else Result := kNumLenToPosStates - 1;
end;

{ ---------------------------------------------------------------------------
  Props
  --------------------------------------------------------------------------- }

procedure TLzmaEncProps.Init;
begin
  Level := 5;
  DictSize := 0;
  Mc := 0;
  ReduceSize := UInt64($FFFFFFFFFFFFFFFF);
  Lc := -1; Lp := -1; Pb := -1; Algo := -1; Fb := -1; BtMode := -1;
  NumHashBytes := -1; NumThreads := -1;
  NumHashOutBits := 0;
  WriteEndMark := 0;
  AffinityGroup := -1;
  Affinity := 0;
  AffinityInGroup := 0;
end;

procedure TLzmaEncProps.Normalize;
var
  V: UInt32;
const
  kReduceMin = UInt32(1) shl 12;
  SizeTHalf = SizeOf(SizeT) div 2;
begin
  if Level < 0 then Level := 5;
  if DictSize = 0 then
  begin
    if Cardinal(Level) <= 4 then
      DictSize := UInt32(1) shl (Level * 2 + 16)
    else if Cardinal(Level) <= SizeTHalf + 4 then
      DictSize := UInt32(1) shl (Level + 20)
    else
      DictSize := UInt32(1) shl (SizeTHalf + 24);
  end;
  if DictSize > ReduceSize then
  begin
    V := UInt32(ReduceSize);
    if V < kReduceMin then V := kReduceMin;
    if DictSize > V then DictSize := V;
  end;
  if Lc < 0 then Lc := 3;
  if Lp < 0 then Lp := 0;
  if Pb < 0 then Pb := 2;
  if Algo < 0 then
    if Cardinal(Level) < 5 then Algo := 0 else Algo := 1;
  if Fb < 0 then
    if Cardinal(Level) < 7 then Fb := 32 else Fb := 64;
  if BtMode < 0 then
    if Algo = 0 then BtMode := 0 else BtMode := 1;
  if NumHashBytes < 0 then
    if BtMode <> 0 then NumHashBytes := 4 else NumHashBytes := 5;
  if Mc = 0 then
  begin
    if BtMode <> 0 then
      Mc := (16 + (Cardinal(Fb) shr 1))
    else
      Mc := (16 + (Cardinal(Fb) shr 1)) shr 1;
  end;
  if NumThreads < 0 then
    if (BtMode <> 0) and (Algo <> 0) then NumThreads := 2 else NumThreads := 1;
end;

function TLzmaEncProps.GetDictSize: UInt32;
var
  P: TLzmaEncProps;
begin
  P := Self;
  P.Normalize;
  Result := P.DictSize;
end;

{ ---------------------------------------------------------------------------
  Output streams
  --------------------------------------------------------------------------- }

constructor TLzStreamOut.Create(AStream: TStream);
begin
  inherited Create;
  FStream := AStream;
end;

function TLzStreamOut.Write(Data: PByte; Size: SizeT): SizeT;
begin
  if Size > 0 then
    FStream.WriteBuffer(Data^, Size);
  Result := Size;
end;

function TLzMemOut.Write(AData: PByte; Size: SizeT): SizeT;
begin
  if Rem < Size then
  begin
    Size := Rem;
    Overflow := True;
  end;
  if Size <> 0 then
  begin
    Move(AData^, Data^, Size);
    Dec(Rem, Size);
    Inc(Data, Size);
  end;
  Result := Size;
end;

{ ---------------------------------------------------------------------------
  Construction
  --------------------------------------------------------------------------- }

constructor TLzmaEncoder.Create;
var
  Props: TLzmaEncProps;
  Slot: Cardinal;
  K, J: SizeT;
  P: PByte;
begin
  inherited Create;
  FMf := TLzMatchFinder.Create;
  Props.Init;
  SetProps(Props);
  { fast position table }
  FFastPos[0] := 0;
  FFastPos[1] := 1;
  P := @FFastPos[2];
  for Slot := 2 to kNumLogBits * 2 - 1 do
  begin
    K := SizeT(1) shl ((Slot shr 1) - 1);
    for J := 0 to K - 1 do
      P[J] := Byte(Slot);
    Inc(P, K);
  end;
  InitPriceTables;
end;

destructor TLzmaEncoder.Destroy;
begin
  FMf.Free;
  FreeLits;
  if FRcBufBase <> nil then
    FreeMem(FRcBufBase);
  FOwnedOut.Free;
  inherited;
end;

procedure TLzmaEncoder.FreeLits;
begin
  if FLitProbs <> nil then FreeMem(FLitProbs);
  if FSaveState.LitProbs <> nil then FreeMem(FSaveState.LitProbs);
  FLitProbs := nil;
  FSaveState.LitProbs := nil;
end;

function TLzmaEncoder.SetProps(const Props: TLzmaEncProps): SRes;
var
  P: TLzmaEncProps;
  Fb, NumHashBytes: Cardinal;
begin
  P := Props;
  P.Normalize;
  if (P.Lc > LZMA_LC_MAX) or (P.Lp > LZMA_LP_MAX) or (P.Pb > LZMA_PB_MAX) then
    Exit(SZ_ERROR_PARAM);
  if P.DictSize > kLzmaMaxHistorySize then
    P.DictSize := kLzmaMaxHistorySize;
  FDictSize := P.DictSize;
  Fb := Cardinal(P.Fb);
  if Fb < 5 then Fb := 5;
  if Fb > LZMA_MATCH_LEN_MAX then Fb := LZMA_MATCH_LEN_MAX;
  FNumFastBytes := Fb;
  FLc := Cardinal(P.Lc);
  FLp := Cardinal(P.Lp);
  FPb := Cardinal(P.Pb);
  FFastMode := P.Algo = 0;
  FMf.BtMode := P.BtMode <> 0;
  NumHashBytes := 4;
  if P.BtMode <> 0 then
  begin
    if P.NumHashBytes < 2 then NumHashBytes := 2
    else if P.NumHashBytes < 4 then NumHashBytes := Cardinal(P.NumHashBytes);
  end;
  if P.NumHashBytes >= 5 then NumHashBytes := 5;
  FMf.NumHashBytes := NumHashBytes;
  FMf.NumHashOutBits := Byte(P.NumHashOutBits);
  FMf.CutValue := P.Mc;
  FWriteEndMark := P.WriteEndMark <> 0;
  Result := SZ_OK;
end;

procedure TLzmaEncoder.SetDataSize(ExpectedDataSize: UInt64);
begin
  FMf.ExpectedDataSize := ExpectedDataSize;
end;

function TLzmaEncoder.IsWriteEndMark: Boolean;
begin
  Result := FWriteEndMark;
end;

function TLzmaEncoder.WriteProperties(Props: PByte; var Size: SizeT): SRes;
var
  V: UInt32;
  I: Cardinal;
const
  kDictMask = (UInt32(1) shl 20) - 1;
begin
  if Size < LZMA_PROPS_SIZE then
    Exit(SZ_ERROR_PARAM);
  Size := LZMA_PROPS_SIZE;
  Props[0] := Byte((FPb * 5 + FLp) * 9 + FLc);
  if FDictSize >= (UInt32(1) shl 21) then
  begin
    V := (FDictSize + kDictMask) and not kDictMask;
    if V < FDictSize then V := FDictSize;
  end
  else
  begin
    I := 11 * 2;
    repeat
      V := UInt32(2 + (I and 1)) shl (I shr 1);
      Inc(I);
    until V >= FDictSize;
  end;
  SetUi32(Props + 1, V);
  Result := SZ_OK;
end;

{ ---------------------------------------------------------------------------
  Range coder
  --------------------------------------------------------------------------- }

procedure TLzmaEncoder.RcInit;
begin
  FRcRange := $FFFFFFFF;
  FRcCache := 0;
  FRcLow := 0;
  FRcCacheSize := 0;
  FRcBuf := FRcBufBase;
  FRcProcessed := 0;
  FRcRes := SZ_OK;
end;

procedure TLzmaEncoder.RcFlushStream;
var
  Num: SizeT;
begin
  Num := SizeT(NativeUInt(FRcBuf) - NativeUInt(FRcBufBase));
  if FRcRes = SZ_OK then
    if FRcOut.Write(FRcBufBase, Num) <> Num then
      FRcRes := SZ_ERROR_WRITE;
  Inc(FRcProcessed, Num);
  FRcBuf := FRcBufBase;
end;

procedure TLzmaEncoder.RcShiftLow;
var
  Low: UInt32;
  High: Cardinal;
  Buf: PByte;
begin
  Low := UInt32(FRcLow);
  High := Cardinal(FRcLow shr 32);
  FRcLow := UInt32(Low shl 8);
  if (Low < UInt32($FF000000)) or (High <> 0) then
  begin
    Buf := FRcBuf;
    Buf^ := Byte(FRcCache + High);
    Inc(Buf);
    FRcCache := Low shr 24;
    FRcBuf := Buf;
    if Buf = FRcBufLim then
      RcFlushStream;
    if FRcCacheSize = 0 then
      Exit;
    High := High + $FF;
    repeat
      Buf := FRcBuf;
      Buf^ := Byte(High);
      Inc(Buf);
      FRcBuf := Buf;
      if Buf = FRcBufLim then
        RcFlushStream;
      Dec(FRcCacheSize);
    until FRcCacheSize = 0;
    Exit;
  end;
  Inc(FRcCacheSize);
end;

procedure TLzmaEncoder.RcBit(Prob: PWord; Bit: Cardinal);
var
  Ttt, NewBound: UInt32;
begin
  Ttt := Prob^;
  NewBound := (FRcRange shr kNumBitModelTotalBits) * Ttt;
  if Bit = 0 then
  begin
    FRcRange := NewBound;
    Ttt := Ttt + ((kBitModelTotal - Ttt) shr kNumMoveBits);
  end
  else
  begin
    Inc(FRcLow, NewBound);
    FRcRange := FRcRange - NewBound;
    Ttt := Ttt - (Ttt shr kNumMoveBits);
  end;
  Prob^ := Word(Ttt);
  if FRcRange < kTopValue then
  begin
    FRcRange := UInt32(FRcRange shl 8);
    RcShiftLow;
  end;
end;

procedure TLzmaEncoder.RcFlushData;
var
  I: Integer;
begin
  for I := 0 to 4 do
    RcShiftLow;
end;

function TLzmaEncoder.RcGetProcessed: UInt64;
begin
  Result := FRcProcessed + (NativeUInt(FRcBuf) - NativeUInt(FRcBufBase)) + FRcCacheSize;
end;

procedure TLzmaEncoder.LitEncode(Probs: PWord; Sym: UInt32);
var
  Bit: UInt32;
  Prob: PWord;
begin
  Sym := Sym or $100;
  repeat
    Prob := Probs + (Sym shr 8);
    Bit := (Sym shr 7) and 1;
    Sym := Sym shl 1;
    RcBit(Prob, Bit);
  until Sym >= $10000;
end;

procedure TLzmaEncoder.LitEncodeMatched(Probs: PWord; Sym, MatchByte: UInt32);
var
  Offs, Bit: UInt32;
  Prob: PWord;
begin
  Offs := $100;
  Sym := Sym or $100;
  repeat
    MatchByte := MatchByte shl 1;
    Prob := Probs + (Offs + (MatchByte and Offs) + (Sym shr 8));
    Bit := (Sym shr 7) and 1;
    Sym := Sym shl 1;
    Offs := Offs and not (MatchByte xor Sym);
    RcBit(Prob, Bit);
  until Sym >= $10000;
end;

procedure TLzmaEncoder.RcTreeReverseEncode(Probs: PWord; NumBits, Sym: Cardinal);
var
  M, Bit: Cardinal;
begin
  M := 1;
  repeat
    Bit := Sym and 1;
    Sym := Sym shr 1;
    RcBit(Probs + M, Bit);
    M := (M shl 1) or Bit;
    Dec(NumBits);
  until NumBits = 0;
end;

procedure TLzmaEncoder.LenEncode(var P: TLenEnc; Sym, PosState: Cardinal);
var
  Probs: PWord;
  M, Bit: Cardinal;
begin
  Probs := @P.Low[0];
  if Sym >= kLenNumLowSymbols then
  begin
    RcBit(Probs, 1);
    Inc(Probs, kLenNumLowSymbols);
    if Sym >= kLenNumLowSymbols * 2 then
    begin
      RcBit(Probs, 1);
      LitEncode(@P.High[0], Sym - kLenNumLowSymbols * 2);
      Exit;
    end;
    Dec(Sym, kLenNumLowSymbols);
  end;
  RcBit(Probs, 0);
  Inc(Probs, PosState shl (1 + kLenNumLowBits));
  Bit := Sym shr 2;
  RcBit(Probs + 1, Bit);
  M := 2 + Bit;
  Bit := (Sym shr 1) and 1;
  RcBit(Probs + M, Bit);
  M := (M shl 1) + Bit;
  Bit := Sym and 1;
  RcBit(Probs + M, Bit);
end;

{ ---------------------------------------------------------------------------
  Prices
  --------------------------------------------------------------------------- }

procedure TLzmaEncoder.InitPriceTables;
var
  I, J: Cardinal;
  W, BitCount: UInt32;
begin
  for I := 0 to (kBitModelTotal shr kNumMoveReducingBits) - 1 do
  begin
    W := (I shl kNumMoveReducingBits) + (1 shl (kNumMoveReducingBits - 1));
    BitCount := 0;
    for J := 0 to kNumBitPriceShiftBits - 1 do
    begin
      W := W * W;
      BitCount := BitCount shl 1;
      while W >= (UInt32(1) shl 16) do
      begin
        W := W shr 1;
        Inc(BitCount);
      end;
    end;
    FProbPrices[I] := (UInt32(kNumBitModelTotalBits) shl kNumBitPriceShiftBits) - 15 - BitCount;
  end;
end;

{ price helpers (macros in the C code) }
{$DEFINE GPRICE}

function TLzmaEncoder.LitGetPrice(Probs: PWord; Sym: UInt32): UInt32;
var
  Bit: Cardinal;
begin
  Result := 0;
  Sym := Sym or $100;
  repeat
    Bit := Sym and 1;
    Sym := Sym shr 1;
    if Bit = 0 then
      Inc(Result, FProbPrices[Probs[Sym] shr kNumMoveReducingBits])
    else
      Inc(Result, FProbPrices[(Probs[Sym] xor (kBitModelTotal - 1)) shr kNumMoveReducingBits]);
  until Sym < 2;
end;

function TLzmaEncoder.LitMatchedGetPrice(Probs: PWord; Sym, MatchByte: UInt32): UInt32;
var
  Offs: UInt32;
  P: Cardinal;
begin
  Result := 0;
  Offs := $100;
  Sym := Sym or $100;
  repeat
    MatchByte := MatchByte shl 1;
    P := Probs[Offs + (MatchByte and Offs) + (Sym shr 8)];
    if ((Sym shr 7) and 1) = 0 then
      Inc(Result, FProbPrices[P shr kNumMoveReducingBits])
    else
      Inc(Result, FProbPrices[(P xor (kBitModelTotal - 1)) shr kNumMoveReducingBits]);
    Sym := Sym shl 1;
    Offs := Offs and not (MatchByte xor Sym);
  until Sym >= $10000;
end;

function PriceBit(const Prices: array of UInt32; Prob, Bit: Cardinal): UInt32;
begin
  if Bit = 0 then
    Result := Prices[Prob shr kNumMoveReducingBits]
  else
    Result := Prices[(Prob xor (kBitModelTotal - 1)) shr kNumMoveReducingBits];
end;

procedure TLzmaEncoder.SetPrices3(Probs: PWord; StartPrice: UInt32; Prices: PUInt32);
var
  I: Cardinal;
  Price, Prob: UInt32;
begin
  I := 0;
  while I < 8 do
  begin
    Price := StartPrice;
    Inc(Price, PriceBit(FProbPrices, Probs[1], I shr 2));
    Inc(Price, PriceBit(FProbPrices, Probs[2 + (I shr 2)], (I shr 1) and 1));
    Prob := Probs[4 + (I shr 1)];
    Prices[I] := Price + FProbPrices[Prob shr kNumMoveReducingBits];
    Prices[I + 1] := Price + FProbPrices[(Prob xor (kBitModelTotal - 1)) shr kNumMoveReducingBits];
    Inc(I, 2);
  end;
end;

procedure TLzmaEncoder.LenPriceUpdateTables(var P: TLenPriceEnc; NumPosStates: Cardinal;
  const Enc: TLenEnc);
var
  B, A, C, Price, Prob: UInt32;
  PosState, I, Sym, Bit: Cardinal;
  Probs: PWord;
  Prices: PUInt32;
  Num: SizeT;
begin
  Prob := Enc.Low[0];
  B := FProbPrices[(Prob xor (kBitModelTotal - 1)) shr kNumMoveReducingBits];
  A := FProbPrices[Prob shr kNumMoveReducingBits];
  C := B + FProbPrices[Enc.Low[kLenNumLowSymbols] shr kNumMoveReducingBits];
  for PosState := 0 to NumPosStates - 1 do
  begin
    Prices := @P.Prices[PosState][0];
    Probs := @Enc.Low[PosState shl (1 + kLenNumLowBits)];
    SetPrices3(Probs, A, Prices);
    SetPrices3(Probs + kLenNumLowSymbols, C, Prices + kLenNumLowSymbols);
  end;

  I := P.TableSize;
  if I > kLenNumLowSymbols * 2 then
  begin
    Probs := @Enc.High[0];
    Prices := @P.Prices[0][kLenNumLowSymbols * 2];
    I := (I - (kLenNumLowSymbols * 2 - 1)) shr 1;
    Inc(B, FProbPrices[(Enc.Low[kLenNumLowSymbols] xor (kBitModelTotal - 1)) shr kNumMoveReducingBits]);
    repeat
      Dec(I);
      Sym := I + (1 shl (kLenNumHighBits - 1));
      Price := B;
      repeat
        Bit := Sym and 1;
        Sym := Sym shr 1;
        Inc(Price, PriceBit(FProbPrices, Probs[Sym], Bit));
      until Sym < 2;
      Prob := Probs[I + (1 shl (kLenNumHighBits - 1))];
      Prices[I * 2] := Price + FProbPrices[Prob shr kNumMoveReducingBits];
      Prices[I * 2 + 1] := Price + FProbPrices[(Prob xor (kBitModelTotal - 1)) shr kNumMoveReducingBits];
    until I = 0;

    Num := (P.TableSize - kLenNumLowSymbols * 2) * SizeOf(UInt32);
    for PosState := 1 to NumPosStates - 1 do
      Move(P.Prices[0][kLenNumLowSymbols * 2], P.Prices[PosState][kLenNumLowSymbols * 2], Num);
  end;
end;

procedure TLzmaEncoder.FillAlignPrices;
var
  I, Sym, M, Bit: Cardinal;
  Price, Prob: UInt32;
  Probs: PWord;
begin
  Probs := @FPosAlignEncoder[0];
  for I := 0 to kAlignTableSize div 2 - 1 do
  begin
    Price := 0;
    Sym := I;
    M := 1;
    Bit := Sym and 1; Sym := Sym shr 1; Inc(Price, PriceBit(FProbPrices, Probs[M], Bit)); M := (M shl 1) + Bit;
    Bit := Sym and 1; Sym := Sym shr 1; Inc(Price, PriceBit(FProbPrices, Probs[M], Bit)); M := (M shl 1) + Bit;
    Bit := Sym and 1;                   Inc(Price, PriceBit(FProbPrices, Probs[M], Bit)); M := (M shl 1) + Bit;
    Prob := Probs[M];
    FAlignPrices[I] := Price + FProbPrices[Prob shr kNumMoveReducingBits];
    FAlignPrices[I + 8] := Price + FProbPrices[(Prob xor (kBitModelTotal - 1)) shr kNumMoveReducingBits];
  end;
end;

procedure TLzmaEncoder.FillDistancesPrices;
var
  TempPrices: array[0..kNumFullDistances - 1] of UInt32;
  I, Lps, PosSlot, FooterBits, Base, M, Sym, Offset, Slot, DistTableSize2, Bit: Cardinal;
  Price, Prob, Delta, SlotPrice: UInt32;
  Probs: PWord;
  PosSlotPrices, Dp: PUInt32;
begin
  FMatchPriceCount := 0;
  for I := kStartPosModelIndex div 2 to kNumFullDistances div 2 - 1 do
  begin
    PosSlot := FFastPos[I];
    FooterBits := (PosSlot shr 1) - 1;
    Base := (2 or (PosSlot and 1)) shl FooterBits;
    Probs := @FPosEncoders[Base * 2];
    Price := 0;
    M := 1;
    Sym := I;
    Offset := Cardinal(1) shl FooterBits;
    Inc(Base, I);
    if FooterBits <> 0 then
      repeat
        Bit := Sym and 1;
        Sym := Sym shr 1;
        Inc(Price, PriceBit(FProbPrices, Probs[M], Bit));
        M := (M shl 1) + Bit;
        Dec(FooterBits);
      until FooterBits = 0;
    Prob := Probs[M];
    TempPrices[Base] := Price + FProbPrices[Prob shr kNumMoveReducingBits];
    TempPrices[Base + Offset] := Price + FProbPrices[(Prob xor (kBitModelTotal - 1)) shr kNumMoveReducingBits];
  end;

  for Lps := 0 to kNumLenToPosStates - 1 do
  begin
    DistTableSize2 := (FDistTableSize + 1) shr 1;
    PosSlotPrices := @FPosSlotPrices[Lps][0];
    Probs := @FPosSlotEncoder[Lps][0];
    for Slot := 0 to DistTableSize2 - 1 do
    begin
      Sym := Slot + (1 shl (kNumPosSlotBits - 1));
      Bit := Sym and 1; Sym := Sym shr 1; Price := PriceBit(FProbPrices, Probs[Sym], Bit);
      Bit := Sym and 1; Sym := Sym shr 1; Inc(Price, PriceBit(FProbPrices, Probs[Sym], Bit));
      Bit := Sym and 1; Sym := Sym shr 1; Inc(Price, PriceBit(FProbPrices, Probs[Sym], Bit));
      Bit := Sym and 1; Sym := Sym shr 1; Inc(Price, PriceBit(FProbPrices, Probs[Sym], Bit));
      Bit := Sym and 1; Sym := Sym shr 1; Inc(Price, PriceBit(FProbPrices, Probs[Sym], Bit));
      Prob := Probs[Slot + (1 shl (kNumPosSlotBits - 1))];
      PosSlotPrices[Slot * 2] := Price + FProbPrices[Prob shr kNumMoveReducingBits];
      PosSlotPrices[Slot * 2 + 1] := Price + FProbPrices[(Prob xor (kBitModelTotal - 1)) shr kNumMoveReducingBits];
    end;

    Delta := UInt32((kEndPosModelIndex div 2 - 1) - kNumAlignBits) shl kNumBitPriceShiftBits;
    for Slot := kEndPosModelIndex div 2 to DistTableSize2 - 1 do
    begin
      Inc(PosSlotPrices[Slot * 2], Delta);
      Inc(PosSlotPrices[Slot * 2 + 1], Delta);
      Inc(Delta, UInt32(1) shl kNumBitPriceShiftBits);
    end;

    Dp := @FDistancesPrices[Lps][0];
    Dp[0] := PosSlotPrices[0];
    Dp[1] := PosSlotPrices[1];
    Dp[2] := PosSlotPrices[2];
    Dp[3] := PosSlotPrices[3];
    I := 4;
    while I < kNumFullDistances do
    begin
      SlotPrice := PosSlotPrices[FFastPos[I]];
      Dp[I] := SlotPrice + TempPrices[I];
      Dp[I + 1] := SlotPrice + TempPrices[I + 1];
      Inc(I, 2);
    end;
  end;
end;

function TLzmaEncoder.GetPriceShortRep(State, PosState: Cardinal): UInt32;
begin
  Result := FProbPrices[FIsRepG0[State] shr kNumMoveReducingBits] +
            FProbPrices[FIsRep0Long[State][PosState] shr kNumMoveReducingBits];
end;

function TLzmaEncoder.GetPriceRep0(State, PosState: Cardinal): UInt32;
begin
  Result := FProbPrices[(FIsMatch[State][PosState] xor (kBitModelTotal - 1)) shr kNumMoveReducingBits] +
            FProbPrices[(FIsRep0Long[State][PosState] xor (kBitModelTotal - 1)) shr kNumMoveReducingBits] +
            FProbPrices[(FIsRep[State] xor (kBitModelTotal - 1)) shr kNumMoveReducingBits] +
            FProbPrices[FIsRepG0[State] shr kNumMoveReducingBits];
end;

function TLzmaEncoder.GetPricePureRep(RepIndex, State, PosState: Cardinal): UInt32;
var
  Prob: UInt32;
begin
  Prob := FIsRepG0[State];
  if RepIndex = 0 then
  begin
    Result := FProbPrices[Prob shr kNumMoveReducingBits];
    Inc(Result, FProbPrices[(FIsRep0Long[State][PosState] xor (kBitModelTotal - 1)) shr kNumMoveReducingBits]);
  end
  else
  begin
    Result := FProbPrices[(Prob xor (kBitModelTotal - 1)) shr kNumMoveReducingBits];
    Prob := FIsRepG1[State];
    if RepIndex = 1 then
      Inc(Result, FProbPrices[Prob shr kNumMoveReducingBits])
    else
    begin
      Inc(Result, FProbPrices[(Prob xor (kBitModelTotal - 1)) shr kNumMoveReducingBits]);
      Inc(Result, PriceBit(FProbPrices, FIsRepG2[State], RepIndex - 2));
    end;
  end;
end;

function TLzmaEncoder.GetPosSlot2(Pos: UInt32): Cardinal;
var
  Zz: Cardinal;
begin
  if Pos < (UInt32(1) shl (kNumLogBits + 6)) then
    Zz := 6
  else
    Zz := 6 + kNumLogBits - 1;
  Result := FFastPos[Pos shr Zz] + Zz * 2;
end;

function TLzmaEncoder.GetPosSlot(Pos: UInt32): Cardinal;
begin
  if Pos < kNumFullDistances then
    Result := FFastPos[Pos and (kNumFullDistances - 1)]
  else
    Result := GetPosSlot2(Pos);
end;

function TLzmaEncoder.LitProbsAt(Pos: UInt32; PrevByte: Cardinal): PWord;
begin
  Result := FLitProbs + UInt32(3) * ((((Pos shl 8) + PrevByte) and FLpMask) shl FLc);
end;

{ ---------------------------------------------------------------------------
  Parsing
  --------------------------------------------------------------------------- }

procedure TLzmaEncoder.MovePos(Num: Cardinal);
begin
  Inc(FAdditionalOffset, Num);
  FMf.Skip(Num);
end;

function TLzmaEncoder.ReadMatchDistances(out NumPairsRes: Cardinal): Cardinal;
var
  NumPairs, Len: Cardinal;
  D: PUInt32;
  NumAvail: UInt32;
  P1, P2, Lim: PByte;
  Dif: NativeInt;
begin
  Inc(FAdditionalOffset);
  FNumAvail := FMf.GetNumAvailableBytes;
  D := FMf.GetMatches(@FMatches[0]);
  NumPairs := Cardinal((NativeUInt(D) - NativeUInt(@FMatches[0])) div SizeOf(UInt32));
  NumPairsRes := NumPairs;
  if NumPairs = 0 then
    Exit(0);
  Len := FMatches[NumPairs - 2];
  if Len <> FNumFastBytes then
    Exit(Len);
  NumAvail := FNumAvail;
  if NumAvail > LZMA_MATCH_LEN_MAX then
    NumAvail := LZMA_MATCH_LEN_MAX;
  P1 := FMf.GetPointerToCurrentPos - 1;
  P2 := P1 + Len;
  Dif := -1 - NativeInt(FMatches[NumPairs - 1]);
  Lim := P1 + NumAvail;
  while (P2 <> Lim) and (P2^ = (P2 + Dif)^) do
    Inc(P2);
  Result := Cardinal(NativeUInt(P2) - NativeUInt(P1));
end;

function TLzmaEncoder.Backward(Cur: Cardinal): Cardinal;
var
  Wr, Len, Extra: Cardinal;
  Dist: UInt32;
begin
  Wr := Cur + 1;
  FOptEnd := Wr;
  while True do
  begin
    Dist := FOpt[Cur].Dist;
    Len := FOpt[Cur].Len;
    Extra := FOpt[Cur].Extra;
    Dec(Cur, Len);
    if Extra <> 0 then
    begin
      Dec(Wr);
      FOpt[Wr].Len := Len;
      Dec(Cur, Extra);
      Len := Extra;
      if Extra = 1 then
      begin
        FOpt[Wr].Dist := Dist;
        Dist := MARK_LIT;
      end
      else
      begin
        FOpt[Wr].Dist := 0;
        Dec(Len);
        Dec(Wr);
        FOpt[Wr].Dist := MARK_LIT;
        FOpt[Wr].Len := 1;
      end;
    end;
    if Cur = 0 then
    begin
      FBackRes := Dist;
      FOptCur := Wr;
      Exit(Len);
    end;
    Dec(Wr);
    FOpt[Wr].Dist := Dist;
    FOpt[Wr].Len := Len;
  end;
end;

function TLzmaEncoder.GetOptimum(Position: UInt32): Cardinal;
var
  Last, Cur: Cardinal;
  Reps: array[0..3] of UInt32;
  RepLens: array[0..3] of Cardinal;
  Matches: PUInt32;
  NumAvail: UInt32;
  NumPairs, MainLen, RepMaxIndex, I, PosState, Len, RepLen, Offs: Cardinal;
  MatchPrice, RepMatchPrice, Price, Price2, ShortRepPrice, NormalMatchPrice, LitPrice: UInt32;
  Data, Data2: PByte;
  CurByte, MatchByte: Byte;
  Dist: UInt32;
  LenToPosState, Slot: Cardinal;
  Opt, CurOpt, NextOpt, PrevOpt: POptimal;
  Probs: PWord;
  NumAvailFull: UInt32;
  NewLen, Prev, State, StartLen, Temp, Limit, State2, PosState2, Offset, Len2,
  RepIndex, PosSlot, LenNorm, J, Best, Delta: Cardinal;
  NextIsLit: Boolean;
  B0, CurPrice, Prob: UInt32;
begin
  FOptCur := 0;
  FOptEnd := 0;

  if FAdditionalOffset = 0 then
    MainLen := ReadMatchDistances(NumPairs)
  else
  begin
    MainLen := FLongestMatchLen;
    NumPairs := FNumPairs;
  end;

  NumAvail := FNumAvail;
  if NumAvail < 2 then
  begin
    FBackRes := MARK_LIT;
    Exit(1);
  end;
  if NumAvail > LZMA_MATCH_LEN_MAX then
    NumAvail := LZMA_MATCH_LEN_MAX;

  Data := FMf.GetPointerToCurrentPos - 1;
  RepMaxIndex := 0;
  RepLens[0] := 0; RepLens[1] := 0; RepLens[2] := 0; RepLens[3] := 0;

  for I := 0 to LZMA_NUM_REPS - 1 do
  begin
    Reps[I] := FReps[I];
    Data2 := Data - Reps[I];
    if (Data[0] <> Data2[0]) or (Data[1] <> Data2[1]) then
    begin
      RepLens[I] := 0;
      Continue;
    end;
    Len := 2;
    while (Len < NumAvail) and (Data[Len] = Data2[Len]) do
      Inc(Len);
    RepLens[I] := Len;
    if Len > RepLens[RepMaxIndex] then
      RepMaxIndex := I;
    if Len = LZMA_MATCH_LEN_MAX then
      Break;
  end;

  if RepLens[RepMaxIndex] >= FNumFastBytes then
  begin
    FBackRes := RepMaxIndex;
    Len := RepLens[RepMaxIndex];
    MovePos(Len - 1);
    Exit(Len);
  end;

  Matches := @FMatches[0];

  if MainLen >= FNumFastBytes then
  begin
    FBackRes := Matches[NumPairs - 1] + LZMA_NUM_REPS;
    MovePos(MainLen - 1);
    Exit(MainLen);
  end;

  CurByte := Data^;
  MatchByte := (Data - Reps[0])^;

  Last := RepLens[RepMaxIndex];
  if Last <= MainLen then
    Last := MainLen;

  if (Last < 2) and (CurByte <> MatchByte) then
  begin
    FBackRes := MARK_LIT;
    Exit(1);
  end;

  FOpt[0].State := Word(FState);
  PosState := Position and FPbMask;

  Probs := LitProbsAt(Position, (Data - 1)^);
  if not IsLitState(FState) then
    FOpt[1].Price := FProbPrices[FIsMatch[FState][PosState] shr kNumMoveReducingBits] +
      LitMatchedGetPrice(Probs, CurByte, MatchByte)
  else
    FOpt[1].Price := FProbPrices[FIsMatch[FState][PosState] shr kNumMoveReducingBits] +
      LitGetPrice(Probs, CurByte);
  FOpt[1].Dist := MARK_LIT;
  FOpt[1].Extra := 0;

  MatchPrice := FProbPrices[(FIsMatch[FState][PosState] xor (kBitModelTotal - 1)) shr kNumMoveReducingBits];
  RepMatchPrice := MatchPrice + FProbPrices[(FIsRep[FState] xor (kBitModelTotal - 1)) shr kNumMoveReducingBits];

  if (MatchByte = CurByte) and (RepLens[0] = 0) then
  begin
    ShortRepPrice := RepMatchPrice + GetPriceShortRep(FState, PosState);
    if ShortRepPrice < FOpt[1].Price then
    begin
      FOpt[1].Price := ShortRepPrice;
      FOpt[1].Dist := 0;
      FOpt[1].Extra := 0;
    end;
    if Last < 2 then
    begin
      FBackRes := FOpt[1].Dist;
      Exit(1);
    end;
  end;

  FOpt[1].Len := 1;
  FOpt[0].Reps[0] := Reps[0];
  FOpt[0].Reps[1] := Reps[1];
  FOpt[0].Reps[2] := Reps[2];
  FOpt[0].Reps[3] := Reps[3];

  { ---- REP ---- }
  for I := 0 to LZMA_NUM_REPS - 1 do
  begin
    RepLen := RepLens[I];
    if RepLen < 2 then
      Continue;
    Price := RepMatchPrice + GetPricePureRep(I, FState, PosState);
    repeat
      Price2 := Price + FRepLenEnc.Prices[PosState][RepLen - LZMA_MATCH_LEN_MIN];
      Opt := @FOpt[RepLen];
      if Price2 < Opt.Price then
      begin
        Opt.Price := Price2;
        Opt.Len := RepLen;
        Opt.Dist := I;
        Opt.Extra := 0;
      end;
      Dec(RepLen);
    until RepLen < 2;
  end;

  { ---- MATCH ---- }
  Len := RepLens[0] + 1;
  if Len <= MainLen then
  begin
    Offs := 0;
    NormalMatchPrice := MatchPrice + FProbPrices[FIsRep[FState] shr kNumMoveReducingBits];
    if Len < 2 then
      Len := 2
    else
      while Len > Matches[Offs] do
        Inc(Offs, 2);
    while True do
    begin
      Dist := Matches[Offs + 1];
      Price := NormalMatchPrice + FLenEnc.Prices[PosState][Len - LZMA_MATCH_LEN_MIN];
      LenToPosState := GetLenToPosState(Len);
      if Dist < kNumFullDistances then
        Inc(Price, FDistancesPrices[LenToPosState][Dist and (kNumFullDistances - 1)])
      else
      begin
        Slot := GetPosSlot2(Dist);
        Inc(Price, FAlignPrices[Dist and kAlignMask]);
        Inc(Price, FPosSlotPrices[LenToPosState][Slot]);
      end;
      Opt := @FOpt[Len];
      if Price < Opt.Price then
      begin
        Opt.Price := Price;
        Opt.Len := Len;
        Opt.Dist := Dist + LZMA_NUM_REPS;
        Opt.Extra := 0;
      end;
      if Len = Matches[Offs] then
      begin
        Inc(Offs, 2);
        if Offs = NumPairs then
          Break;
      end;
      Inc(Len);
    end;
  end;

  Cur := 0;

  { ---------------- optimal parsing ---------------- }
  while True do
  begin
    Inc(Cur);
    if Cur = Last then
      Break;

    if Cur >= kNumOpts - 64 then
    begin
      Price := FOpt[Cur].Price;
      Best := Cur;
      for J := Cur + 1 to Last do
      begin
        Price2 := FOpt[J].Price;
        if Price >= Price2 then
        begin
          Price := Price2;
          Best := J;
        end;
      end;
      Delta := Best - Cur;
      if Delta <> 0 then
        MovePos(Delta);
      Cur := Best;
      Break;
    end;

    NewLen := ReadMatchDistances(NumPairs);

    if NewLen >= FNumFastBytes then
    begin
      FNumPairs := NumPairs;
      FLongestMatchLen := NewLen;
      Break;
    end;

    CurOpt := @FOpt[Cur];
    Inc(Position);

    Prev := Cur - CurOpt.Len;

    if CurOpt.Len = 1 then
    begin
      State := FOpt[Prev].State;
      if CurOpt.Dist = 0 then
        State := kShortRepNextStates[State]
      else
        State := kLiteralNextStates[State];
    end
    else
    begin
      Dist := CurOpt.Dist;
      if CurOpt.Extra <> 0 then
      begin
        Dec(Prev, CurOpt.Extra);
        State := kState_RepAfterLit;
        if CurOpt.Extra = 1 then
        begin
          if Dist < LZMA_NUM_REPS then
            State := kState_RepAfterLit
          else
            State := kState_MatchAfterLit;
        end;
      end
      else
      begin
        State := FOpt[Prev].State;
        if Dist < LZMA_NUM_REPS then
          State := kRepNextStates[State]
        else
          State := kMatchNextStates[State];
      end;

      PrevOpt := @FOpt[Prev];
      B0 := PrevOpt.Reps[0];

      if Dist < LZMA_NUM_REPS then
      begin
        if Dist = 0 then
        begin
          Reps[0] := B0;
          Reps[1] := PrevOpt.Reps[1];
          Reps[2] := PrevOpt.Reps[2];
          Reps[3] := PrevOpt.Reps[3];
        end
        else
        begin
          Reps[1] := B0;
          B0 := PrevOpt.Reps[1];
          if Dist = 1 then
          begin
            Reps[0] := B0;
            Reps[2] := PrevOpt.Reps[2];
            Reps[3] := PrevOpt.Reps[3];
          end
          else
          begin
            Reps[2] := B0;
            Reps[0] := PrevOpt.Reps[Dist];
            Reps[3] := PrevOpt.Reps[Dist xor 1];
          end;
        end;
      end
      else
      begin
        Reps[0] := Dist - LZMA_NUM_REPS + 1;
        Reps[1] := B0;
        Reps[2] := PrevOpt.Reps[1];
        Reps[3] := PrevOpt.Reps[2];
      end;
    end;

    CurOpt.State := Word(State);
    CurOpt.Reps[0] := Reps[0];
    CurOpt.Reps[1] := Reps[1];
    CurOpt.Reps[2] := Reps[2];
    CurOpt.Reps[3] := Reps[3];

    Data := FMf.GetPointerToCurrentPos - 1;
    CurByte := Data^;
    MatchByte := (Data - Reps[0])^;

    PosState := Position and FPbMask;

    CurPrice := CurOpt.Price;
    Prob := FIsMatch[State][PosState];
    MatchPrice := CurPrice + FProbPrices[(Prob xor (kBitModelTotal - 1)) shr kNumMoveReducingBits];
    LitPrice := CurPrice + FProbPrices[Prob shr kNumMoveReducingBits];

    NextOpt := @FOpt[Cur + 1];
    NextIsLit := False;

    if ((NextOpt.Price < kInfinityPrice) and (MatchByte = CurByte)) or
       (LitPrice > NextOpt.Price) then
      LitPrice := 0
    else
    begin
      Probs := LitProbsAt(Position, (Data - 1)^);
      if not IsLitState(State) then
        Inc(LitPrice, LitMatchedGetPrice(Probs, CurByte, MatchByte))
      else
        Inc(LitPrice, LitGetPrice(Probs, CurByte));
      if LitPrice < NextOpt.Price then
      begin
        NextOpt.Price := LitPrice;
        NextOpt.Len := 1;
        NextOpt.Dist := MARK_LIT;
        NextOpt.Extra := 0;
        NextIsLit := True;
      end;
    end;

    RepMatchPrice := MatchPrice + FProbPrices[(FIsRep[State] xor (kBitModelTotal - 1)) shr kNumMoveReducingBits];

    NumAvailFull := FNumAvail;
    Temp := kNumOpts - 1 - Cur;
    if NumAvailFull > Temp then
      NumAvailFull := Temp;

    { ---- SHORT_REP ---- }
    if IsLitState(State) and (MatchByte = CurByte) and (RepMatchPrice < NextOpt.Price) and
       ((NextOpt.Len < 2) or (NextOpt.Dist <> 0)) then
    begin
      ShortRepPrice := RepMatchPrice + GetPriceShortRep(State, PosState);
      if ShortRepPrice < NextOpt.Price then
      begin
        NextOpt.Price := ShortRepPrice;
        NextOpt.Len := 1;
        NextOpt.Dist := 0;
        NextOpt.Extra := 0;
        NextIsLit := False;
      end;
    end;

    if NumAvailFull < 2 then
      Continue;
    if NumAvailFull <= FNumFastBytes then
      NumAvail := NumAvailFull
    else
      NumAvail := FNumFastBytes;

    { ---- LIT : REP_0 ---- }
    if (not NextIsLit) and (LitPrice <> 0) and (MatchByte <> CurByte) and (NumAvailFull > 2) then
    begin
      Data2 := Data - Reps[0];
      if (Data[1] = Data2[1]) and (Data[2] = Data2[2]) then
      begin
        Limit := FNumFastBytes + 1;
        if Limit > NumAvailFull then
          Limit := NumAvailFull;
        Len := 3;
        while (Len < Limit) and (Data[Len] = Data2[Len]) do
          Inc(Len);
        State2 := kLiteralNextStates[State];
        PosState2 := (Position + 1) and FPbMask;
        Price := LitPrice + GetPriceRep0(State2, PosState2);
        Offset := Cur + Len;
        if Last < Offset then
          Last := Offset;
        Dec(Len);
        Price2 := Price + FRepLenEnc.Prices[PosState2][Len - LZMA_MATCH_LEN_MIN];
        Opt := @FOpt[Offset];
        if Price2 < Opt.Price then
        begin
          Opt.Price := Price2;
          Opt.Len := Len;
          Opt.Dist := 0;
          Opt.Extra := 1;
        end;
      end;
    end;

    StartLen := 2;

    { ---- REP ---- }
    for RepIndex := 0 to LZMA_NUM_REPS - 1 do
    begin
      Data2 := Data - Reps[RepIndex];
      if (Data[0] <> Data2[0]) or (Data[1] <> Data2[1]) then
        Continue;
      Len := 2;
      while (Len < NumAvail) and (Data[Len] = Data2[Len]) do
        Inc(Len);
      Offset := Cur + Len;
      if Last < Offset then
        Last := Offset;
      Len2 := Len;
      Price := RepMatchPrice + GetPricePureRep(RepIndex, State, PosState);
      repeat
        Price2 := Price + FRepLenEnc.Prices[PosState][Len2 - LZMA_MATCH_LEN_MIN];
        Opt := @FOpt[Cur + Len2];
        if Price2 < Opt.Price then
        begin
          Opt.Price := Price2;
          Opt.Len := Len2;
          Opt.Dist := RepIndex;
          Opt.Extra := 0;
        end;
        Dec(Len2);
      until Len2 < 2;

      if RepIndex = 0 then
        StartLen := Len + 1;

      { ---- REP : LIT : REP_0 ---- }
      Len2 := Len + 1;
      Limit := Len2 + FNumFastBytes;
      if Limit > NumAvailFull then
        Limit := NumAvailFull;
      Inc(Len2, 2);
      if (Len2 <= Limit) and (Data[Len2 - 2] = Data2[Len2 - 2]) and
         (Data[Len2 - 1] = Data2[Len2 - 1]) then
      begin
        State2 := kRepNextStates[State];
        PosState2 := (Position + Len) and FPbMask;
        Inc(Price, FRepLenEnc.Prices[PosState][Len - LZMA_MATCH_LEN_MIN] +
          FProbPrices[FIsMatch[State2][PosState2] shr kNumMoveReducingBits] +
          LitMatchedGetPrice(LitProbsAt(Position + Len, Data[Len - 1]), Data[Len], Data2[Len]));
        State2 := kState_LitAfterRep;
        PosState2 := (PosState2 + 1) and FPbMask;
        Inc(Price, GetPriceRep0(State2, PosState2));
        while (Len2 < Limit) and (Data[Len2] = Data2[Len2]) do
          Inc(Len2);
        Dec(Len2, Len);
        Offset := Cur + Len + Len2;
        if Last < Offset then
          Last := Offset;
        Dec(Len2);
        Price2 := Price + FRepLenEnc.Prices[PosState2][Len2 - LZMA_MATCH_LEN_MIN];
        Opt := @FOpt[Offset];
        if Price2 < Opt.Price then
        begin
          Opt.Price := Price2;
          Opt.Len := Len2;
          Opt.Extra := Word(Len + 1);
          Opt.Dist := RepIndex;
        end;
      end;
    end;

    { ---- MATCH ---- }
    if NewLen > NumAvail then
    begin
      NewLen := NumAvail;
      NumPairs := 0;
      while NewLen > FMatches[NumPairs] do
        Inc(NumPairs, 2);
      FMatches[NumPairs] := NewLen;
      Inc(NumPairs, 2);
    end;

    if NewLen >= StartLen then
    begin
      NormalMatchPrice := MatchPrice + FProbPrices[FIsRep[State] shr kNumMoveReducingBits];
      Offset := Cur + NewLen;
      if Last < Offset then
        Last := Offset;
      Offs := 0;
      while StartLen > Matches[Offs] do
        Inc(Offs, 2);
      Dist := Matches[Offs + 1];
      PosSlot := GetPosSlot2(Dist);
      Len := StartLen;
      while True do
      begin
        Price := NormalMatchPrice + FLenEnc.Prices[PosState][Len - LZMA_MATCH_LEN_MIN];
        LenNorm := GetLenToPosState2(Len - 2);
        if Dist < kNumFullDistances then
          Inc(Price, FDistancesPrices[LenNorm][Dist and (kNumFullDistances - 1)])
        else
          Inc(Price, FPosSlotPrices[LenNorm][PosSlot] + FAlignPrices[Dist and kAlignMask]);
        Opt := @FOpt[Cur + Len];
        if Price < Opt.Price then
        begin
          Opt.Price := Price;
          Opt.Len := Len;
          Opt.Dist := Dist + LZMA_NUM_REPS;
          Opt.Extra := 0;
        end;

        if Len = Matches[Offs] then
        begin
          { ---- MATCH : LIT : REP_0 ---- }
          Data2 := Data - Dist - 1;
          Len2 := Len + 1;
          Limit := Len2 + FNumFastBytes;
          if Limit > NumAvailFull then
            Limit := NumAvailFull;
          Inc(Len2, 2);
          if (Len2 <= Limit) and (Data[Len2 - 2] = Data2[Len2 - 2]) and
             (Data[Len2 - 1] = Data2[Len2 - 1]) then
          begin
            while (Len2 < Limit) and (Data[Len2] = Data2[Len2]) do
              Inc(Len2);
            Dec(Len2, Len);
            State2 := kMatchNextStates[State];
            PosState2 := (Position + Len) and FPbMask;
            Inc(Price, FProbPrices[FIsMatch[State2][PosState2] shr kNumMoveReducingBits]);
            Inc(Price, LitMatchedGetPrice(LitProbsAt(Position + Len, Data[Len - 1]),
              Data[Len], Data2[Len]));
            State2 := kState_LitAfterMatch;
            PosState2 := (PosState2 + 1) and FPbMask;
            Inc(Price, GetPriceRep0(State2, PosState2));
            Offset := Cur + Len + Len2;
            if Last < Offset then
              Last := Offset;
            Dec(Len2);
            Price2 := Price + FRepLenEnc.Prices[PosState2][Len2 - LZMA_MATCH_LEN_MIN];
            Opt := @FOpt[Offset];
            if Price2 < Opt.Price then
            begin
              Opt.Price := Price2;
              Opt.Len := Len2;
              Opt.Extra := Word(Len + 1);
              Opt.Dist := Dist + LZMA_NUM_REPS;
            end;
          end;

          Inc(Offs, 2);
          if Offs = NumPairs then
            Break;
          Dist := Matches[Offs + 1];
          PosSlot := GetPosSlot2(Dist);
        end;
        Inc(Len);
      end;
    end;
  end;

  repeat
    FOpt[Last].Price := kInfinityPrice;
    Dec(Last);
  until Last = 0;

  Result := Backward(Cur);
end;

function ChangePair(SmallDist, BigDist: UInt32): Boolean; inline;
begin
  Result := (BigDist shr 7) > SmallDist;
end;

function TLzmaEncoder.GetOptimumFast: Cardinal;
var
  NumAvail, MainDist, Dist2, NewDist: UInt32;
  MainLen, NumPairs, RepIndex, RepLen, I, Len, Len1, Limit: Cardinal;
  Data, Data2: PByte;
begin
  if FAdditionalOffset = 0 then
    MainLen := ReadMatchDistances(NumPairs)
  else
  begin
    MainLen := FLongestMatchLen;
    NumPairs := FNumPairs;
  end;

  NumAvail := FNumAvail;
  FBackRes := MARK_LIT;
  if NumAvail < 2 then
    Exit(1);
  if NumAvail > LZMA_MATCH_LEN_MAX then
    NumAvail := LZMA_MATCH_LEN_MAX;
  Data := FMf.GetPointerToCurrentPos - 1;
  RepLen := 0;
  RepIndex := 0;

  for I := 0 to LZMA_NUM_REPS - 1 do
  begin
    Data2 := Data - FReps[I];
    if (Data[0] <> Data2[0]) or (Data[1] <> Data2[1]) then
      Continue;
    Len := 2;
    while (Len < NumAvail) and (Data[Len] = Data2[Len]) do
      Inc(Len);
    if Len >= FNumFastBytes then
    begin
      FBackRes := I;
      MovePos(Len - 1);
      Exit(Len);
    end;
    if Len > RepLen then
    begin
      RepIndex := I;
      RepLen := Len;
    end;
  end;

  if MainLen >= FNumFastBytes then
  begin
    FBackRes := FMatches[NumPairs - 1] + LZMA_NUM_REPS;
    MovePos(MainLen - 1);
    Exit(MainLen);
  end;

  MainDist := 0;
  if MainLen >= 2 then
  begin
    MainDist := FMatches[NumPairs - 1];
    while NumPairs > 2 do
    begin
      if MainLen <> FMatches[NumPairs - 4] + 1 then
        Break;
      Dist2 := FMatches[NumPairs - 3];
      if not ChangePair(Dist2, MainDist) then
        Break;
      Dec(NumPairs, 2);
      Dec(MainLen);
      MainDist := Dist2;
    end;
    if (MainLen = 2) and (MainDist >= $80) then
      MainLen := 1;
  end;

  if RepLen >= 2 then
    if (RepLen + 1 >= MainLen) or
       ((RepLen + 2 >= MainLen) and (MainDist >= (1 shl 9))) or
       ((RepLen + 3 >= MainLen) and (MainDist >= (1 shl 15))) then
    begin
      FBackRes := RepIndex;
      MovePos(RepLen - 1);
      Exit(RepLen);
    end;

  if (MainLen < 2) or (NumAvail <= 2) then
    Exit(1);

  Len1 := ReadMatchDistances(FNumPairs);
  FLongestMatchLen := Len1;
  if Len1 >= 2 then
  begin
    NewDist := FMatches[FNumPairs - 1];
    if ((Len1 >= MainLen) and (NewDist < MainDist)) or
       ((Len1 = MainLen + 1) and not ChangePair(MainDist, NewDist)) or
       (Len1 > MainLen + 1) or
       ((Len1 + 1 >= MainLen) and (MainLen >= 3) and ChangePair(NewDist, MainDist)) then
      Exit(1);
  end;

  Data := FMf.GetPointerToCurrentPos - 1;
  for I := 0 to LZMA_NUM_REPS - 1 do
  begin
    Data2 := Data - FReps[I];
    if (Data[0] <> Data2[0]) or (Data[1] <> Data2[1]) then
      Continue;
    Limit := MainLen - 1;
    Len := 2;
    while True do
    begin
      if Len >= Limit then
        Exit(1);
      if Data[Len] <> Data2[Len] then
        Break;
      Inc(Len);
    end;
  end;

  FBackRes := MainDist + LZMA_NUM_REPS;
  if MainLen <> 2 then
    MovePos(MainLen - 2);
  Result := MainLen;
end;

procedure TLzmaEncoder.WriteEndMarker(PosState: Cardinal);
var
  Probs: PWord;
  M, NumBits: Cardinal;
begin
  RcBit(@FIsMatch[FState][PosState], 1);
  RcBit(@FIsRep[FState], 0);
  FState := kMatchNextStates[FState];
  LenEncode(FLenProbs, 0, PosState);

  Probs := @FPosSlotEncoder[0][0];
  M := 1;
  repeat
    RcBit(Probs + M, 1);
    M := (M shl 1) + 1;
  until M >= (1 shl kNumPosSlotBits);

  NumBits := 30 - kNumAlignBits;
  repeat
    FRcRange := FRcRange shr 1;
    Inc(FRcLow, FRcRange);
    if FRcRange < kTopValue then
    begin
      FRcRange := UInt32(FRcRange shl 8);
      RcShiftLow;
    end;
    Dec(NumBits);
  until NumBits = 0;

  Probs := @FPosAlignEncoder[0];
  M := 1;
  repeat
    RcBit(Probs + M, 1);
    M := (M shl 1) + 1;
  until M >= kAlignTableSize;
end;

function TLzmaEncoder.CheckErrors: SRes;
begin
  if FResult <> SZ_OK then
    Exit(FResult);
  if FRcRes <> SZ_OK then
    FResult := SZ_ERROR_WRITE;
  if FMf.Result_ <> SZ_OK then
    FResult := SZ_ERROR_READ;
  if FResult <> SZ_OK then
    FFinished := True;
  Result := FResult;
end;

function TLzmaEncoder.Flush(NowPos: UInt32): SRes;
begin
  FFinished := True;
  if FWriteEndMark then
    WriteEndMarker(NowPos and FPbMask);
  RcFlushData;
  RcFlushStream;
  Result := CheckErrors;
end;

function TLzmaEncoder.CodeOneBlock(MaxPackSize, MaxUnpackSize: UInt32): SRes;
var
  NowPos32, StartPos32, Processed, Dist, Sym, Bit, Pos2: UInt32;
  NumPairs, Len, PosState, Oci, State, PosSlot, FooterBits, Base, M: Cardinal;
  CurByte: Byte;
  Data: PByte;
  Probs, Prob: PWord;
begin
  if FNeedInit then
  begin
    FMf.Init;
    FNeedInit := False;
  end;

  if FFinished then
    Exit(FResult);
  Result := CheckErrors;
  if Result <> SZ_OK then
    Exit;

  NowPos32 := UInt32(FNowPos64);
  StartPos32 := NowPos32;

  if FNowPos64 = 0 then
  begin
    if FMf.GetNumAvailableBytes = 0 then
      Exit(Flush(NowPos32));
    ReadMatchDistances(NumPairs);
    RcBit(@FIsMatch[kState_Start][0], 0);
    CurByte := (FMf.GetPointerToCurrentPos - FAdditionalOffset)^;
    LitEncode(FLitProbs, CurByte);
    Dec(FAdditionalOffset);
    Inc(NowPos32);
  end;

  if FMf.GetNumAvailableBytes <> 0 then
    while True do
    begin
      if FFastMode then
        Len := GetOptimumFast
      else
      begin
        Oci := FOptCur;
        if FOptEnd = Oci then
          Len := GetOptimum(NowPos32)
        else
        begin
          Len := FOpt[Oci].Len;
          FBackRes := FOpt[Oci].Dist;
          FOptCur := Oci + 1;
        end;
      end;

      PosState := NowPos32 and FPbMask;
      Probs := @FIsMatch[FState][PosState];
      Dist := FBackRes;

      if Dist = MARK_LIT then
      begin
        RcBit(Probs, 0);
        Data := FMf.GetPointerToCurrentPos - FAdditionalOffset;
        Probs := LitProbsAt(NowPos32, (Data - 1)^);
        CurByte := Data^;
        State := FState;
        FState := kLiteralNextStates[State];
        if IsLitState(State) then
          LitEncode(Probs, CurByte)
        else
          LitEncodeMatched(Probs, CurByte, (Data - FReps[0])^);
      end
      else
      begin
        RcBit(Probs, 1);
        Probs := @FIsRep[FState];
        if Dist < LZMA_NUM_REPS then
        begin
          RcBit(Probs, 1);
          Probs := @FIsRepG0[FState];
          if Dist = 0 then
          begin
            RcBit(Probs, 0);
            Probs := @FIsRep0Long[FState][PosState];
            if Len <> 1 then
              RcBit(Probs, 1)
            else
            begin
              RcBit(Probs, 0);
              FState := kShortRepNextStates[FState];
            end;
          end
          else
          begin
            RcBit(Probs, 1);
            Probs := @FIsRepG1[FState];
            if Dist = 1 then
            begin
              RcBit(Probs, 0);
              Dist := FReps[1];
            end
            else
            begin
              RcBit(Probs, 1);
              Probs := @FIsRepG2[FState];
              if Dist = 2 then
              begin
                RcBit(Probs, 0);
                Dist := FReps[2];
              end
              else
              begin
                RcBit(Probs, 1);
                Dist := FReps[3];
                FReps[3] := FReps[2];
              end;
              FReps[2] := FReps[1];
            end;
            FReps[1] := FReps[0];
            FReps[0] := Dist;
          end;

          if Len <> 1 then
          begin
            LenEncode(FRepLenProbs, Len - LZMA_MATCH_LEN_MIN, PosState);
            Dec(FRepLenEncCounter);
            FState := kRepNextStates[FState];
          end;
        end
        else
        begin
          RcBit(Probs, 0);
          FState := kMatchNextStates[FState];
          LenEncode(FLenProbs, Len - LZMA_MATCH_LEN_MIN, PosState);

          Dec(Dist, LZMA_NUM_REPS);
          FReps[3] := FReps[2];
          FReps[2] := FReps[1];
          FReps[1] := FReps[0];
          FReps[0] := Dist + 1;

          Inc(FMatchPriceCount);
          PosSlot := GetPosSlot(Dist);
          Sym := UInt32(PosSlot) + (1 shl kNumPosSlotBits);
          Probs := @FPosSlotEncoder[GetLenToPosState(Len)][0];
          repeat
            Prob := Probs + (Sym shr kNumPosSlotBits);
            Bit := (Sym shr (kNumPosSlotBits - 1)) and 1;
            Sym := Sym shl 1;
            RcBit(Prob, Bit);
          until Sym >= (1 shl (kNumPosSlotBits * 2));

          if Dist >= kStartPosModelIndex then
          begin
            FooterBits := (PosSlot shr 1) - 1;
            if Dist < kNumFullDistances then
            begin
              Base := (2 or (PosSlot and 1)) shl FooterBits;
              RcTreeReverseEncode(@FPosEncoders[Base], FooterBits, Dist);
            end
            else
            begin
              Pos2 := UInt32((Dist or $F) shl (32 - FooterBits));
              repeat
                FRcRange := FRcRange shr 1;
                if (Pos2 and $80000000) <> 0 then
                  Inc(FRcLow, FRcRange);
                Pos2 := UInt32(Pos2 + Pos2);
                if FRcRange < kTopValue then
                begin
                  FRcRange := UInt32(FRcRange shl 8);
                  RcShiftLow;
                end;
              until Pos2 = $F0000000;

              M := 1;
              Bit := Dist and 1; Dist := Dist shr 1; RcBit(@FPosAlignEncoder[M], Bit); M := (M shl 1) + Bit;
              Bit := Dist and 1; Dist := Dist shr 1; RcBit(@FPosAlignEncoder[M], Bit); M := (M shl 1) + Bit;
              Bit := Dist and 1; Dist := Dist shr 1; RcBit(@FPosAlignEncoder[M], Bit); M := (M shl 1) + Bit;
              Bit := Dist and 1;                     RcBit(@FPosAlignEncoder[M], Bit);
            end;
          end;
        end;
      end;

      Inc(NowPos32, Len);
      Dec(FAdditionalOffset, Len);

      if FAdditionalOffset = 0 then
      begin
        if not FFastMode then
        begin
          if FMatchPriceCount >= 64 then
          begin
            FillAlignPrices;
            FillDistancesPrices;
            LenPriceUpdateTables(FLenEnc, Cardinal(1) shl FPb, FLenProbs);
          end;
          if FRepLenEncCounter <= 0 then
          begin
            FRepLenEncCounter := REP_LEN_COUNT;
            LenPriceUpdateTables(FRepLenEnc, Cardinal(1) shl FPb, FRepLenProbs);
          end;
        end;

        if FMf.GetNumAvailableBytes = 0 then
          Break;
        Processed := NowPos32 - StartPos32;

        if MaxPackSize <> 0 then
        begin
          if (UInt64(Processed) + kNumOpts + 300 >= MaxUnpackSize) or
             (RcGetProcessed + kPackReserve >= MaxPackSize) then
            Break;
        end
        else if Processed >= (1 shl 17) then
        begin
          Inc(FNowPos64, NowPos32 - StartPos32);
          Exit(CheckErrors);
        end;
      end;
    end;

  Inc(FNowPos64, NowPos32 - StartPos32);
  Result := Flush(NowPos32);
end;

{ ---------------------------------------------------------------------------
  Allocation / init
  --------------------------------------------------------------------------- }

function TLzmaEncoder.Alloc(KeepWindowSize: UInt32): SRes;
var
  BeforeSize, DictSize: UInt32;
  LcLp: Cardinal;
  Size: SizeT;
begin
  BeforeSize := kNumOpts;
  if FRcBufBase = nil then
  begin
    GetMem(FRcBufBase, RC_BUF_SIZE);
    FRcBufLim := FRcBufBase + RC_BUF_SIZE;
  end;

  LcLp := FLc + FLp;
  if (FLitProbs = nil) or (FSaveState.LitProbs = nil) or (FLcLp <> LcLp) then
  begin
    FreeLits;
    Size := (SizeT($300) * SizeOf(Word)) shl LcLp;
    try
      GetMem(FLitProbs, Size);
      GetMem(FSaveState.LitProbs, Size);
    except
      on EOutOfMemory do
      begin
        FreeLits;
        Exit(SZ_ERROR_MEM);
      end;
    end;
    FLcLp := LcLp;
  end;

  FMf.BigHash := FDictSize > kBigHashDicLimit;

  DictSize := FDictSize;
  if (DictSize = (UInt32(2) shl 30)) or (DictSize = (UInt32(3) shl 30)) then
    Dec(DictSize);

  if BeforeSize + DictSize < KeepWindowSize then
    BeforeSize := KeepWindowSize - DictSize;

  if not FMf.CreateMf(DictSize, BeforeSize, FNumFastBytes, LZMA_MATCH_LEN_MAX + 1) then
    Exit(SZ_ERROR_MEM);
  Result := SZ_OK;
end;

procedure TLzmaEncoder.InitEnc;
var
  I, J: Cardinal;
  K, Num: SizeT;
begin
  FState := 0;
  FReps[0] := 1; FReps[1] := 1; FReps[2] := 1; FReps[3] := 1;
  RcInit;
  for I := 0 to 15 do
    FPosAlignEncoder[I] := kProbInitValue;
  for I := 0 to kNumStates - 1 do
  begin
    for J := 0 to 15 do
    begin
      FIsMatch[I][J] := kProbInitValue;
      FIsRep0Long[I][J] := kProbInitValue;
    end;
    FIsRep[I] := kProbInitValue;
    FIsRepG0[I] := kProbInitValue;
    FIsRepG1[I] := kProbInitValue;
    FIsRepG2[I] := kProbInitValue;
  end;
  for I := 0 to kNumLenToPosStates - 1 do
    for J := 0 to 63 do
      FPosSlotEncoder[I][J] := kProbInitValue;
  for I := 0 to kNumFullDistances - 1 do
    FPosEncoders[I] := kProbInitValue;
  Num := SizeT($300) shl (FLp + FLc);
  for K := 0 to Num - 1 do
    FLitProbs[K] := kProbInitValue;
  for I := 0 to High(FLenProbs.Low) do
  begin
    FLenProbs.Low[I] := kProbInitValue;
    FRepLenProbs.Low[I] := kProbInitValue;
  end;
  for I := 0 to High(FLenProbs.High) do
  begin
    FLenProbs.High[I] := kProbInitValue;
    FRepLenProbs.High[I] := kProbInitValue;
  end;
  FOptEnd := 0;
  FOptCur := 0;
  for I := 0 to kNumOpts - 1 do
    FOpt[I].Price := kInfinityPrice;
  FAdditionalOffset := 0;
  FPbMask := (Cardinal(1) shl FPb) - 1;
  FLpMask := (UInt32($100) shl FLp) - (Cardinal($100) shr FLc);
end;

procedure TLzmaEncoder.InitPrices;
begin
  if not FFastMode then
  begin
    FillDistancesPrices;
    FillAlignPrices;
  end;
  FLenEnc.TableSize := FNumFastBytes + 1 - LZMA_MATCH_LEN_MIN;
  FRepLenEnc.TableSize := FLenEnc.TableSize;
  FRepLenEncCounter := REP_LEN_COUNT;
  LenPriceUpdateTables(FLenEnc, Cardinal(1) shl FPb, FLenProbs);
  LenPriceUpdateTables(FRepLenEnc, Cardinal(1) shl FPb, FRepLenProbs);
end;

function TLzmaEncoder.AllocAndInit(KeepWindowSize: UInt32): SRes;
var
  I: Cardinal;
begin
  I := kEndPosModelIndex div 2;
  while I < kDicLogSizeMax do
  begin
    if FDictSize <= (UInt32(1) shl I) then
      Break;
    Inc(I);
  end;
  FDistTableSize := I * 2;
  FFinished := False;
  FResult := SZ_OK;
  FNowPos64 := 0;
  FNeedInit := True;
  Result := Alloc(KeepWindowSize);
  if Result <> SZ_OK then
    Exit;
  InitEnc;
  InitPrices;
end;

{ ---------------------------------------------------------------------------
  Public encode API
  --------------------------------------------------------------------------- }

function TLzmaEncoder.Encode2: SRes;
var
  Abort: Boolean;
begin
  while True do
  begin
    Result := CodeOneBlock(0, 0);
    if (Result <> SZ_OK) or FFinished then
      Break;
    if Assigned(FProgress) then
    begin
      Abort := False;
      FProgress(Int64(FNowPos64), Int64(RcGetProcessed), Abort);
      if Abort then
        Exit(SZ_ERROR_PROGRESS);
    end;
  end;
end;

function TLzmaEncoder.Encode(OutStream: TLzOutStream; Reader: TLzInputReader): SRes;
begin
  FMf.SetStream(Reader);
  FRcOut := OutStream;
  Result := AllocAndInit(0);
  if Result <> SZ_OK then
    Exit;
  Result := Encode2;
end;

function TLzmaEncoder.MemEncode(Dest: PByte; var DestLen: SizeT; Src: PByte;
  SrcLen: SizeT; WriteEndMark: Boolean): SRes;
var
  Out_: TLzMemOut;
begin
  Out_ := TLzMemOut.Create;
  try
    Out_.Data := Dest;
    Out_.Rem := DestLen;
    Out_.Overflow := False;
    FWriteEndMark := WriteEndMark;
    FRcOut := Out_;
    Result := MemPrepare(Src, SrcLen, 0);
    if Result = SZ_OK then
    begin
      Result := Encode2;
      if (Result = SZ_OK) and (FNowPos64 <> SrcLen) then
        Result := SZ_ERROR_FAIL;
    end;
    DestLen := DestLen - Out_.Rem;
    if Out_.Overflow then
      Result := SZ_ERROR_OUTPUT_EOF;
  finally
    FRcOut := nil;
    Out_.Free;
  end;
end;

function TLzmaEncoder.PrepareForLzma2(Reader: TLzInputReader; KeepWindowSize: UInt32): SRes;
begin
  FMf.SetStream(Reader);
  Result := AllocAndInit(KeepWindowSize);
end;

function TLzmaEncoder.MemPrepare(Src: PByte; SrcLen: SizeT; KeepWindowSize: UInt32): SRes;
begin
  FMf.SetDirectInput(Src, SrcLen);
  SetDataSize(SrcLen);
  Result := AllocAndInit(KeepWindowSize);
end;

function TLzmaEncoder.GetCurBuf: PByte;
begin
  Result := FMf.GetPointerToCurrentPos - FAdditionalOffset;
end;

function TLzmaEncoder.CodeOneMemBlock(ReInit: Boolean; Dest: PByte; var DestLen: SizeT;
  DesiredPackSize: UInt32; var UnpackSize: UInt32): SRes;
var
  Out_: TLzMemOut;
  NowPos64: UInt64;
begin
  if FOwnedOut = nil then
    FOwnedOut := TLzMemOut.Create;
  Out_ := TLzMemOut(FOwnedOut);
  Out_.Data := Dest;
  Out_.Rem := DestLen;
  Out_.Overflow := False;

  FWriteEndMark := False;
  FFinished := False;
  FResult := SZ_OK;

  if ReInit then
    InitEnc;
  InitPrices;
  RcInit;
  FRcOut := Out_;
  NowPos64 := FNowPos64;

  Result := CodeOneBlock(DesiredPackSize, UnpackSize);

  UnpackSize := UInt32(FNowPos64 - NowPos64);
  DestLen := DestLen - Out_.Rem;
  if Out_.Overflow then
    Result := SZ_ERROR_OUTPUT_EOF;
end;

procedure TLzmaEncoder.SaveState;
begin
  FSaveState.State := FState;
  Move(FReps, FSaveState.Reps, SizeOf(FReps));
  Move(FPosAlignEncoder, FSaveState.PosAlignEncoder, SizeOf(FPosAlignEncoder));
  Move(FIsRep, FSaveState.IsRep, SizeOf(FIsRep));
  Move(FIsRepG0, FSaveState.IsRepG0, SizeOf(FIsRepG0));
  Move(FIsRepG1, FSaveState.IsRepG1, SizeOf(FIsRepG1));
  Move(FIsRepG2, FSaveState.IsRepG2, SizeOf(FIsRepG2));
  Move(FIsMatch, FSaveState.IsMatch, SizeOf(FIsMatch));
  Move(FIsRep0Long, FSaveState.IsRep0Long, SizeOf(FIsRep0Long));
  Move(FPosSlotEncoder, FSaveState.PosSlotEncoder, SizeOf(FPosSlotEncoder));
  Move(FPosEncoders, FSaveState.PosEncoders, SizeOf(FPosEncoders));
  FSaveState.LenProbs := FLenProbs;
  FSaveState.RepLenProbs := FRepLenProbs;
  Move(FLitProbs^, FSaveState.LitProbs^, (SizeT($300) * SizeOf(Word)) shl FLcLp);
end;

procedure TLzmaEncoder.RestoreState;
begin
  FState := FSaveState.State;
  Move(FSaveState.Reps, FReps, SizeOf(FReps));
  Move(FSaveState.PosAlignEncoder, FPosAlignEncoder, SizeOf(FPosAlignEncoder));
  Move(FSaveState.IsRep, FIsRep, SizeOf(FIsRep));
  Move(FSaveState.IsRepG0, FIsRepG0, SizeOf(FIsRepG0));
  Move(FSaveState.IsRepG1, FIsRepG1, SizeOf(FIsRepG1));
  Move(FSaveState.IsRepG2, FIsRepG2, SizeOf(FIsRepG2));
  Move(FSaveState.IsMatch, FIsMatch, SizeOf(FIsMatch));
  Move(FSaveState.IsRep0Long, FIsRep0Long, SizeOf(FIsRep0Long));
  Move(FSaveState.PosSlotEncoder, FPosSlotEncoder, SizeOf(FPosSlotEncoder));
  Move(FSaveState.PosEncoders, FPosEncoders, SizeOf(FPosEncoders));
  FLenProbs := FSaveState.LenProbs;
  FRepLenProbs := FSaveState.RepLenProbs;
  Move(FSaveState.LitProbs^, FLitProbs^, (SizeT($300) * SizeOf(Word)) shl FLcLp);
end;

function LzmaEncode(Dest: PByte; var DestLen: SizeT; Src: PByte; SrcLen: SizeT;
  const Props: TLzmaEncProps; PropsEncoded: PByte; var PropsSize: SizeT;
  WriteEndMark: Boolean): SRes;
var
  Enc: TLzmaEncoder;
begin
  Enc := TLzmaEncoder.Create;
  try
    Result := Enc.SetProps(Props);
    if Result = SZ_OK then
    begin
      Result := Enc.WriteProperties(PropsEncoded, PropsSize);
      if Result = SZ_OK then
        Result := Enc.MemEncode(Dest, DestLen, Src, SrcLen, WriteEndMark);
    end;
  finally
    Enc.Free;
  end;
end;

end.
