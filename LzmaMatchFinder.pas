unit LzmaMatchFinder;

{ Native Delphi port of LzFind.c (LZMA SDK 24.x): binary-tree (BT2..BT5)
  and hash-chain (HC4, HC5) match finders used by the LZMA encoder.

  Input is pulled through TLzInputReader (a method pointer), or taken
  directly from a memory buffer (SetDirectInput). }

{$IFDEF FPC}{$MODE DELPHI}{$ENDIF}
{$Q-}{$R-}
{$POINTERMATH ON}

interface

uses
  SysUtils, LzmaTypes;

type
  { Reads up to Size bytes into Buf; returns bytes read, 0 = end of input.
    May raise (the exception propagates out of the encoder). }
  TLzInputReader = function(Buf: PByte; Size: SizeT): SizeT of object;

  TLzMfMode = (mfBt2, mfBt3, mfBt4, mfBt5, mfHc4, mfHc5);

  TLzMatchFinder = class
  private
    FBuffer          : PByte;
    FPos             : UInt32;
    FPosLimit        : UInt32;
    FStreamPos       : UInt32;
    FLenLimit        : UInt32;
    FCyclicBufferPos : UInt32;
    FCyclicBufferSize: UInt32;
    FStreamEndWasReached: Boolean;
    FMatchMaxLen     : UInt32;
    FHash            : PUInt32;
    FSon             : PUInt32;
    FHashMask        : UInt32;
    FBufBase         : PByte;
    FReader          : TLzInputReader;
    FBlockSize       : UInt32;
    FKeepSizeBefore  : UInt32;
    FKeepSizeAfter   : UInt32;
    FDirectInputRem  : SizeT;
    FHistorySize     : UInt32;
    FFixedHashSize   : UInt32;
    FNumRefs         : SizeT;
    FCrc             : array[0..255] of UInt32;
    FMode            : TLzMfMode;

    procedure FreeHash;
    procedure FreeWindow;
    function  CreateWindow(ABlockSize: UInt32): Boolean;
    function  GetBlockSize(AHistorySize: UInt32): UInt32;
    function  GetHashMask(Hs: UInt32): UInt32;
    function  GetHashMask2(Hs: UInt32): UInt32;
    procedure ReadBlock;
    procedure MoveBlock;
    function  NeedMove: Boolean;
    procedure SetLimits;
    procedure CheckLimits;
    procedure MovePos; inline;
    procedure MovePosSlow;

    function  Bt2GetMatches(Distances: PUInt32): PUInt32;
    function  Bt3GetMatches(Distances: PUInt32): PUInt32;
    function  Bt4GetMatches(Distances: PUInt32): PUInt32;
    function  Bt5GetMatches(Distances: PUInt32): PUInt32;
    function  Hc4GetMatches(Distances: PUInt32): PUInt32;
    function  Hc5GetMatches(Distances: PUInt32): PUInt32;
    procedure Bt2Skip(Num: UInt32);
    procedure Bt3Skip(Num: UInt32);
    procedure Bt4Skip(Num: UInt32);
    procedure Bt5Skip(Num: UInt32);
    procedure Hc4Skip(Num: UInt32);
    procedure Hc5Skip(Num: UInt32);
  public
    { settings (set before Create) }
    CutValue        : UInt32;
    BtMode          : Boolean;
    BigHash         : Boolean;
    DirectInput     : Boolean;
    NumHashBytes    : UInt32;
    NumHashBytesMin : Byte;
    NumHashOutBits  : Byte;
    ExpectedDataSize: UInt64;
    Result_         : SRes;

    constructor Create;
    destructor  Destroy; override;

    procedure SetStream(AReader: TLzInputReader);
    procedure SetDirectInput(Src: PByte; SrcLen: SizeT);

    { Allocates window and hash tables. Returns False on failure. }
    function  CreateMf(AHistorySize, KeepAddBufferBefore, AMatchMaxLen,
                       KeepAddBufferAfter: UInt32): Boolean;
    procedure Init;

    function  GetNumAvailableBytes: UInt32; inline;
    function  GetPointerToCurrentPos: PByte; inline;
    function  GetMatches(Distances: PUInt32): PUInt32;
    procedure Skip(Num: UInt32);

    property HashMask: UInt32 read FHashMask;
  end;

implementation

const
  kBlockMoveAlign      = 1 shl 7;
  kBlockSizeAlign      = 1 shl 16;
  kBlockSizeReserveMin = 1 shl 24;
  kEmptyHashValue      = 0;
  kMaxValForNormalize  = UInt32(0);

  kHash2Size    = 1 shl 10;
  kHash3Size    = 1 shl 16;
  kFix3HashSize = kHash2Size;
  kFix4HashSize = kHash2Size + kHash3Size;
  kFix5HashSize = kFix4HashSize;
  kLzHash_CrcShift_1 = 5;
  kLzHash_CrcShift_2 = 10;

{ ---------------------------------------------------------------------------
  Helpers ported from the static functions of LzFind.c
  --------------------------------------------------------------------------- }

function Hc_GetMatchesSpec(LenLimit: SizeT; CurMatch, Pos: UInt32; Cur: PByte;
  Son: PUInt32; CyclicBufferPos: SizeT; CyclicBufferSize, CutValue: UInt32;
  D: PUInt32; MaxLen: Cardinal): PUInt32;
var
  Lim, C: PByte;
  Delta: UInt32;
  Diff: NativeInt;
  Len: Cardinal;
begin
  Lim := Cur + LenLimit;
  Son[CyclicBufferPos] := CurMatch;
  repeat
    if CurMatch = 0 then
      Break;
    Delta := Pos - CurMatch;
    if Delta >= CyclicBufferSize then
      Break;
    if CyclicBufferPos < Delta then
      CurMatch := Son[CyclicBufferPos - Delta + CyclicBufferSize]
    else
      CurMatch := Son[CyclicBufferPos - Delta];
    Diff := -NativeInt(Delta);
    if Cur[MaxLen] = Cur[NativeInt(MaxLen) + Diff] then
    begin
      C := Cur;
      while C^ = (C + Diff)^ do
      begin
        Inc(C);
        if C = Lim then
        begin
          D[0] := UInt32(NativeUInt(Lim) - NativeUInt(Cur));
          D[1] := Delta - 1;
          Exit(D + 2);
        end;
      end;
      Len := Cardinal(NativeUInt(C) - NativeUInt(Cur));
      if MaxLen < Len then
      begin
        MaxLen := Len;
        D[0] := Len;
        D[1] := Delta - 1;
        Inc(D, 2);
      end;
    end;
    Dec(CutValue);
  until CutValue = 0;
  Result := D;
end;

function GetMatchesSpec1(LenLimit, CurMatch, Pos: UInt32; Cur: PByte; Son: PUInt32;
  CyclicBufferPos: SizeT; CyclicBufferSize, CutValue: UInt32;
  D: PUInt32; MaxLen: UInt32): PUInt32;
var
  Ptr0, Ptr1, Pair: PUInt32;
  Len0, Len1, Len: Cardinal;
  CmCheck, Delta, Pair0: UInt32;
  Pb: PByte;
  Idx: SizeT;
begin
  Ptr0 := Son + (CyclicBufferPos shl 1) + 1;
  Ptr1 := Son + (CyclicBufferPos shl 1);
  Len0 := 0;
  Len1 := 0;
  CmCheck := Pos - CyclicBufferSize;
  if Pos < CyclicBufferSize then
    CmCheck := 0;
  if CmCheck < CurMatch then
    repeat
      Delta := Pos - CurMatch;
      if CyclicBufferPos < Delta then
        Idx := CyclicBufferPos - Delta + CyclicBufferSize
      else
        Idx := CyclicBufferPos - Delta;
      Pair := Son + (Idx shl 1);
      Pb := Cur - Delta;
      if Len0 < Len1 then Len := Len0 else Len := Len1;
      Pair0 := Pair[0];
      if Pb[Len] = Cur[Len] then
      begin
        Inc(Len);
        if (Len <> LenLimit) and (Pb[Len] = Cur[Len]) then
          repeat
            Inc(Len);
          until (Len = LenLimit) or (Pb[Len] <> Cur[Len]);
        if MaxLen < Len then
        begin
          MaxLen := Len;
          D^ := Len; Inc(D);
          D^ := Delta - 1; Inc(D);
          if Len = LenLimit then
          begin
            Ptr1^ := Pair0;
            Ptr0^ := Pair[1];
            Exit(D);
          end;
        end;
      end;
      if Pb[Len] < Cur[Len] then
      begin
        Ptr1^ := CurMatch;
        CurMatch := Pair[1];
        Ptr1 := Pair + 1;
        Len1 := Len;
      end
      else
      begin
        Ptr0^ := CurMatch;
        CurMatch := Pair[0];
        Ptr0 := Pair;
        Len0 := Len;
      end;
      Dec(CutValue);
    until (CutValue = 0) or not (CmCheck < CurMatch);
  Ptr0^ := kEmptyHashValue;
  Ptr1^ := kEmptyHashValue;
  Result := D;
end;

procedure SkipMatchesSpec(LenLimit, CurMatch, Pos: UInt32; Cur: PByte; Son: PUInt32;
  CyclicBufferPos: SizeT; CyclicBufferSize, CutValue: UInt32);
var
  Ptr0, Ptr1, Pair: PUInt32;
  Len0, Len1, Len: Cardinal;
  CmCheck, Delta: UInt32;
  Pb: PByte;
  Idx: SizeT;
begin
  Ptr0 := Son + (CyclicBufferPos shl 1) + 1;
  Ptr1 := Son + (CyclicBufferPos shl 1);
  Len0 := 0;
  Len1 := 0;
  CmCheck := Pos - CyclicBufferSize;
  if Pos < CyclicBufferSize then
    CmCheck := 0;
  if CmCheck < CurMatch then
    repeat
      Delta := Pos - CurMatch;
      if CyclicBufferPos < Delta then
        Idx := CyclicBufferPos - Delta + CyclicBufferSize
      else
        Idx := CyclicBufferPos - Delta;
      Pair := Son + (Idx shl 1);
      Pb := Cur - Delta;
      if Len0 < Len1 then Len := Len0 else Len := Len1;
      if Pb[Len] = Cur[Len] then
      begin
        repeat
          Inc(Len);
        until (Len = LenLimit) or (Pb[Len] <> Cur[Len]);
        if Len = LenLimit then
        begin
          Ptr1^ := Pair[0];
          Ptr0^ := Pair[1];
          Exit;
        end;
      end;
      if Pb[Len] < Cur[Len] then
      begin
        Ptr1^ := CurMatch;
        CurMatch := Pair[1];
        Ptr1 := Pair + 1;
        Len1 := Len;
      end
      else
      begin
        Ptr0^ := CurMatch;
        CurMatch := Pair[0];
        Ptr0 := Pair;
        Len0 := Len;
      end;
      Dec(CutValue);
    until (CutValue = 0) or not (CmCheck < CurMatch);
  Ptr0^ := kEmptyHashValue;
  Ptr1^ := kEmptyHashValue;
end;

procedure Normalize3(SubValue: UInt32; Items: PUInt32; NumItems: SizeT);
var
  I: SizeT;
  V: UInt32;
begin
  for I := 0 to SizeT(NumItems) - 1 do
  begin
    V := Items[I];
    if V < SubValue then V := SubValue;
    Items[I] := V - SubValue;
  end;
end;

{ ---------------------------------------------------------------------------
  TLzMatchFinder : construction / allocation
  --------------------------------------------------------------------------- }

constructor TLzMatchFinder.Create;
var
  I, J: Integer;
  R: UInt32;
begin
  inherited Create;
  ExpectedDataSize := UInt64($FFFFFFFFFFFFFFFF);
  CutValue := 32;
  BtMode := True;
  NumHashBytes := 4;
  NumHashBytesMin := 2;
  NumHashOutBits := 0;
  BigHash := False;
  for I := 0 to 255 do
  begin
    R := UInt32(I);
    for J := 0 to 7 do
      if (R and 1) <> 0 then
        R := (R shr 1) xor UInt32($EDB88320)
      else
        R := R shr 1;
    FCrc[I] := R;
  end;
end;

destructor TLzMatchFinder.Destroy;
begin
  FreeHash;
  FreeWindow;
  inherited;
end;

procedure TLzMatchFinder.FreeHash;
begin
  if FHash <> nil then
    FreeMem(FHash);
  FHash := nil;
  FSon := nil;
  FNumRefs := 0;
end;

procedure TLzMatchFinder.FreeWindow;
begin
  if FBufBase <> nil then
    FreeMem(FBufBase);
  FBufBase := nil;
  FBlockSize := 0;
end;

procedure TLzMatchFinder.SetStream(AReader: TLzInputReader);
begin
  FReader := AReader;
  DirectInput := False;
end;

procedure TLzMatchFinder.SetDirectInput(Src: PByte; SrcLen: SizeT);
begin
  FReader := nil;
  DirectInput := True;
  FBuffer := Src;
  FDirectInputRem := SrcLen;
end;

function TLzMatchFinder.CreateWindow(ABlockSize: UInt32): Boolean;
begin
  if ABlockSize = 0 then
    Exit(False);
  if (FBufBase = nil) or (FBlockSize <> ABlockSize) then
  begin
    FreeWindow;
    FBlockSize := ABlockSize;
    try
      GetMem(FBufBase, ABlockSize);
    except
      on EOutOfMemory do
      begin
        FBufBase := nil;
        FBlockSize := 0;
      end;
    end;
  end;
  Result := FBufBase <> nil;
end;

function TLzMatchFinder.GetBlockSize(AHistorySize: UInt32): UInt32;
const
  kBlockSizeMax = UInt32($FFFF0000);   // (UInt32)0 - kBlockSizeAlign
var
  Rem, Reserve: UInt32;
begin
  Result := FKeepSizeBefore + FKeepSizeAfter;
  if (FKeepSizeBefore < AHistorySize) or (Result < FKeepSizeBefore) then
    Exit(0);
  Rem := kBlockSizeMax - Result;
  if Result < (UInt32(1) shl 30) then
    Reserve := (Result shr 1)
  else
    Reserve := (Result shr 2);
  Reserve := Reserve + (1 shl 12) + kBlockMoveAlign + kBlockSizeAlign;
  if (Result >= kBlockSizeMax) or (Rem < kBlockSizeReserveMin) then
    Exit(0);
  if Reserve >= Rem then
    Result := kBlockSizeMax
  else
  begin
    Result := Result + Reserve;
    Result := Result and not UInt32(kBlockSizeAlign - 1);
  end;
end;

function TLzMatchFinder.GetHashMask2(Hs: UInt32): UInt32;
begin
  if NumHashBytes = 2 then
    Exit((1 shl 16) - 1);
  if Hs <> 0 then Dec(Hs);
  Hs := Hs or (Hs shr 1);
  Hs := Hs or (Hs shr 2);
  Hs := Hs or (Hs shr 4);
  Hs := Hs or (Hs shr 8);
  if Hs >= (1 shl 24) then
    if NumHashBytes = 3 then
      Hs := (1 shl 24) - 1;
  Hs := Hs or ((1 shl 16) - 1);
  if NumHashBytes >= 5 then
    Hs := Hs or ((256 shl kLzHash_CrcShift_2) - 1);
  Result := Hs;
end;

function TLzMatchFinder.GetHashMask(Hs: UInt32): UInt32;
begin
  if NumHashBytes = 2 then
    Exit((1 shl 16) - 1);
  if Hs <> 0 then Dec(Hs);
  Hs := Hs or (Hs shr 1);
  Hs := Hs or (Hs shr 2);
  Hs := Hs or (Hs shr 4);
  Hs := Hs or (Hs shr 8);
  Hs := Hs shr 1;
  if Hs >= (1 shl 24) then
  begin
    if NumHashBytes = 3 then
      Hs := (1 shl 24) - 1
    else
      Hs := Hs shr 1;
  end;
  Hs := Hs or ((1 shl 16) - 1);
  if NumHashBytes >= 5 then
    Hs := Hs or ((256 shl kLzHash_CrcShift_2) - 1);
  Result := Hs;
end;

function TLzMatchFinder.CreateMf(AHistorySize, KeepAddBufferBefore, AMatchMaxLen,
  KeepAddBufferAfter: UInt32): Boolean;
var
  Hs, HsCur, Hs2: UInt32;
  NumBits, NbMax: Cardinal;
  HashSizeSum, NewSize, NumSons: UInt64;
  FixedHashSize: UInt32;
  NewCyclicBufferSize: UInt32;
  Ok: Boolean;
begin
  FKeepSizeBefore := AHistorySize + KeepAddBufferBefore + 1;
  KeepAddBufferAfter := KeepAddBufferAfter + AMatchMaxLen;
  if KeepAddBufferAfter < NumHashBytes then
    KeepAddBufferAfter := NumHashBytes;
  FKeepSizeAfter := KeepAddBufferAfter;

  if DirectInput then
  begin
    FreeWindow;
    Ok := True;
  end
  else
    Ok := CreateWindow(GetBlockSize(AHistorySize));

  if Ok then
  begin
    if NumHashOutBits <> 0 then
    begin
      NumBits := NumHashOutBits;
      if NumHashBytes = 2 then NbMax := 16
      else if NumHashBytes = 3 then NbMax := 24
      else NbMax := 32;
      if NumBits >= NbMax then NumBits := NbMax;
      if NumBits >= 32 then
        Hs := UInt32($FFFFFFFF)
      else
        Hs := (UInt32(1) shl NumBits) - 1;
      Hs := Hs or ((1 shl 16) - 1);
      if NumHashBytes >= 5 then
        Hs := Hs or ((256 shl kLzHash_CrcShift_2) - 1);
      Hs2 := GetHashMask2(AHistorySize);
      if Hs >= Hs2 then Hs := Hs2;
      HsCur := Hs;
      if ExpectedDataSize < AHistorySize then
      begin
        Hs2 := GetHashMask2(UInt32(ExpectedDataSize));
        if HsCur >= Hs2 then HsCur := Hs2;
      end;
    end
    else
    begin
      Hs := GetHashMask(AHistorySize);
      HsCur := Hs;
      if ExpectedDataSize < AHistorySize then
      begin
        HsCur := GetHashMask(UInt32(ExpectedDataSize));
        if HsCur >= Hs then HsCur := Hs;
      end;
    end;

    FHashMask := HsCur;
    HashSizeSum := UInt64(Hs) + 1;

    FixedHashSize := 0;
    if (NumHashBytes > 2) and (NumHashBytesMin <= 2) then Inc(FixedHashSize, kHash2Size);
    if (NumHashBytes > 3) and (NumHashBytesMin <= 3) then Inc(FixedHashSize, kHash3Size);
    HashSizeSum := HashSizeSum + FixedHashSize;
    FFixedHashSize := FixedHashSize;

    FMatchMaxLen := AMatchMaxLen;

    NewCyclicBufferSize := AHistorySize + 1;
    FHistorySize := AHistorySize;
    FCyclicBufferSize := NewCyclicBufferSize;

    NumSons := NewCyclicBufferSize;
    if BtMode then
      NumSons := NumSons shl 1;
    NewSize := HashSizeSum + NumSons;
    NewSize := (NewSize + $F) and not UInt64($F);

    if NewSize > UInt64(High(SizeT) div SizeOf(UInt32)) then
    begin
      FreeHash;
      FreeWindow;
      Exit(False);
    end;

    { choose the GetMatches/Skip implementation }
    if not BtMode then
    begin
      if NumHashBytes <= 4 then FMode := mfHc4 else FMode := mfHc5;
    end
    else if NumHashBytes = 2 then FMode := mfBt2
    else if NumHashBytes = 3 then FMode := mfBt3
    else if NumHashBytes = 4 then FMode := mfBt4
    else FMode := mfBt5;

    if (FHash <> nil) and (FNumRefs >= NewSize) then
    begin
      FSon := FHash + SizeT(HashSizeSum);
      Exit(True);
    end;

    FreeHash;
    try
      GetMem(FHash, SizeT(NewSize) * SizeOf(UInt32));
    except
      on EOutOfMemory do
        FHash := nil;
    end;
    if FHash <> nil then
    begin
      FNumRefs := SizeT(NewSize);
      FSon := FHash + SizeT(HashSizeSum);
      Exit(True);
    end;
  end;

  FreeHash;
  FreeWindow;
  Result := False;
end;

{ ---------------------------------------------------------------------------
  Window management
  --------------------------------------------------------------------------- }

function TLzMatchFinder.GetNumAvailableBytes: UInt32;
begin
  Result := FStreamPos - FPos;
end;

function TLzMatchFinder.GetPointerToCurrentPos: PByte;
begin
  Result := FBuffer;
end;

procedure TLzMatchFinder.ReadBlock;
var
  CurSize: UInt32;
  Dest: PByte;
  Size: SizeT;
begin
  if FStreamEndWasReached or (Result_ <> SZ_OK) then
    Exit;

  if DirectInput then
  begin
    CurSize := $FFFFFFFF - GetNumAvailableBytes;
    if CurSize > FDirectInputRem then
      CurSize := UInt32(FDirectInputRem);
    Inc(FStreamPos, CurSize);
    Dec(FDirectInputRem, CurSize);
    if FDirectInputRem = 0 then
      FStreamEndWasReached := True;
    Exit;
  end;

  while True do
  begin
    Dest := FBuffer + GetNumAvailableBytes;
    Size := SizeT(NativeUInt(FBufBase + FBlockSize) - NativeUInt(Dest));
    if Size = 0 then
      Exit;
    Size := FReader(Dest, Size);
    if Size = 0 then
    begin
      FStreamEndWasReached := True;
      Exit;
    end;
    Inc(FStreamPos, UInt32(Size));
    if GetNumAvailableBytes > FKeepSizeAfter then
      Exit;
  end;
end;

procedure TLzMatchFinder.MoveBlock;
var
  Offset, KeepBefore: SizeT;
begin
  Offset := SizeT(NativeUInt(FBuffer) - NativeUInt(FBufBase)) - FKeepSizeBefore;
  KeepBefore := (Offset and (kBlockMoveAlign - 1)) + FKeepSizeBefore;
  FBuffer := FBufBase + KeepBefore;
  Move((FBufBase + (Offset and not SizeT(kBlockMoveAlign - 1)))^, FBufBase^,
    KeepBefore + SizeT(GetNumAvailableBytes));
end;

function TLzMatchFinder.NeedMove: Boolean;
begin
  if DirectInput then
    Exit(False);
  if FStreamEndWasReached or (Result_ <> SZ_OK) then
    Exit(False);
  Result := SizeT(NativeUInt(FBufBase + FBlockSize) - NativeUInt(FBuffer)) <= FKeepSizeAfter;
end;

procedure TLzMatchFinder.SetLimits;
var
  K, N, Ksa, Mm: UInt32;
begin
  N := kMaxValForNormalize - FPos;
  if N = 0 then
    N := UInt32($FFFFFFFF);
  K := FCyclicBufferSize - FCyclicBufferPos;
  if K < N then
    N := K;
  K := GetNumAvailableBytes;
  Ksa := FKeepSizeAfter;
  Mm := FMatchMaxLen;
  if K > Ksa then
    Dec(K, Ksa)
  else if K >= Mm then
  begin
    Dec(K, Mm);
    Inc(K);
  end
  else
  begin
    Mm := K;
    if K <> 0 then
      K := 1;
  end;
  FLenLimit := Mm;
  if K < N then
    N := K;
  FPosLimit := FPos + N;
end;

procedure TLzMatchFinder.Init;
var
  I: SizeT;
begin
  { high hash }
  for I := 0 to SizeT(FHashMask) do
    (FHash + FFixedHashSize)[I] := kEmptyHashValue;
  { low hash }
  if FFixedHashSize > 0 then
    for I := 0 to SizeT(FFixedHashSize) - 1 do
      FHash[I] := kEmptyHashValue;
  if not DirectInput then
    FBuffer := FBufBase;
  FPos := 1;
  FStreamPos := 1;
  Result_ := SZ_OK;
  FStreamEndWasReached := False;
  ReadBlock;
  FCyclicBufferPos := FPos;
  SetLimits;
end;

procedure TLzMatchFinder.CheckLimits;
var
  SubValue: UInt32;
  NumSonRefs: SizeT;
begin
  if FKeepSizeAfter = GetNumAvailableBytes then
  begin
    if NeedMove then
      MoveBlock;
    ReadBlock;
  end;

  if FPos = kMaxValForNormalize then
    if GetNumAvailableBytes >= NumHashBytes then
    begin
      SubValue := FPos - FHistorySize - 1;
      Dec(FPos, SubValue);
      Dec(FStreamPos, SubValue);
      Normalize3(SubValue, FHash, SizeT(FHashMask) + 1 + FFixedHashSize);
      NumSonRefs := FCyclicBufferSize;
      if BtMode then
        NumSonRefs := NumSonRefs shl 1;
      Normalize3(SubValue, FSon, NumSonRefs);
    end;

  if FCyclicBufferPos = FCyclicBufferSize then
    FCyclicBufferPos := 0;

  SetLimits;
end;

procedure TLzMatchFinder.MovePos;
begin
  Inc(FCyclicBufferPos);
  Inc(FBuffer);
  Inc(FPos);
  if FPos = FPosLimit then
    CheckLimits;
end;

procedure TLzMatchFinder.MovePosSlow;
begin
  MovePos;
end;

{ ---------------------------------------------------------------------------
  Match finders
  --------------------------------------------------------------------------- }

function TLzMatchFinder.Bt2GetMatches(Distances: PUInt32): PUInt32;
var
  LenLimit, Hv, CurMatch: UInt32;
  Cur: PByte;
begin
  LenLimit := FLenLimit;
  if LenLimit < 2 then
  begin
    MovePosSlow;
    Exit(Distances);
  end;
  Cur := FBuffer;
  Hv := GetUi16(Cur);
  CurMatch := FHash[Hv];
  FHash[Hv] := FPos;
  Distances := GetMatchesSpec1(LenLimit, CurMatch, FPos, FBuffer, FSon,
    FCyclicBufferPos, FCyclicBufferSize, CutValue, Distances, 1);
  MovePos;
  Result := Distances;
end;

function TLzMatchFinder.Bt3GetMatches(Distances: PUInt32): PUInt32;
var
  LenLimit, Hv, CurMatch, Temp, H2, D2, Pos, Mmm: UInt32;
  Cur, C, Lim: PByte;
  Hash: PUInt32;
  MaxLen: Cardinal;
begin
  LenLimit := FLenLimit;
  if LenLimit < 3 then
  begin
    MovePosSlow;
    Exit(Distances);
  end;
  Cur := FBuffer;
  Temp := FCrc[Cur[0]] xor Cur[1];
  H2 := Temp and (kHash2Size - 1);
  Hv := (Temp xor (UInt32(Cur[2]) shl 8)) and FHashMask;

  Hash := FHash;
  Pos := FPos;
  D2 := Pos - Hash[H2];
  CurMatch := (Hash + kFix3HashSize)[Hv];
  Hash[H2] := Pos;
  (Hash + kFix3HashSize)[Hv] := Pos;

  Mmm := FCyclicBufferSize;
  if Pos < Mmm then Mmm := Pos;

  MaxLen := 2;
  if (D2 < Mmm) and ((Cur - D2)^ = Cur^) then
  begin
    C := Cur + MaxLen;
    Lim := Cur + LenLimit;
    while (C <> Lim) and ((C - D2)^ = C^) do Inc(C);
    MaxLen := Cardinal(NativeUInt(C) - NativeUInt(Cur));
    Distances[0] := MaxLen;
    Distances[1] := D2 - 1;
    Inc(Distances, 2);
    if MaxLen = LenLimit then
    begin
      SkipMatchesSpec(LenLimit, CurMatch, FPos, FBuffer, FSon,
        FCyclicBufferPos, FCyclicBufferSize, CutValue);
      MovePos;
      Exit(Distances);
    end;
  end;
  Distances := GetMatchesSpec1(LenLimit, CurMatch, FPos, FBuffer, FSon,
    FCyclicBufferPos, FCyclicBufferSize, CutValue, Distances, MaxLen);
  MovePos;
  Result := Distances;
end;

function TLzMatchFinder.Bt4GetMatches(Distances: PUInt32): PUInt32;
var
  LenLimit, Hv, CurMatch, Temp, H2, H3, D2, D3, Pos, Mmm: UInt32;
  Cur, C, Lim: PByte;
  Hash: PUInt32;
  MaxLen: Cardinal;
begin
  LenLimit := FLenLimit;
  if LenLimit < 4 then
  begin
    MovePosSlow;
    Exit(Distances);
  end;
  Cur := FBuffer;
  Temp := FCrc[Cur[0]] xor Cur[1];
  H2 := Temp and (kHash2Size - 1);
  Temp := Temp xor (UInt32(Cur[2]) shl 8);
  H3 := Temp and (kHash3Size - 1);
  Hv := (Temp xor (FCrc[Cur[3]] shl kLzHash_CrcShift_1)) and FHashMask;

  Hash := FHash;
  Pos := FPos;
  D2 := Pos - Hash[H2];
  D3 := Pos - (Hash + kFix3HashSize)[H3];
  CurMatch := (Hash + kFix4HashSize)[Hv];
  Hash[H2] := Pos;
  (Hash + kFix3HashSize)[H3] := Pos;
  (Hash + kFix4HashSize)[Hv] := Pos;

  Mmm := FCyclicBufferSize;
  if Pos < Mmm then Mmm := Pos;

  MaxLen := 3;
  repeat
    if (D2 < Mmm) and ((Cur - D2)^ = Cur^) then
    begin
      Distances[0] := 2;
      Distances[1] := D2 - 1;
      Inc(Distances, 2);
      if (Cur - D2)[2] = Cur[2] then
        { distances[-2] = 3 is set by UPDATE_maxLen below }
      else if (D3 < Mmm) and ((Cur - D3)^ = Cur^) then
      begin
        D2 := D3;
        Distances[1] := D3 - 1;
        Inc(Distances, 2);
      end
      else
        Break;
    end
    else if (D3 < Mmm) and ((Cur - D3)^ = Cur^) then
    begin
      D2 := D3;
      Distances[1] := D3 - 1;
      Inc(Distances, 2);
    end
    else
      Break;

    C := Cur + MaxLen;
    Lim := Cur + LenLimit;
    while (C <> Lim) and ((C - D2)^ = C^) do Inc(C);
    MaxLen := Cardinal(NativeUInt(C) - NativeUInt(Cur));
    (Distances - 2)^ := MaxLen;
    if MaxLen = LenLimit then
    begin
      SkipMatchesSpec(LenLimit, CurMatch, FPos, FBuffer, FSon,
        FCyclicBufferPos, FCyclicBufferSize, CutValue);
      MovePos;
      Exit(Distances);
    end;
  until True;

  Distances := GetMatchesSpec1(LenLimit, CurMatch, FPos, FBuffer, FSon,
    FCyclicBufferPos, FCyclicBufferSize, CutValue, Distances, MaxLen);
  MovePos;
  Result := Distances;
end;

function TLzMatchFinder.Bt5GetMatches(Distances: PUInt32): PUInt32;
var
  LenLimit, Hv, CurMatch, Temp, H2, H3, D2, D3, Pos, Mmm: UInt32;
  Cur, C, Lim: PByte;
  Hash: PUInt32;
  MaxLen: Cardinal;
begin
  LenLimit := FLenLimit;
  if LenLimit < 5 then
  begin
    MovePosSlow;
    Exit(Distances);
  end;
  Cur := FBuffer;
  Temp := FCrc[Cur[0]] xor Cur[1];
  H2 := Temp and (kHash2Size - 1);
  Temp := Temp xor (UInt32(Cur[2]) shl 8);
  H3 := Temp and (kHash3Size - 1);
  Temp := Temp xor (FCrc[Cur[3]] shl kLzHash_CrcShift_1);
  Hv := (Temp xor (FCrc[Cur[4]] shl kLzHash_CrcShift_2)) and FHashMask;

  Hash := FHash;
  Pos := FPos;
  D2 := Pos - Hash[H2];
  D3 := Pos - (Hash + kFix3HashSize)[H3];
  CurMatch := (Hash + kFix5HashSize)[Hv];
  Hash[H2] := Pos;
  (Hash + kFix3HashSize)[H3] := Pos;
  (Hash + kFix5HashSize)[Hv] := Pos;

  Mmm := FCyclicBufferSize;
  if Pos < Mmm then Mmm := Pos;

  MaxLen := 4;
  repeat
    if (D2 < Mmm) and ((Cur - D2)^ = Cur^) then
    begin
      Distances[0] := 2;
      Distances[1] := D2 - 1;
      Inc(Distances, 2);
      if (Cur - D2)[2] = Cur[2] then
      else if (D3 < Mmm) and ((Cur - D3)^ = Cur^) then
      begin
        Distances[1] := D3 - 1;
        Inc(Distances, 2);
        D2 := D3;
      end
      else
        Break;
    end
    else if (D3 < Mmm) and ((Cur - D3)^ = Cur^) then
    begin
      Distances[1] := D3 - 1;
      Inc(Distances, 2);
      D2 := D3;
    end
    else
      Break;

    (Distances - 2)^ := 3;
    if (Cur - D2)[3] <> Cur[3] then
      Break;
    C := Cur + MaxLen;
    Lim := Cur + LenLimit;
    while (C <> Lim) and ((C - D2)^ = C^) do Inc(C);
    MaxLen := Cardinal(NativeUInt(C) - NativeUInt(Cur));
    (Distances - 2)^ := MaxLen;
    if MaxLen = LenLimit then
    begin
      SkipMatchesSpec(LenLimit, CurMatch, FPos, FBuffer, FSon,
        FCyclicBufferPos, FCyclicBufferSize, CutValue);
      MovePos;
      Exit(Distances);
    end;
  until True;

  Distances := GetMatchesSpec1(LenLimit, CurMatch, FPos, FBuffer, FSon,
    FCyclicBufferPos, FCyclicBufferSize, CutValue, Distances, MaxLen);
  MovePos;
  Result := Distances;
end;

function TLzMatchFinder.Hc4GetMatches(Distances: PUInt32): PUInt32;
var
  LenLimit, Hv, CurMatch, Temp, H2, H3, D2, D3, Pos, Mmm: UInt32;
  Cur, C, Lim: PByte;
  Hash: PUInt32;
  MaxLen: Cardinal;
begin
  LenLimit := FLenLimit;
  if LenLimit < 4 then
  begin
    MovePosSlow;
    Exit(Distances);
  end;
  Cur := FBuffer;
  Temp := FCrc[Cur[0]] xor Cur[1];
  H2 := Temp and (kHash2Size - 1);
  Temp := Temp xor (UInt32(Cur[2]) shl 8);
  H3 := Temp and (kHash3Size - 1);
  Hv := (Temp xor (FCrc[Cur[3]] shl kLzHash_CrcShift_1)) and FHashMask;

  Hash := FHash;
  Pos := FPos;
  D2 := Pos - Hash[H2];
  D3 := Pos - (Hash + kFix3HashSize)[H3];
  CurMatch := (Hash + kFix4HashSize)[Hv];
  Hash[H2] := Pos;
  (Hash + kFix3HashSize)[H3] := Pos;
  (Hash + kFix4HashSize)[Hv] := Pos;

  Mmm := FCyclicBufferSize;
  if Pos < Mmm then Mmm := Pos;

  MaxLen := 3;
  repeat
    if (D2 < Mmm) and ((Cur - D2)^ = Cur^) then
    begin
      Distances[0] := 2;
      Distances[1] := D2 - 1;
      Inc(Distances, 2);
      if (Cur - D2)[2] = Cur[2] then
      else if (D3 < Mmm) and ((Cur - D3)^ = Cur^) then
      begin
        D2 := D3;
        Distances[1] := D3 - 1;
        Inc(Distances, 2);
      end
      else
        Break;
    end
    else if (D3 < Mmm) and ((Cur - D3)^ = Cur^) then
    begin
      D2 := D3;
      Distances[1] := D3 - 1;
      Inc(Distances, 2);
    end
    else
      Break;

    C := Cur + MaxLen;
    Lim := Cur + LenLimit;
    while (C <> Lim) and ((C - D2)^ = C^) do Inc(C);
    MaxLen := Cardinal(NativeUInt(C) - NativeUInt(Cur));
    (Distances - 2)^ := MaxLen;
    if MaxLen = LenLimit then
    begin
      FSon[FCyclicBufferPos] := CurMatch;
      MovePos;
      Exit(Distances);
    end;
  until True;

  Distances := Hc_GetMatchesSpec(LenLimit, CurMatch, FPos, FBuffer, FSon,
    FCyclicBufferPos, FCyclicBufferSize, CutValue, Distances, MaxLen);
  MovePos;
  Result := Distances;
end;

function TLzMatchFinder.Hc5GetMatches(Distances: PUInt32): PUInt32;
var
  LenLimit, Hv, CurMatch, Temp, H2, H3, D2, D3, Pos, Mmm: UInt32;
  Cur, C, Lim: PByte;
  Hash: PUInt32;
  MaxLen: Cardinal;
begin
  LenLimit := FLenLimit;
  if LenLimit < 5 then
  begin
    MovePosSlow;
    Exit(Distances);
  end;
  Cur := FBuffer;
  Temp := FCrc[Cur[0]] xor Cur[1];
  H2 := Temp and (kHash2Size - 1);
  Temp := Temp xor (UInt32(Cur[2]) shl 8);
  H3 := Temp and (kHash3Size - 1);
  Temp := Temp xor (FCrc[Cur[3]] shl kLzHash_CrcShift_1);
  Hv := (Temp xor (FCrc[Cur[4]] shl kLzHash_CrcShift_2)) and FHashMask;

  Hash := FHash;
  Pos := FPos;
  D2 := Pos - Hash[H2];
  D3 := Pos - (Hash + kFix3HashSize)[H3];
  CurMatch := (Hash + kFix5HashSize)[Hv];
  Hash[H2] := Pos;
  (Hash + kFix3HashSize)[H3] := Pos;
  (Hash + kFix5HashSize)[Hv] := Pos;

  Mmm := FCyclicBufferSize;
  if Pos < Mmm then Mmm := Pos;

  MaxLen := 4;
  repeat
    if (D2 < Mmm) and ((Cur - D2)^ = Cur^) then
    begin
      Distances[0] := 2;
      Distances[1] := D2 - 1;
      Inc(Distances, 2);
      if (Cur - D2)[2] = Cur[2] then
      else if (D3 < Mmm) and ((Cur - D3)^ = Cur^) then
      begin
        Distances[1] := D3 - 1;
        Inc(Distances, 2);
        D2 := D3;
      end
      else
        Break;
    end
    else if (D3 < Mmm) and ((Cur - D3)^ = Cur^) then
    begin
      Distances[1] := D3 - 1;
      Inc(Distances, 2);
      D2 := D3;
    end
    else
      Break;

    (Distances - 2)^ := 3;
    if (Cur - D2)[3] <> Cur[3] then
      Break;
    C := Cur + MaxLen;
    Lim := Cur + LenLimit;
    while (C <> Lim) and ((C - D2)^ = C^) do Inc(C);
    MaxLen := Cardinal(NativeUInt(C) - NativeUInt(Cur));
    (Distances - 2)^ := MaxLen;
    if MaxLen = LenLimit then
    begin
      FSon[FCyclicBufferPos] := CurMatch;
      MovePos;
      Exit(Distances);
    end;
  until True;

  Distances := Hc_GetMatchesSpec(LenLimit, CurMatch, FPos, FBuffer, FSon,
    FCyclicBufferPos, FCyclicBufferSize, CutValue, Distances, MaxLen);
  MovePos;
  Result := Distances;
end;

{ ---- Skip ---- }

procedure TLzMatchFinder.Bt2Skip(Num: UInt32);
var
  Hv, CurMatch: UInt32;
begin
  repeat
    if FLenLimit < 2 then
    begin
      MovePosSlow;
      Dec(Num);
      Continue;
    end;
    Hv := GetUi16(FBuffer);
    CurMatch := FHash[Hv];
    FHash[Hv] := FPos;
    SkipMatchesSpec(FLenLimit, CurMatch, FPos, FBuffer, FSon,
      FCyclicBufferPos, FCyclicBufferSize, CutValue);
    MovePos;
    Dec(Num);
  until Num = 0;
end;

procedure TLzMatchFinder.Bt3Skip(Num: UInt32);
var
  Hv, CurMatch, Temp, H2: UInt32;
  Cur: PByte;
begin
  repeat
    if FLenLimit < 3 then
    begin
      MovePosSlow;
      Dec(Num);
      Continue;
    end;
    Cur := FBuffer;
    Temp := FCrc[Cur[0]] xor Cur[1];
    H2 := Temp and (kHash2Size - 1);
    Hv := (Temp xor (UInt32(Cur[2]) shl 8)) and FHashMask;
    CurMatch := (FHash + kFix3HashSize)[Hv];
    FHash[H2] := FPos;
    (FHash + kFix3HashSize)[Hv] := FPos;
    SkipMatchesSpec(FLenLimit, CurMatch, FPos, FBuffer, FSon,
      FCyclicBufferPos, FCyclicBufferSize, CutValue);
    MovePos;
    Dec(Num);
  until Num = 0;
end;

procedure TLzMatchFinder.Bt4Skip(Num: UInt32);
var
  Hv, CurMatch, Temp, H2, H3: UInt32;
  Cur: PByte;
begin
  repeat
    if FLenLimit < 4 then
    begin
      MovePosSlow;
      Dec(Num);
      Continue;
    end;
    Cur := FBuffer;
    Temp := FCrc[Cur[0]] xor Cur[1];
    H2 := Temp and (kHash2Size - 1);
    Temp := Temp xor (UInt32(Cur[2]) shl 8);
    H3 := Temp and (kHash3Size - 1);
    Hv := (Temp xor (FCrc[Cur[3]] shl kLzHash_CrcShift_1)) and FHashMask;
    CurMatch := (FHash + kFix4HashSize)[Hv];
    FHash[H2] := FPos;
    (FHash + kFix3HashSize)[H3] := FPos;
    (FHash + kFix4HashSize)[Hv] := FPos;
    SkipMatchesSpec(FLenLimit, CurMatch, FPos, FBuffer, FSon,
      FCyclicBufferPos, FCyclicBufferSize, CutValue);
    MovePos;
    Dec(Num);
  until Num = 0;
end;

procedure TLzMatchFinder.Bt5Skip(Num: UInt32);
var
  Hv, CurMatch, Temp, H2, H3: UInt32;
  Cur: PByte;
begin
  repeat
    if FLenLimit < 5 then
    begin
      MovePosSlow;
      Dec(Num);
      Continue;
    end;
    Cur := FBuffer;
    Temp := FCrc[Cur[0]] xor Cur[1];
    H2 := Temp and (kHash2Size - 1);
    Temp := Temp xor (UInt32(Cur[2]) shl 8);
    H3 := Temp and (kHash3Size - 1);
    Temp := Temp xor (FCrc[Cur[3]] shl kLzHash_CrcShift_1);
    Hv := (Temp xor (FCrc[Cur[4]] shl kLzHash_CrcShift_2)) and FHashMask;
    CurMatch := (FHash + kFix5HashSize)[Hv];
    FHash[H2] := FPos;
    (FHash + kFix3HashSize)[H3] := FPos;
    (FHash + kFix5HashSize)[Hv] := FPos;
    SkipMatchesSpec(FLenLimit, CurMatch, FPos, FBuffer, FSon,
      FCyclicBufferPos, FCyclicBufferSize, CutValue);
    MovePos;
    Dec(Num);
  until Num = 0;
end;

procedure TLzMatchFinder.Hc4Skip(Num: UInt32);
var
  Cur: PByte;
  Hash, Son: PUInt32;
  Pos, Num2, Rem, CycPos, CurMatch, Hv, Temp, H2, H3: UInt32;
begin
  repeat
    if FLenLimit < 4 then
    begin
      MovePosSlow;
      Dec(Num);
      Continue;
    end;
    Pos := FPos;
    Num2 := Num;
    Rem := FPosLimit - Pos;
    if Num2 >= Rem then Num2 := Rem;
    Dec(Num, Num2);
    CycPos := FCyclicBufferPos;
    Son := FSon + CycPos;
    FCyclicBufferPos := CycPos + Num2;
    Cur := FBuffer;
    Hash := FHash;
    repeat
      Temp := FCrc[Cur[0]] xor Cur[1];
      H2 := Temp and (kHash2Size - 1);
      Temp := Temp xor (UInt32(Cur[2]) shl 8);
      H3 := Temp and (kHash3Size - 1);
      Hv := (Temp xor (FCrc[Cur[3]] shl kLzHash_CrcShift_1)) and FHashMask;
      CurMatch := (Hash + kFix4HashSize)[Hv];
      Hash[H2] := Pos;
      (Hash + kFix3HashSize)[H3] := Pos;
      (Hash + kFix4HashSize)[Hv] := Pos;
      Inc(Cur);
      Inc(Pos);
      Son^ := CurMatch;
      Inc(Son);
      Dec(Num2);
    until Num2 = 0;
    FBuffer := Cur;
    FPos := Pos;
    if Pos = FPosLimit then
      CheckLimits;
  until Num = 0;
end;

procedure TLzMatchFinder.Hc5Skip(Num: UInt32);
var
  Cur: PByte;
  Hash, Son: PUInt32;
  Pos, Num2, Rem, CycPos, CurMatch, Hv, Temp, H2, H3: UInt32;
begin
  repeat
    if FLenLimit < 5 then
    begin
      MovePosSlow;
      Dec(Num);
      Continue;
    end;
    Pos := FPos;
    Num2 := Num;
    Rem := FPosLimit - Pos;
    if Num2 >= Rem then Num2 := Rem;
    Dec(Num, Num2);
    CycPos := FCyclicBufferPos;
    Son := FSon + CycPos;
    FCyclicBufferPos := CycPos + Num2;
    Cur := FBuffer;
    Hash := FHash;
    repeat
      Temp := FCrc[Cur[0]] xor Cur[1];
      H2 := Temp and (kHash2Size - 1);
      Temp := Temp xor (UInt32(Cur[2]) shl 8);
      H3 := Temp and (kHash3Size - 1);
      Temp := Temp xor (FCrc[Cur[3]] shl kLzHash_CrcShift_1);
      Hv := (Temp xor (FCrc[Cur[4]] shl kLzHash_CrcShift_2)) and FHashMask;
      CurMatch := (Hash + kFix5HashSize)[Hv];
      Hash[H2] := Pos;
      (Hash + kFix3HashSize)[H3] := Pos;
      (Hash + kFix5HashSize)[Hv] := Pos;
      Inc(Cur);
      Inc(Pos);
      Son^ := CurMatch;
      Inc(Son);
      Dec(Num2);
    until Num2 = 0;
    FBuffer := Cur;
    FPos := Pos;
    if Pos = FPosLimit then
      CheckLimits;
  until Num = 0;
end;

function TLzMatchFinder.GetMatches(Distances: PUInt32): PUInt32;
begin
  case FMode of
    mfBt2: Result := Bt2GetMatches(Distances);
    mfBt3: Result := Bt3GetMatches(Distances);
    mfBt4: Result := Bt4GetMatches(Distances);
    mfBt5: Result := Bt5GetMatches(Distances);
    mfHc4: Result := Hc4GetMatches(Distances);
  else
    Result := Hc5GetMatches(Distances);
  end;
end;

procedure TLzMatchFinder.Skip(Num: UInt32);
begin
  if Num = 0 then Exit;
  case FMode of
    mfBt2: Bt2Skip(Num);
    mfBt3: Bt3Skip(Num);
    mfBt4: Bt4Skip(Num);
    mfBt5: Bt5Skip(Num);
    mfHc4: Hc4Skip(Num);
  else
    Hc5Skip(Num);
  end;
end;

end.
