unit LzmaChecks;

{ CRC32 (slice-by-8), CRC64/ECMA-182 (slice-by-8) and SHA-256 in plain
  Delphi, plus the xz "check" wrapper.  Replaces 7zCrc.c, 7zCrcOpt.c,
  XzCrc64.c, XzCrc64Opt.c, Sha256.c (the HW-accelerated variants of the
  SDK are not needed for correctness). }

{$IFDEF FPC}{$MODE DELPHI}{$ENDIF}
{$Q-}{$R-}
{$POINTERMATH ON}

interface

uses
  LzmaTypes;

const
  CRC_INIT_VAL   = $FFFFFFFF;
  CRC64_INIT_VAL = UInt64($FFFFFFFFFFFFFFFF);

  XZ_CHECK_NO     = 0;
  XZ_CHECK_CRC32  = 1;
  XZ_CHECK_CRC64  = 4;
  XZ_CHECK_SHA256 = 10;
  XZ_CHECK_SIZE_MAX = 64;

function CrcUpdate(Crc: UInt32; Data: PByte; Size: SizeT): UInt32;
function CrcCalc(Data: PByte; Size: SizeT): UInt32;
function Crc64Update(Crc: UInt64; Data: PByte; Size: SizeT): UInt64;
function Crc64Calc(Data: PByte; Size: SizeT): UInt64;

type
  TSha256 = record
    State: array[0..7] of UInt32;
    Count: UInt64;               // bytes processed
    Buffer: array[0..63] of Byte;
    procedure Init;
    procedure Update(Data: PByte; Size: SizeT);
    procedure Final(Digest: PByte);  // 32 bytes; re-initializes
  end;

  TXzCheck = record
    Mode : Cardinal;
    Crc  : UInt32;
    Crc64: UInt64;
    Sha  : TSha256;
    procedure Init(AMode: Cardinal);
    procedure Update(Data: PByte; Size: SizeT);
    { Writes the check value (little-endian as stored in xz) and returns its
      size, or 0 when the check type is not one we can verify. }
    function  Final(Digest: PByte): Cardinal;
  end;

{ Size in bytes of the check field for an xz check type (0..15) }
function XzCheckSize(CheckType: Cardinal): Cardinal;
function XzCheckSupported(CheckType: Cardinal): Boolean;

implementation

var
  CrcTable  : array[0..8 * 256 - 1] of UInt32;
  Crc64Table: array[0..8 * 256 - 1] of UInt64;

procedure InitTables;
var
  I, J: Integer;
  R: UInt32;
  R64: UInt64;
begin
  for I := 0 to 255 do
  begin
    R := UInt32(I);
    for J := 0 to 7 do
      if (R and 1) <> 0 then
        R := (R shr 1) xor $EDB88320
      else
        R := R shr 1;
    CrcTable[I] := R;

    R64 := UInt64(I);
    for J := 0 to 7 do
      if (R64 and 1) <> 0 then
        R64 := (R64 shr 1) xor UInt64($C96C5795D7870F42)
      else
        R64 := R64 shr 1;
    Crc64Table[I] := R64;
  end;
  for I := 256 to 8 * 256 - 1 do
  begin
    R := CrcTable[I - 256];
    CrcTable[I] := CrcTable[R and $FF] xor (R shr 8);
    R64 := Crc64Table[I - 256];
    Crc64Table[I] := Crc64Table[R64 and $FF] xor (R64 shr 8);
  end;
end;

function CrcUpdate(Crc: UInt32; Data: PByte; Size: SizeT): UInt32;
var
  V, D: UInt32;
begin
  V := Crc;
  { align to 4 }
  while (Size > 0) and ((NativeUInt(Data) and 3) <> 0) do
  begin
    V := CrcTable[(V xor Data^) and $FF] xor (V shr 8);
    Inc(Data);
    Dec(Size);
  end;
  while Size >= 8 do
  begin
    V := V xor PUInt32(Data)^;
    D := PUInt32(Data + 4)^;
    V := CrcTable[$700 + (V and $FF)] xor
         CrcTable[$600 + ((V shr 8) and $FF)] xor
         CrcTable[$500 + ((V shr 16) and $FF)] xor
         CrcTable[$400 + (V shr 24)] xor
         CrcTable[$300 + (D and $FF)] xor
         CrcTable[$200 + ((D shr 8) and $FF)] xor
         CrcTable[$100 + ((D shr 16) and $FF)] xor
         CrcTable[D shr 24];
    Inc(Data, 8);
    Dec(Size, 8);
  end;
  while Size > 0 do
  begin
    V := CrcTable[(V xor Data^) and $FF] xor (V shr 8);
    Inc(Data);
    Dec(Size);
  end;
  Result := V;
end;

function CrcCalc(Data: PByte; Size: SizeT): UInt32;
begin
  Result := CrcUpdate(CRC_INIT_VAL, Data, Size) xor CRC_INIT_VAL;
end;

function Crc64Update(Crc: UInt64; Data: PByte; Size: SizeT): UInt64;
var
  V: UInt64;
  D0, D1: UInt32;
begin
  V := Crc;
  while (Size > 0) and ((NativeUInt(Data) and 3) <> 0) do
  begin
    V := Crc64Table[(V xor Data^) and $FF] xor (V shr 8);
    Inc(Data);
    Dec(Size);
  end;
  while Size >= 8 do
  begin
    D0 := UInt32(V) xor PUInt32(Data)^;
    D1 := UInt32(V shr 32) xor PUInt32(Data + 4)^;
    V := Crc64Table[$700 + (D0 and $FF)] xor
         Crc64Table[$600 + ((D0 shr 8) and $FF)] xor
         Crc64Table[$500 + ((D0 shr 16) and $FF)] xor
         Crc64Table[$400 + (D0 shr 24)] xor
         Crc64Table[$300 + (D1 and $FF)] xor
         Crc64Table[$200 + ((D1 shr 8) and $FF)] xor
         Crc64Table[$100 + ((D1 shr 16) and $FF)] xor
         Crc64Table[D1 shr 24];
    Inc(Data, 8);
    Dec(Size, 8);
  end;
  while Size > 0 do
  begin
    V := Crc64Table[(V xor Data^) and $FF] xor (V shr 8);
    Inc(Data);
    Dec(Size);
  end;
  Result := V;
end;

function Crc64Calc(Data: PByte; Size: SizeT): UInt64;
begin
  Result := Crc64Update(CRC64_INIT_VAL, Data, Size) xor CRC64_INIT_VAL;
end;

{ ---------------------------------------------------------------------------
  SHA-256
  --------------------------------------------------------------------------- }

const
  K256: array[0..63] of UInt32 = (
    $428a2f98, $71374491, $b5c0fbcf, $e9b5dba5, $3956c25b, $59f111f1, $923f82a4, $ab1c5ed5,
    $d807aa98, $12835b01, $243185be, $550c7dc3, $72be5d74, $80deb1fe, $9bdc06a7, $c19bf174,
    $e49b69c1, $efbe4786, $0fc19dc6, $240ca1cc, $2de92c6f, $4a7484aa, $5cb0a9dc, $76f988da,
    $983e5152, $a831c66d, $b00327c8, $bf597fc7, $c6e00bf3, $d5a79147, $06ca6351, $14292967,
    $27b70a85, $2e1b2138, $4d2c6dfc, $53380d13, $650a7354, $766a0abb, $81c2c92e, $92722c85,
    $a2bfe8a1, $a81a664b, $c24b8b70, $c76c51a3, $d192e819, $d6990624, $f40e3585, $106aa070,
    $19a4c116, $1e376c08, $2748774c, $34b0bcb5, $391c0cb3, $4ed8aa4a, $5b9cca4f, $682e6ff3,
    $748f82ee, $78a5636f, $84c87814, $8cc70208, $90befffa, $a4506ceb, $bef9a3f7, $c67178f2);

function Ror32(X: UInt32; N: Cardinal): UInt32; inline;
begin
  Result := (X shr N) or (X shl (32 - N));
end;

procedure Sha256Transform(var State: array of UInt32; Block: PByte);
var
  W: array[0..63] of UInt32;
  A, B, C, D, E, F, G, H, T1, T2: UInt32;
  I: Integer;
begin
  for I := 0 to 15 do
    W[I] := GetBe32(Block + I * 4);
  for I := 16 to 63 do
    W[I] := (Ror32(W[I-2], 17) xor Ror32(W[I-2], 19) xor (W[I-2] shr 10)) + W[I-7] +
            (Ror32(W[I-15], 7) xor Ror32(W[I-15], 18) xor (W[I-15] shr 3)) + W[I-16];
  A := State[0]; B := State[1]; C := State[2]; D := State[3];
  E := State[4]; F := State[5]; G := State[6]; H := State[7];
  for I := 0 to 63 do
  begin
    T1 := H + (Ror32(E, 6) xor Ror32(E, 11) xor Ror32(E, 25)) +
          ((E and F) xor ((not E) and G)) + K256[I] + W[I];
    T2 := (Ror32(A, 2) xor Ror32(A, 13) xor Ror32(A, 22)) +
          ((A and B) xor (A and C) xor (B and C));
    H := G; G := F; F := E; E := D + T1;
    D := C; C := B; B := A; A := T1 + T2;
  end;
  Inc(State[0], A); Inc(State[1], B); Inc(State[2], C); Inc(State[3], D);
  Inc(State[4], E); Inc(State[5], F); Inc(State[6], G); Inc(State[7], H);
end;

procedure TSha256.Init;
begin
  State[0] := $6a09e667; State[1] := $bb67ae85; State[2] := $3c6ef372; State[3] := $a54ff53a;
  State[4] := $510e527f; State[5] := $9b05688c; State[6] := $1f83d9ab; State[7] := $5be0cd19;
  Count := 0;
end;

procedure TSha256.Update(Data: PByte; Size: SizeT);
var
  Pos, N: Cardinal;
begin
  Pos := Cardinal(Count and 63);
  Inc(Count, Size);
  if Pos <> 0 then
  begin
    N := 64 - Pos;
    if N > Size then N := Cardinal(Size);
    Move(Data^, Buffer[Pos], N);
    Inc(Data, N);
    Dec(Size, N);
    Inc(Pos, N);
    if Pos < 64 then Exit;
    Sha256Transform(State, @Buffer[0]);
  end;
  while Size >= 64 do
  begin
    Sha256Transform(State, Data);
    Inc(Data, 64);
    Dec(Size, 64);
  end;
  if Size > 0 then
    Move(Data^, Buffer[0], Size);
end;

procedure TSha256.Final(Digest: PByte);
var
  Pos, I: Cardinal;
  Bits: UInt64;
begin
  Bits := Count shl 3;
  Pos := Cardinal(Count and 63);
  Buffer[Pos] := $80;
  Inc(Pos);
  if Pos > 56 then
  begin
    FillChar(Buffer[Pos], 64 - Pos, 0);
    Sha256Transform(State, @Buffer[0]);
    Pos := 0;
  end;
  FillChar(Buffer[Pos], 56 - Pos, 0);
  for I := 0 to 7 do
    Buffer[56 + I] := Byte(Bits shr (56 - I * 8));
  Sha256Transform(State, @Buffer[0]);
  for I := 0 to 7 do
    SetBe32(Digest + I * 4, State[I]);
  Init;
end;

{ ---------------------------------------------------------------------------
  xz check
  --------------------------------------------------------------------------- }

function XzCheckSize(CheckType: Cardinal): Cardinal;
begin
  CheckType := CheckType and $F;
  if CheckType = 0 then
    Result := 0
  else
    Result := Cardinal(4) shl ((CheckType - 1) div 3);
end;

function XzCheckSupported(CheckType: Cardinal): Boolean;
begin
  Result := CheckType in [XZ_CHECK_NO, XZ_CHECK_CRC32, XZ_CHECK_CRC64, XZ_CHECK_SHA256];
end;

procedure TXzCheck.Init(AMode: Cardinal);
begin
  Mode := AMode;
  case Mode of
    XZ_CHECK_CRC32:  Crc := CRC_INIT_VAL;
    XZ_CHECK_CRC64:  Crc64 := CRC64_INIT_VAL;
    XZ_CHECK_SHA256: Sha.Init;
  end;
end;

procedure TXzCheck.Update(Data: PByte; Size: SizeT);
begin
  if Size = 0 then Exit;
  case Mode of
    XZ_CHECK_CRC32:  Crc := CrcUpdate(Crc, Data, Size);
    XZ_CHECK_CRC64:  Crc64 := Crc64Update(Crc64, Data, Size);
    XZ_CHECK_SHA256: Sha.Update(Data, Size);
  end;
end;

function TXzCheck.Final(Digest: PByte): Cardinal;
begin
  case Mode of
    XZ_CHECK_CRC32:
      begin
        SetUi32(Digest, Crc xor CRC_INIT_VAL);
        Result := 4;
      end;
    XZ_CHECK_CRC64:
      begin
        SetUi64(Digest, Crc64 xor CRC64_INIT_VAL);
        Result := 8;
      end;
    XZ_CHECK_SHA256:
      begin
        Sha.Final(Digest);
        Result := 32;
      end;
  else
    Result := 0;
  end;
end;

initialization
  InitTables;
end.
