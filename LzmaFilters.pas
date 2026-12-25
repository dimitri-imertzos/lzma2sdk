unit LzmaFilters;

{ Branch converters (BCJ) and the Delta filter, ported from Bra.c, Bra86.c
  and Delta.c of the LZMA SDK 24.x.  Used by the xz decoder and encoder.

  Every converter has the SDK semantics:
    processed := Conv(Data, Size, Pc, Encoding)
  converts in place and returns how many bytes are final.  The rest (a small
  tail, at most LookAhead bytes) must be passed again at the start of the next
  call, with Pc advanced by "processed".  TXzFilter wraps that bookkeeping. }

{$IFDEF FPC}{$MODE DELPHI}{$GOTO ON}{$ENDIF}
{$Q-}{$R-}
{$POINTERMATH ON}

interface

uses
  LzmaTypes;

const
  XZ_ID_Delta = 3;
  XZ_ID_X86   = 4;
  XZ_ID_PPC   = 5;
  XZ_ID_IA64  = 6;
  XZ_ID_ARM   = 7;
  XZ_ID_ARMT  = 8;
  XZ_ID_SPARC = 9;
  XZ_ID_ARM64 = $A;
  XZ_ID_RISCV = $B;
  XZ_ID_LZMA2 = $21;

function BranchConvX86  (Data: PByte; Size: SizeT; Pc: UInt32; var State: UInt32; Encoding: Boolean): SizeT;
function BranchConvARM  (Data: PByte; Size: SizeT; Pc: UInt32; Encoding: Boolean): SizeT;
function BranchConvARMT (Data: PByte; Size: SizeT; Pc: UInt32; Encoding: Boolean): SizeT;
function BranchConvARM64(Data: PByte; Size: SizeT; Pc: UInt32; Encoding: Boolean): SizeT;
function BranchConvPPC  (Data: PByte; Size: SizeT; Pc: UInt32; Encoding: Boolean): SizeT;
function BranchConvSPARC(Data: PByte; Size: SizeT; Pc: UInt32; Encoding: Boolean): SizeT;
function BranchConvIA64 (Data: PByte; Size: SizeT; Pc: UInt32; Encoding: Boolean): SizeT;
function BranchConvRISCV_Enc(Data: PByte; Size: SizeT; Pc: UInt32): SizeT;
function BranchConvRISCV_Dec(Data: PByte; Size: SizeT; Pc: UInt32): SizeT;

type
  { One stateful non-LZMA2 xz filter (BCJ family or Delta) }
  TXzFilter = class
  private
    FId       : UInt32;
    FEncoding : Boolean;
    FIp       : UInt32;
    FStartIp  : UInt32;
    FX86State : UInt32;
    FDeltaDist: Cardinal;
    FDeltaPos : Byte;
    FDeltaHist: array[0..255] of Byte;
  public
    constructor Create(AId: UInt64; Props: PByte; PropsSize: Cardinal; AEncoding: Boolean);
    procedure Init;
    { Converts in place; returns number of bytes that are final }
    function  Convert(Data: PByte; Size: SizeT): SizeT;
    property Id: UInt32 read FId;
  end;

function XzFilterIdSupported(Id: UInt64): Boolean;
{ Validates filter properties, returns SZ_OK or SZ_ERROR_UNSUPPORTED }
function XzFilterCheckProps(Id: UInt64; Props: PByte; PropsSize: Cardinal): SRes;

implementation

{ ---------------------------------------------------------------------------
  x86 (BCJ)
  --------------------------------------------------------------------------- }

function NeedConvMsByte(B: UInt32): Boolean; inline;
begin
  Result := ((B + 1) and $FE) = 0;
end;

function BranchConvX86(Data: PByte; Size: SizeT; Pc: UInt32; var State: UInt32;
  Encoding: Boolean): SizeT;
var
  p, lim: PByte;
  mask: Cardinal;
  v, c: UInt32;
  first: Boolean;
label
  m0, m1, m2, a0, a1, a2, a3, main_loop, fin_p, fin;
begin
  if Size < 5 then
    Exit(0);
  p := Data;
  lim := Data + Size - 4;
  mask := State;
  Pc := Pc + 4;     // call/jump offset is relative to the next instruction
  first := True;

  while True do
  begin
    if not first then
      mask := mask or 4;
    first := False;

    { start: }
    if NativeUInt(p) >= NativeUInt(lim) then goto fin;
    v := GetUi32(p) xor $E8E8E8E8;
    Inc(p, 4);
    if (v and $FE) = 0 then goto m0;
    mask := mask shr 1;
    if (v and $FE00) = 0 then goto m1;
    mask := mask shr 1;
    if (v and $FE0000) = 0 then goto m2;
    mask := 0;
    if (v and $FE000000) = 0 then goto a3;
    goto main_loop;

  m0: Dec(p);
  m1: Dec(p);
  m2: Dec(p);
    if mask = 0 then goto a3;
    if NativeUInt(p) > NativeUInt(lim) then goto fin_p;
    if (mask > 4) or (mask = 3) then
    begin
      mask := mask shr 1;
      Continue;
    end;
    mask := mask shr 1;
    if NeedConvMsByte(p[mask]) then
      Continue;
    v := GetUi32(p);
    v := v + (UInt32(1) shl 24);
    if (v and $FE000000) <> 0 then
      Continue;
    c := Pc + UInt32(NativeUInt(p) - NativeUInt(Data));
    if Encoding then v := v + c else v := v - c;
    mask := mask shl 3;
    if NeedConvMsByte(v shr mask) then
    begin
      v := v xor ((UInt32($100) shl mask) - 1);
      if Encoding then v := v + c else v := v - c;
    end;
    mask := 0;
    v := v and ((UInt32(1) shl 25) - 1);
    v := v - (UInt32(1) shl 24);
    SetUi32(p, v);
    Inc(p, 4);
    goto main_loop;

  main_loop:
    if NativeUInt(p) >= NativeUInt(lim) then goto fin;
    while True do
    begin
      v := GetUi32(p) xor $E8E8E8E8;
      Inc(p, 4);
      if (v and $FE) = 0 then goto a0;
      if (v and $FE00) = 0 then goto a1;
      if (v and $FE0000) = 0 then goto a2;
      if (v and $FE000000) = 0 then goto a3;
      if NativeUInt(p) >= NativeUInt(lim) then goto fin;
    end;

  a0: Dec(p);
  a1: Dec(p);
  a2: Dec(p);
  a3:
    if NativeUInt(p) > NativeUInt(lim) then goto fin_p;
    v := GetUi32(p);
    v := v + (UInt32(1) shl 24);
    if (v and $FE000000) <> 0 then
      Continue;
    c := Pc + UInt32(NativeUInt(p) - NativeUInt(Data));
    if Encoding then v := v + c else v := v - c;
    v := v and ((UInt32(1) shl 25) - 1);
    v := v - (UInt32(1) shl 24);
    SetUi32(p, v);
    Inc(p, 4);
    goto main_loop;
  end;

fin_p:
  Dec(p);
fin:
  State := mask;
  Result := SizeT(NativeUInt(p) - NativeUInt(Data));
end;

{ ---------------------------------------------------------------------------
  RISC converters
  --------------------------------------------------------------------------- }

function BranchConvARM64(Data: PByte; Size: SizeT; Pc: UInt32; Encoding: Boolean): SizeT;
const
  flag = UInt32(1) shl (24 - 4);
  mask = (UInt32(1) shl 24) - (flag shl 1);
var
  p, lim: PByte;
  v, z, c: UInt32;
begin
  Size := Size and not SizeT(3);
  p := Data;
  lim := Data + Size;
  Pc := Pc - 4;
  while p <> lim do
  begin
    v := GetUi32(p);
    Inc(p, 4);
    if ((v - $94000000) and $FC000000) = 0 then
    begin
      c := (Pc + UInt32(NativeUInt(p) - NativeUInt(Data))) shr 2;
      if Encoding then v := v + c else v := v - c;
      v := v and $03FFFFFF;
      v := v or $94000000;
      SetUi32(p - 4, v);
      Continue;
    end;
    v := v - $90000000;
    if (v and $9F000000) = 0 then
    begin
      v := v + flag;
      if (v and mask) <> 0 then
        Continue;
      z := (v and $FFFFFFE0) or (v shr 26);
      c := ((Pc + UInt32(NativeUInt(p) - NativeUInt(Data))) shr (12 - 3)) and not UInt32(7);
      if Encoding then z := z + c else z := z - c;
      v := v and $1F;
      v := v or $90000000;
      v := v or (z shl 26);
      v := v or ($00FFFFE0 and ((z and ((flag shl 1) - 1)) - flag));
      SetUi32(p - 4, v);
    end;
  end;
  Result := Size;
end;

function BranchConvARM(Data: PByte; Size: SizeT; Pc: UInt32; Encoding: Boolean): SizeT;
var
  p, lim: PByte;
  v, c: UInt32;
begin
  Size := Size and not SizeT(3);
  p := Data;
  lim := Data + Size;
  Pc := Pc + 8 - 4;
  while NativeUInt(p) < NativeUInt(lim) do
  begin
    Inc(p, 4);
    if p[-1] = $EB then
    begin
      v := GetUi32(p - 4);
      c := (Pc + UInt32(NativeUInt(p) - NativeUInt(Data))) shr 2;
      if Encoding then v := v + c else v := v - c;
      v := v and $00FFFFFF;
      v := v or $EB000000;
      SetUi32(p - 4, v);
    end;
  end;
  Result := SizeT(NativeUInt(p) - NativeUInt(Data));
end;

function BranchConvPPC(Data: PByte; Size: SizeT; Pc: UInt32; Encoding: Boolean): SizeT;
var
  p, lim: PByte;
  v, c: UInt32;
begin
  Size := Size and not SizeT(3);
  p := Data;
  lim := Data + Size;
  Pc := Pc - 4;
  while p <> lim do
  begin
    v := GetBe32(p);
    Inc(p, 4);
    if ((v - $48000001) and $FC000003) = 0 then
    begin
      c := Pc + UInt32(NativeUInt(p) - NativeUInt(Data));
      if Encoding then v := v + c else v := v - c;
      v := v and $03FFFFFF;
      v := v or $48000000;
      SetBe32(p - 4, v);
    end;
  end;
  Result := Size;
end;

function BranchConvSPARC(Data: PByte; Size: SizeT; Pc: UInt32; Encoding: Boolean): SizeT;
const
  flag = UInt32(1) shl 22;
var
  p, lim: PByte;
  v, c: UInt32;
begin
  Size := Size and not SizeT(3);
  p := Data;
  lim := Data + Size;
  Pc := Pc - 4;
  while p <> lim do
  begin
    v := GetBe32(p);
    Inc(p, 4);
    v := v + (UInt32(5) shl 29);
    v := v xor (UInt32(7) shl 29);
    v := v + flag;
    if (v and UInt32($FF800000)) = 0 then   // (UInt32)0 - (flag << 1)
    begin
      v := v shl 2;
      c := Pc + UInt32(NativeUInt(p) - NativeUInt(Data));
      if Encoding then v := v + c else v := v - c;
      v := v and ((flag shl 3) - 1);
      v := v - (flag shl 2);
      v := v shr 2;
      v := v or (UInt32(1) shl 30);
      SetBe32(p - 4, v);
    end;
  end;
  Result := Size;
end;

function BranchConvARMT(Data: PByte; Size: SizeT; Pc: UInt32; Encoding: Boolean): SizeT;
var
  p, lim: PByte;
  b1, b3: Cardinal;
  v, c: UInt32;
label
  Done;
begin
  Size := Size and not SizeT(1);
  if Size <= 2 then
    Exit(0);
  Dec(Size, 2);
  p := Data;
  lim := Data + Size;
  repeat
    b1 := p[1];
    while True do
    begin
      if NativeUInt(p) >= NativeUInt(lim) then goto Done;
      b3 := p[3];
      Inc(p, 2);
      if (b3 and (b1 xor 8)) >= $F8 then Break;
      if NativeUInt(p) >= NativeUInt(lim) then goto Done;
      b1 := p[3];
      Inc(p, 2);
      if (b1 and (b3 xor 8)) >= $F8 then Break;
    end;
    v := (UInt32(GetUi16(p - 2)) shl 11) or (UInt32(GetUi16(p)) and $7FF);
    Inc(p, 2);
    c := (Pc + UInt32(NativeUInt(p) - NativeUInt(Data))) shr 1;
    if Encoding then v := v + c else v := v - c;
    SetUi16(p - 4, Word(((v shr 11) and $7FF) or $F000));
    SetUi16(p - 2, Word(v or $F800));
  until NativeUInt(p) >= NativeUInt(lim);
Done:
  Result := SizeT(NativeUInt(p) - NativeUInt(Data));
end;

function BranchConvIA64(Data: PByte; Size: SizeT; Pc: UInt32; Encoding: Boolean): SizeT;
var
  p, lim: PByte;
  m: Cardinal;
  t, z, v: UInt32;
begin
  Size := Size and not SizeT(15);
  p := Data;
  lim := Data + Size;
  Pc := Pc - (1 shl 4);
  Pc := Pc shr (4 - 1);
  while True do
  begin
    while True do
    begin
      if p = lim then
        Exit(Size);
      m := Cardinal(UInt32($334B0000) shr (p^ and $1E));
      Inc(p, 16);
      Inc(Pc, 1 shl 1);
      m := m and 3;
      if m <> 0 then Break;
    end;
    p := p + (NativeInt(m) * 5 - 20);
    repeat
      t := GetUi32(p);
      z := GetUi32(p + 1) shr m;
      Inc(p, 5);
      if (((t shr m) and ($70 shl 1)) = 0) and
         (((z - ($5000000 shl 1)) and ($F000000 shl 1)) = 0) then
      begin
        v := UInt32(($8FFFFF shl 1) or 1) and z;
        z := z xor v;
        if Encoding then
        begin
          Pc := Pc and (($1FFFFF shl 1) or 1);
          v := v + Pc;
        end
        else
        begin
          Pc := Pc or not UInt32(($1FFFFF shl 1) or 1);
          v := v - Pc;
        end;
        v := v and not UInt32($600000 shl 1);
        v := v + ($700000 shl 1);
        v := v and (($8FFFFF shl 1) or 1);
        z := z or v;
        z := z shl m;
        SetUi32(p + 1 - 5, z);
      end;
      Inc(m);
      m := m and 3;
    until m = 0;
  end;
end;

{ RISC-V }

const
  RISCV_REG_VAL = 2 shl 7;
  RISCV_CMD_VAL = 3;

function RiscvCheck1(v, b: UInt32): Boolean; inline;
begin
  Result := (((b - RISCV_CMD_VAL) xor (v shl 8)) and ($F8000 + RISCV_CMD_VAL)) = 0;
end;

function RiscvCheck2(v, r: UInt32): Boolean; inline;
begin
  Result := ((v - ((RISCV_CMD_VAL shl 12) or RISCV_REG_VAL or 8)) shl 18) < (r and $1D);
end;

function BranchConvRISCV_Enc(Data: PByte; Size: SizeT; Pc: UInt32): SizeT;
var
  p, lim: PByte;
  a, v, b, r, temp: UInt32;
label
  Done, Found;
begin
  p := Data;
  Size := Size and not SizeT(1);
  if Size <= 6 then
    Exit(0);
  Dec(Size, 6);
  lim := p + Size;
  while True do
  begin
    while True do
    begin
      if NativeUInt(p) >= NativeUInt(lim) then goto Done;
      a := (UInt32(GetUi16(p)) xor $10) + 1;
      if (a and $77) = 0 then goto Found;
      a := (UInt32(GetUi16(p + 2)) xor $10) + 1;
      Inc(p, 4);
      if (a and $77) = 0 then
      begin
        Dec(p, 2);
        if NativeUInt(p) >= NativeUInt(lim) then goto Done;
        goto Found;
      end;
    end;
  Found:
    v := a;
    a := GetUi32(p);
    if (v and 8) = 0 then
    begin
      { JAL }
      if ((v - $100) and $D80) <> 0 then
      begin
        Inc(p, 2);
        Continue;
      end;
      v := ((a and (UInt32(1) shl 31)) shr 11)
        or ((a and (UInt32($3FF) shl 21)) shr 20)
        or ((a and (UInt32(1) shl 20)) shr 9)
        or (a and (UInt32($FF) shl 12));
      v := v + (Pc + UInt32(NativeUInt(p) - NativeUInt(Data)));
      p[1] := Byte(((v shr 13) and $F0) or ((a shr 8) and $F));
      p[2] := Byte(v shr 9);
      p[3] := Byte(v shr 1);
      Inc(p, 4);
      Continue;
    end;
    { AUIPC }
    if (v and $E80) <> 0 then
    begin
      b := GetUi32(p + 4);
      if RiscvCheck1(v, b) then
      begin
        temp := (b shl 12) or ($17 + RISCV_REG_VAL);
        SetUi32(p, temp);
        a := a and $FFFFF000;
        { a += (Int32)b >> 20  (arithmetic shift, emulated: Pascal shr is logical) }
        a := a + (b shr 20) - ((b shr 19) and $1000);
        a := a + (Pc + UInt32(NativeUInt(p) - NativeUInt(Data)));
        SetBe32(p + 4, a);
        Inc(p, 8);
      end
      else
        Inc(p, 4 + 2);
    end
    else
    begin
      r := a shr 27;
      if RiscvCheck2(v, r) then
      begin
        v := GetUi32(p + 4);
        r := (r shl 7) + $17 + (v and $FFFFF000);
        a := (a shr 12) or (v shl 20);
        SetUi32(p, r);
        SetUi32(p + 4, a);
        Inc(p, 8);
      end
      else
        Inc(p, 4);
    end;
  end;
Done:
  Result := SizeT(NativeUInt(p) - NativeUInt(Data));
end;

function BranchConvRISCV_Dec(Data: PByte; Size: SizeT; Pc: UInt32): SizeT;
var
  p, lim: PByte;
  a, v, b, r, a_old: UInt32;
label
  Done, Found;
begin
  p := Data;
  Size := Size and not SizeT(1);
  if Size <= 6 then
    Exit(0);
  Dec(Size, 6);
  lim := p + Size;
  while True do
  begin
    while True do
    begin
      if NativeUInt(p) >= NativeUInt(lim) then goto Done;
      a := (UInt32(GetUi16(p)) xor $10) + 1;
      if (a and $77) = 0 then goto Found;
      a := (UInt32(GetUi16(p + 2)) xor $10) + 1;
      Inc(p, 4);
      if (a and $77) = 0 then
      begin
        Dec(p, 2);
        if NativeUInt(p) >= NativeUInt(lim) then goto Done;
        goto Found;
      end;
    end;
  Found:
    if (a and 8) = 0 then
    begin
      { JAL }
      a := a - ($100 - $7F);
      if (a and $D80) <> 0 then
      begin
        Inc(p, 2);
        Continue;
      end;
      a_old := (a + ($EF - $7F)) and $FFF;
      v := (UInt32(p[3]) shl 1) or (UInt32(p[2]) shl 9) or ((a and $F000) shl 5);
      v := v - (Pc + UInt32(NativeUInt(p) - NativeUInt(Data)));
      a := a_old
        or ((v shl 11) and (UInt32(1) shl 31))
        or ((v shl 20) and (UInt32($3FF) shl 21))
        or ((v shl 9) and (UInt32(1) shl 20))
        or (v and (UInt32($FF) shl 12));
      SetUi32(p, a);
      Inc(p, 4);
      Continue;
    end;
    { AUIPC }
    v := a;
    a := GetUi32(p);
    if (v and $E80) = 0 then
    begin
      r := a shr 27;
      if RiscvCheck2(v, r) then
      begin
        b := GetBe32(p + 4);
        v := a shr 12;
        b := b - (Pc + UInt32(NativeUInt(p) - NativeUInt(Data)));
        a := (r shl 7) + $17;
        a := a + ((b + $800) and $FFFFF000);
        v := v or (b shl 20);
        SetUi32(p, a);
        SetUi32(p + 4, v);
        Inc(p, 8);
      end
      else
        Inc(p, 4);
    end
    else
    begin
      b := GetUi32(p + 4);
      if not RiscvCheck1(v, b) then
        Inc(p, 4 + 2)
      else
      begin
        v := (a and $FFFFF000) or (b shr 20);
        a := (b shl 12) or ($17 + RISCV_REG_VAL);
        SetUi32(p, a);
        SetUi32(p + 4, v);
        Inc(p, 8);
      end;
    end;
  end;
Done:
  Result := SizeT(NativeUInt(p) - NativeUInt(Data));
end;

{ ---------------------------------------------------------------------------
  TXzFilter
  --------------------------------------------------------------------------- }

function XzFilterIdSupported(Id: UInt64): Boolean;
begin
  Result := (Id >= XZ_ID_Delta) and (Id <= XZ_ID_RISCV);
end;

function XzFilterCheckProps(Id: UInt64; Props: PByte; PropsSize: Cardinal): SRes;
var
  V: UInt32;
begin
  if not XzFilterIdSupported(Id) then
    Exit(SZ_ERROR_UNSUPPORTED);
  if Id = XZ_ID_Delta then
  begin
    if PropsSize <> 1 then Exit(SZ_ERROR_UNSUPPORTED);
    Exit(SZ_OK);
  end;
  if PropsSize = 4 then
  begin
    V := GetUi32(Props);
    case Id of
      XZ_ID_PPC, XZ_ID_ARM, XZ_ID_SPARC, XZ_ID_ARM64:
        if (V and 3) <> 0 then Exit(SZ_ERROR_UNSUPPORTED);
      XZ_ID_ARMT, XZ_ID_RISCV:
        if (V and 1) <> 0 then Exit(SZ_ERROR_UNSUPPORTED);
      XZ_ID_IA64:
        if (V and $F) <> 0 then Exit(SZ_ERROR_UNSUPPORTED);
    end;
  end
  else if PropsSize <> 0 then
    Exit(SZ_ERROR_UNSUPPORTED);
  Result := SZ_OK;
end;

constructor TXzFilter.Create(AId: UInt64; Props: PByte; PropsSize: Cardinal;
  AEncoding: Boolean);
begin
  inherited Create;
  LzmaCheck(XzFilterCheckProps(AId, Props, PropsSize), 'xz filter');
  FId := UInt32(AId);
  FEncoding := AEncoding;
  FStartIp := 0;
  if FId = XZ_ID_Delta then
    FDeltaDist := Cardinal(Props[0]) + 1
  else if PropsSize = 4 then
    FStartIp := GetUi32(Props);
  Init;
end;

procedure TXzFilter.Init;
begin
  FIp := FStartIp;
  FX86State := 0;
  FDeltaPos := 0;
  FillChar(FDeltaHist, SizeOf(FDeltaHist), 0);
end;

function TXzFilter.Convert(Data: PByte; Size: SizeT): SizeT;
var
  I: SizeT;
  B: Byte;
  Pos: Byte;
begin
  case FId of
    XZ_ID_Delta:
      begin
        Pos := FDeltaPos;
        if FEncoding then
          for I := 0 to SizeT(Size) - 1 do
          begin
            B := Data[I];
            Data[I] := Byte(B - FDeltaHist[Byte(Pos - FDeltaDist)]);
            FDeltaHist[Pos] := B;
            Inc(Pos);
          end
        else
          for I := 0 to SizeT(Size) - 1 do
          begin
            B := Byte(Data[I] + FDeltaHist[Byte(Pos - FDeltaDist)]);
            Data[I] := B;
            FDeltaHist[Pos] := B;
            Inc(Pos);
          end;
        FDeltaPos := Pos;
        Result := Size;
      end;
    XZ_ID_X86:   Result := BranchConvX86(Data, Size, FIp, FX86State, FEncoding);
    XZ_ID_PPC:   Result := BranchConvPPC(Data, Size, FIp, FEncoding);
    XZ_ID_IA64:  Result := BranchConvIA64(Data, Size, FIp, FEncoding);
    XZ_ID_ARM:   Result := BranchConvARM(Data, Size, FIp, FEncoding);
    XZ_ID_ARMT:  Result := BranchConvARMT(Data, Size, FIp, FEncoding);
    XZ_ID_SPARC: Result := BranchConvSPARC(Data, Size, FIp, FEncoding);
    XZ_ID_ARM64: Result := BranchConvARM64(Data, Size, FIp, FEncoding);
    XZ_ID_RISCV:
      if FEncoding then
        Result := BranchConvRISCV_Enc(Data, Size, FIp)
      else
        Result := BranchConvRISCV_Dec(Data, Size, FIp);
  else
    Result := Size;
  end;
  Inc(FIp, UInt32(Result));
end;

end.
