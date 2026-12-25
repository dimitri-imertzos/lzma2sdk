unit LzmaTypes;

{ Shared types, result codes and error helpers for the native Delphi
  port of the LZMA SDK.  No C objects, no external linkage.

  Result codes keep the SDK's numeric values so existing code that compares
  against SZ_OK / SZ_ERROR_DATA etc. keeps working. }

{$IFDEF FPC}{$MODE DELPHI}{$ENDIF}
{$Q-}{$R-}

interface

uses
  SysUtils;

type
  SRes   = Integer;
  SizeT  = NativeUInt;
  PSizeT = ^SizeT;

const
  SZ_OK                = 0;
  SZ_ERROR_DATA        = 1;
  SZ_ERROR_MEM         = 2;
  SZ_ERROR_CRC         = 3;
  SZ_ERROR_UNSUPPORTED = 4;
  SZ_ERROR_PARAM       = 5;
  SZ_ERROR_INPUT_EOF   = 6;
  SZ_ERROR_OUTPUT_EOF  = 7;
  SZ_ERROR_READ        = 8;
  SZ_ERROR_WRITE       = 9;
  SZ_ERROR_PROGRESS    = 10;
  SZ_ERROR_FAIL        = 11;
  SZ_ERROR_THREAD      = 12;
  SZ_ERROR_ARCHIVE     = 16;
  SZ_ERROR_NO_ARCHIVE  = 17;

type
  { Same ordinal values as the SDK's ELzmaStatus / ECoderStatus }
  TLzmaStatus = (
    lsNotSpecified,              // 0
    lsFinishedWithMark,          // 1
    lsNotFinished,               // 2
    lsNeedsMoreInput,            // 3
    lsMaybeFinishedWithoutMark   // 4
  );

  { Same ordinal values as ELzmaFinishMode / ECoderFinishMode }
  TLzmaFinishMode = (
    lfAny,   // stop anywhere when the output limit is reached
    lfEnd    // the stream must end exactly at the output limit
  );

  ELzmaError = class(Exception)
  private
    FCode: SRes;
  public
    constructor CreateCode(ACode: SRes; const AContext: string);
    { keeps AMsg as is (used to re-raise an error from another thread) }
    constructor CreateMsg(ACode: SRes; const AMsg: string);
    property Code: SRes read FCode;
  end;

  { Optional progress callback used by the convenience routines.
    Return False to abort (raises ELzmaError with SZ_ERROR_PROGRESS). }
  TLzmaProgressEvent = procedure(InSize, OutSize: Int64; var Abort: Boolean) of object;

function  SResToString(ACode: SRes): string;
procedure LzmaCheck(ACode: SRes; const AContext: string); {$IFNDEF FPC}inline;{$ENDIF}
procedure LzmaRaise(ACode: SRes; const AContext: string);

{ Little-endian helpers (unaligned safe) }
function  GetUi16(P: PByte): Word;   inline;
function  GetUi32(P: PByte): UInt32; inline;
function  GetUi64(P: PByte): UInt64; inline;
function  GetBe32(P: PByte): UInt32; inline;
procedure SetUi16(P: PByte; V: Word);   inline;
procedure SetUi32(P: PByte; V: UInt32); inline;
procedure SetUi64(P: PByte; V: UInt64); inline;
procedure SetBe32(P: PByte; V: UInt32); inline;

{ Number of logical CPUs (portable between Delphi and FPC) }
function LzmaCpuCount: Integer;

implementation

{$IFDEF MSWINDOWS}
uses
  Windows;
{$ENDIF}

constructor ELzmaError.CreateCode(ACode: SRes; const AContext: string);
begin
  FCode := ACode;
  if AContext <> '' then
    inherited Create(AContext + ': ' + SResToString(ACode))
  else
    inherited Create(SResToString(ACode));
end;

constructor ELzmaError.CreateMsg(ACode: SRes; const AMsg: string);
begin
  FCode := ACode;
  inherited Create(AMsg);
end;

function SResToString(ACode: SRes): string;
begin
  case ACode of
    SZ_OK:                Result := 'OK';
    SZ_ERROR_DATA:        Result := 'data error (corrupt input)';
    SZ_ERROR_MEM:         Result := 'out of memory';
    SZ_ERROR_CRC:         Result := 'checksum mismatch';
    SZ_ERROR_UNSUPPORTED: Result := 'unsupported method or properties';
    SZ_ERROR_PARAM:       Result := 'invalid parameter';
    SZ_ERROR_INPUT_EOF:   Result := 'unexpected end of input';
    SZ_ERROR_OUTPUT_EOF:  Result := 'output buffer too small';
    SZ_ERROR_READ:        Result := 'read error';
    SZ_ERROR_WRITE:       Result := 'write error';
    SZ_ERROR_PROGRESS:    Result := 'aborted by progress callback';
    SZ_ERROR_FAIL:        Result := 'internal failure';
    SZ_ERROR_THREAD:      Result := 'thread error';
    SZ_ERROR_ARCHIVE:     Result := 'header error';
    SZ_ERROR_NO_ARCHIVE:  Result := 'not an xz stream';
  else
    Result := 'error ' + IntToStr(ACode);
  end;
end;

procedure LzmaRaise(ACode: SRes; const AContext: string);
begin
  raise ELzmaError.CreateCode(ACode, AContext);
end;

procedure LzmaCheck(ACode: SRes; const AContext: string);
begin
  if ACode <> SZ_OK then
    LzmaRaise(ACode, AContext);
end;

function GetUi16(P: PByte): Word;
begin
  Result := Word(P[0]) or (Word(P[1]) shl 8);
end;

function GetUi32(P: PByte): UInt32;
begin
  Result := UInt32(P[0]) or (UInt32(P[1]) shl 8) or
            (UInt32(P[2]) shl 16) or (UInt32(P[3]) shl 24);
end;

function GetUi64(P: PByte): UInt64;
begin
  Result := UInt64(GetUi32(P)) or (UInt64(GetUi32(P + 4)) shl 32);
end;

function GetBe32(P: PByte): UInt32;
begin
  Result := (UInt32(P[0]) shl 24) or (UInt32(P[1]) shl 16) or
            (UInt32(P[2]) shl 8) or UInt32(P[3]);
end;

procedure SetUi16(P: PByte; V: Word);
begin
  P[0] := Byte(V);
  P[1] := Byte(V shr 8);
end;

procedure SetUi32(P: PByte; V: UInt32);
begin
  P[0] := Byte(V);
  P[1] := Byte(V shr 8);
  P[2] := Byte(V shr 16);
  P[3] := Byte(V shr 24);
end;

procedure SetUi64(P: PByte; V: UInt64);
begin
  SetUi32(P, UInt32(V));
  SetUi32(P + 4, UInt32(V shr 32));
end;

procedure SetBe32(P: PByte; V: UInt32);
begin
  P[0] := Byte(V shr 24);
  P[1] := Byte(V shr 16);
  P[2] := Byte(V shr 8);
  P[3] := Byte(V);
end;

function LzmaCpuCount: Integer;
{$IFDEF MSWINDOWS}
var
  SI: TSystemInfo;
begin
  GetSystemInfo(SI);
  Result := Integer(SI.dwNumberOfProcessors);
  if Result < 1 then
    Result := 1;
end;
{$ELSE}
begin
  {$IFDEF FPC}
  Result := GetCPUCount;
  {$ELSE}
  Result := CPUCount;
  {$ENDIF}
  if Result < 1 then
    Result := 1;
end;
{$ENDIF}

end.
