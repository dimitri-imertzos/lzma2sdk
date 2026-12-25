unit LZMASDK;

{ LZMA SDK for Delphi - pure Delphi edition.

  Drop-in replacement for the old LZMASDK.pas that linked the C SDK
  (.obj / lzma_sdk_all.o).  No object files, no external declarations, no
  C structs: everything runs on native Delphi classes from these units:

    LzmaTypes        result codes, ELzmaError, helpers
    LzmaChecks       CRC32 / CRC64 / SHA-256
    LzmaFilters      BCJ (x86, ARM, ARMT, ARM64, PPC, SPARC, IA64, RISC-V), Delta
    LzmaDecoder      TLzmaDec / TLzma2Dec (growing dictionary, no up-front 4 GB alloc)
    XzDecoder        TXzDecoder (streaming .xz reader)
    LzmaMtDecoder    TLzmaMtDecoder (parallel .xz and raw LZMA2 decoding)
    LzmaMatchFinder  BT2/3/4/5, HC4/5 match finders
    LzmaEncoder      TLzmaEncoder (bit-exact with the C SDK)
    LzmaMtEncoder    block-parallel encoder engine
    Lzma2Encoder     TLzma2Encoder (single and multithreaded)
    XzEncoder        TXzEncoder (single and multithreaded)

  The public classes, functions and constants keep their old names and
  parameters, so existing code compiles unchanged.  What was removed: the
  raw C entry points (XzEnc_Create, LzmaDec_Allocate, XzDecMt_Decode, ...)
  and the C struct mirrors that only existed to call them.  The props
  records CLzmaEncProps / CLzma2EncProps / CXzProps / CXzFilterProps remain
  (as aliases of the native records) together with their *_Init procedures,
  and LzmaEncode / LzmaDecode keep their old buffer signatures.

  Behaviour changes worth knowing:
  - Decoders raise ELzmaError (an Exception) on corrupt OR truncated input.
    The old classes silently returned short data on a truncated stream.
  - The LZMA2 decoder grows its dictionary as data arrives, so a big
    dictionary prop (up to 4 GB) no longer fails with an allocation error.
  - TXZDecompressMTStream really runs in parallel, including on files whose
    block headers carry no sizes (as written by the old single-threaded
    encoder) and on single-block files with LZMA2 dictionary resets.
  - TLzma2DecompressStream and Lzma2Decompress accept an optional thread
    count for parallel raw LZMA2 decoding.
  - Multithreaded compression streams (Threads > 1) do the work directly in
    Write: no ring buffer and no extra encoder thread. }

{$IFDEF FPC}{$MODE DELPHI}{$ENDIF}
{$Q-}{$R-}
{$POINTERMATH ON}

interface

uses
  SysUtils, Classes, SyncObjs, Utils,
  LzmaTypes, LzmaChecks, LzmaDecoder, XzDecoder, LzmaMtDecoder,
  LzmaMatchFinder, LzmaEncoder, Lzma2Encoder, XzEncoder;

{ ══════════════════════════════════════════════════════════════════════════
  1.  Types and constants (same names and values as before)
  ══════════════════════════════════════════════════════════════════════════ }

const
  LZMA_PIPE_SIZE = 1 shl 20;

type
  TlzmaParams = packed record
    level: integer;
    dictSize: UInt32;
    numThreads: integer;
  end;

  TXZCompressParams = record
    level: integer;
    Threads: cardinal;
    blocksize: cardinal;
  end;

  SRes   = LzmaTypes.SRes;
  SizeT  = LzmaTypes.SizeT;
  PSizeT = ^SizeT;

  ELzmaError = LzmaTypes.ELzmaError;

const
  SZ_OK                = LzmaTypes.SZ_OK;
  SZ_ERROR_DATA        = LzmaTypes.SZ_ERROR_DATA;
  SZ_ERROR_MEM         = LzmaTypes.SZ_ERROR_MEM;
  SZ_ERROR_CRC         = LzmaTypes.SZ_ERROR_CRC;
  SZ_ERROR_UNSUPPORTED = LzmaTypes.SZ_ERROR_UNSUPPORTED;
  SZ_ERROR_PARAM       = LzmaTypes.SZ_ERROR_PARAM;
  SZ_ERROR_INPUT_EOF   = LzmaTypes.SZ_ERROR_INPUT_EOF;
  SZ_ERROR_OUTPUT_EOF  = LzmaTypes.SZ_ERROR_OUTPUT_EOF;
  SZ_ERROR_READ        = LzmaTypes.SZ_ERROR_READ;
  SZ_ERROR_WRITE       = LzmaTypes.SZ_ERROR_WRITE;
  SZ_ERROR_PROGRESS    = LzmaTypes.SZ_ERROR_PROGRESS;
  SZ_ERROR_FAIL        = LzmaTypes.SZ_ERROR_FAIL;
  SZ_ERROR_THREAD      = LzmaTypes.SZ_ERROR_THREAD;
  SZ_ERROR_ARCHIVE     = LzmaTypes.SZ_ERROR_ARCHIVE;
  SZ_ERROR_NO_ARCHIVE  = LzmaTypes.SZ_ERROR_NO_ARCHIVE;

  { XZ integrity check identifiers }
  XZ_CHECK_NO     = 0;
  XZ_CHECK_CRC32  = 1;   // recommended default
  XZ_CHECK_CRC64  = 4;
  XZ_CHECK_SHA256 = 10;

  XZ_PROPS_BLOCK_SIZE_AUTO  = XzEncoder.XZ_PROPS_BLOCK_SIZE_AUTO;
  XZ_PROPS_BLOCK_SIZE_SOLID = XzEncoder.XZ_PROPS_BLOCK_SIZE_SOLID;

  LZMA_PROPS_SIZE = 5;

  { Status values (same numbers as the SDK) }
  CODER_STATUS_NOT_SPECIFIED              = 0;
  CODER_STATUS_FINISHED_WITH_MARK         = 1;
  CODER_STATUS_NOT_FINISHED               = 2;
  CODER_STATUS_NEEDS_MORE_INPUT           = 3;

  LZMA_STATUS_NOT_SPECIFIED               = 0;
  LZMA_STATUS_FINISHED_WITH_MARK          = 1;
  LZMA_STATUS_NOT_FINISHED                = 2;
  LZMA_STATUS_NEEDS_MORE_INPUT            = 3;
  LZMA_STATUS_MAYBE_FINISHED_WITHOUT_MARK = 4;

  LZMA_FINISH_ANY = 0;
  LZMA_FINISH_END = 1;

type
  ECoderStatus = Integer;
  ELzmaStatus  = Integer;

  { The props records are the native ones; field names match the C structs
    (Delphi is case-insensitive), so code like
      Props.lzma2Props.lzmaProps.level := 9;
    keeps working. }
  CLzmaEncProps  = TLzmaEncProps;
  CLzma2EncProps = TLzma2EncProps;
  CXzFilterProps = TXzFilterProps;
  CXzProps       = TXzEncProps;

  { Allocator handles are no longer used; kept so old call sites compile }
  ISzAlloc = Pointer;

procedure LzmaEncProps_Init (var p: CLzmaEncProps);
procedure Lzma2EncProps_Init(var p: CLzma2EncProps);
procedure XzFilterProps_Init(var p: CXzFilterProps);
procedure XzProps_Init      (var p: CXzProps);

{ Builds xz props.
  Level  : 0..9 (LZMA2 preset)
  Threads: 1 = single-thread solid stream
           2+ = multi-block, block-parallel (blocks carry their sizes, so the
                result can also be decoded in parallel)
  CheckId: XZ_CHECK_CRC32 / XZ_CHECK_CRC64 / XZ_CHECK_SHA256 / XZ_CHECK_NO }
function BuildXzProps(Level, Threads, CheckId: Integer;
                      DictSize: UInt32 = 0): CXzProps;

{ ══════════════════════════════════════════════════════════════════════════
  2.  Buffer API (LZMA1), old signatures.  alloc/progress are ignored.
  ══════════════════════════════════════════════════════════════════════════ }

function LzmaEncode(dest: PByte; var destLen: SizeT;
                    src: PByte; srcLen: SizeT;
                    const props: CLzmaEncProps;
                    propsEncoded: PByte; var propsSize: SizeT;
                    writeEndMark: Integer;
                    progress: Pointer;
                    alloc, allocBig: ISzAlloc): SRes;

function LzmaDecode(dest: PByte; var destLen: SizeT;
                    src: PByte; var srcLen: SizeT;
                    propData: PByte; propSize: Cardinal;
                    finishMode: Integer;
                    var status: ELzmaStatus;
                    alloc: ISzAlloc): SRes;

{ Raw LZMA1, buffer-to-buffer.  PropsOut receives the 5 props bytes you
  must keep and pass back to LzmaDecompressBuf. }
function LzmaCompressBuf(const Src; SrcLen: NativeUInt;
                         var Dest; var DestLen: NativeUInt;
                         var PropsOut: TBytes;
                         Level: Integer = 6; DictSize: UInt32 = 0): Boolean;

function LzmaDecompressBuf(const Src; SrcLen: NativeUInt;
                           var Dest; var DestLen: NativeUInt;
                           const Props: TBytes): Boolean;

{ Props (5 bytes) + LZMA data in one block.  Returns the total size or 0. }
function LzmaBlockCompress(Src: Pointer; SrcLen: Int64;
                           Dst: Pointer; DstCapacity: Int64;
                           Level: Integer; DictSize: UInt32 = 0): Integer;

{ DstLen must be the exact uncompressed size. }
function LzmaBlockDecompress(Src: Pointer; SrcLen: Int64;
                             Dst: Pointer; DstLen: Int64): Boolean;

{ ══════════════════════════════════════════════════════════════════════════
  3.  Stream classes
  ══════════════════════════════════════════════════════════════════════════ }

type
  { Helper used by the single-threaded compression streams: the caller's
    Write calls feed a ring buffer that an encoder thread pulls from. }
  TLzPipeEncodeFunc = function(Reader: TLzInputReader): SRes of object;

  TLzEncPipe = class
  private
    FEncode    : TLzPipeEncodeFunc;
    FBuf       : PByte;
    FBufSize   : SizeT;
    FHead      : SizeT;
    FTail      : SizeT;
    FCount     : SizeT;
    FLock      : TCriticalSection;
    FCanRead   : TEvent;
    FCanWrite  : TEvent;
    FWriterDone: Boolean;
    FEncDone   : Boolean;
    FThread    : TThread;
    FRes       : SRes;
    FErrMsg    : string;
    procedure RunEncoder;
    procedure RaiseError;
  public
    constructor Create(AEncode: TLzPipeEncodeFunc; ABufSize: SizeT = LZMA_PIPE_SIZE);
    destructor  Destroy; override;
    function    Pull(Dst: PByte; Want: SizeT): SizeT;   // encoder thread
    procedure   Push(Src: PByte; Len: SizeT);           // caller thread
    procedure   Finish;                                 // raises on error
  end;

  { ── TXZCompressStream ─────────────────────────────────────────────────
    Write-only.  Writes a complete .xz stream to AOutput; call Finish (or
    Free) at the end.  Threads > 1 compresses blocks in parallel. }
  TXZCompressStream = class(TStream)
  private
    FOutput     : TStream;
    FOwnsOutput : Boolean;
    FFinished   : Boolean;
    FEnc        : TXzEncoder;
    FOut        : TLzStreamOut;
    FPipe       : TLzEncPipe;
    FTotalIn    : Int64;
    function    PipeEncode(Reader: TLzInputReader): SRes;
  public
    constructor Create(AOutput      : TStream;
                       ALevel       : Integer = 6;
                       AThreads     : Integer = 1;
                       ACheckId     : Integer = XZ_CHECK_CRC32;
                       AExpectedSize: Int64   = 0;
                       AOwnsOutput  : Boolean = False;
                       ADictSize    : UInt32  = 0);
    destructor  Destroy; override;
    procedure   Finish;
    function    Write(const Buffer; Count: Longint): Longint; override;
    function    Read (var   Buffer; Count: Longint): Longint; override;
    function    Seek (const Offset: Int64; Origin: TSeekOrigin): Int64; override;
  end;

  { ── TXZDecompressStream ───────────────────────────────────────────────
    Read-only, single-threaded, bounded memory.  Handles concatenated
    streams, padding, every filter and check type.  After the end of the
    xz data the input is positioned right behind it (if it can seek). }
  TXZDecompressStream = class(TStream)
  private
    FInput    : TStream;
    FOwnsInput: Boolean;
    FDec      : TXzDecoder;
    FPos      : Int64;
  public
    constructor Create(AInput: TStream; AOwnsInput: Boolean = False;
                       ASingleStream: Boolean = True);
    destructor  Destroy; override;
    function    Read (var Buffer; Count: Longint): Longint; override;
    function    Write(const Buffer; Count: Longint): Longint; override;
    function    Seek (const Offset: Int64; Origin: TSeekOrigin): Int64; override;
    property    Decoder: TXzDecoder read FDec;
  end;

  { ── TXZDecompressMTStream ─────────────────────────────────────────────
    Read-only, parallel decoding.  AThreads <= 0 = number of CPUs,
    AMemLimit <= 0 = default budget. }
  TXZDecompressMTStream = class(TStream)
  private
    FInput    : TStream;
    FOwnsInput: Boolean;
    FDec      : TLzmaMtDecoder;
    FPos      : Int64;
  public
    constructor Create(AInput: TStream; AOwnsInput: Boolean = False;
                       AThreads: Integer = 0; AMemLimit: Int64 = 0;
                       ASingleStream: Boolean = True);
    destructor  Destroy; override;
    function    Read (var Buffer; Count: Longint): Longint; override;
    function    Write(const Buffer; Count: Longint): Longint; override;
    function    Seek (const Offset: Int64; Origin: TSeekOrigin): Int64; override;
    property    Decoder: TLzmaMtDecoder read FDec;
  end;

  { ── TLzmaCompressStream ──────────────────────────────────────────────
    Write-only, raw LZMA1 with end marker.  Writes 5 props bytes first
    unless AWriteProps = False. }
  TLzmaCompressStream = class(TStream)
  private
    FOutput     : TStream;
    FOwnsOutput : Boolean;
    FFinished   : Boolean;
    FEnc        : TLzmaEncoder;
    FOut        : TLzStreamOut;
    FPipe       : TLzEncPipe;
    FTotalIn    : Int64;
    function    PipeEncode(Reader: TLzInputReader): SRes;
  public
    constructor Create(AOutput      : TStream;
                       ALevel       : Integer = 6;
                       AExpectedSize: Int64   = 0;
                       ADictSize    : UInt32  = 0;
                       AWriteProps  : Boolean = True;
                       AOwnsOutput  : Boolean = False);
    destructor  Destroy; override;
    procedure   Finish;
    function    Write(const Buffer; Count: Longint): Longint; override;
    function    Read (var   Buffer; Count: Longint): Longint; override;
    function    Seek (const Offset: Int64; Origin: TSeekOrigin): Int64; override;
  end;

  { ── TLzmaDecompressStream ────────────────────────────────────────────
    Raw LZMA1 (5 props bytes + data).  The data must have an end marker
    (as TLzmaCompressStream / LzmaCompressStreamed write), unless
    AUnpackSize is given. }
  TLzmaDecompressStream = class(TStream)
  private
    FInput     : TStream;
    FOwnsInput : Boolean;
    FDec       : TLzmaDec;
    FDone      : Boolean;
    FInBuf     : PByte;
    FInBufSize : Integer;
    FInFilled  : Integer;
    FInPos     : Integer;
    FEOF       : Boolean;
    FPos       : Int64;
    FUnpackSize: Int64;
    procedure EnsureInput;
    procedure GiveBackInput;
  public
    constructor Create(AInput: TStream; AOwnsInput: Boolean = False;
                       AReadProps: Boolean = True; AUnpackSize: Int64 = -1);
    destructor  Destroy; override;
    function    Read (var Buffer; Count: Longint): Longint; override;
    function    Write(const Buffer; Count: Longint): Longint; override;
    function    Seek (const Offset: Int64; Origin: TSeekOrigin): Int64; override;
  end;

  { ── TLzma2CompressStream ─────────────────────────────────────────────
    Write-only, raw LZMA2 (1 props byte unless AWriteProps = False).
    AThreads > 1 = block-parallel. }
  TLzma2CompressStream = class(TStream)
  private
    FOutput     : TStream;
    FOwnsOutput : Boolean;
    FFinished   : Boolean;
    FEnc        : TLzma2Encoder;
    FOut        : TLzStreamOut;
    FPipe       : TLzEncPipe;
    FTotalIn    : Int64;
    function    PipeEncode(Reader: TLzInputReader): SRes;
  public
    constructor Create(AOutput      : TStream;
                       ALevel       : Integer = 6;
                       AThreads     : Integer = 1;
                       AExpectedSize: Int64   = 0;
                       ADictSize    : UInt32  = 0;
                       AWriteProps  : Boolean = True;
                       AOwnsOutput  : Boolean = False);
    destructor  Destroy; override;
    procedure   Finish;
    function    Write(const Buffer; Count: Longint): Longint; override;
    function    Read (var   Buffer; Count: Longint): Longint; override;
    function    Seek (const Offset: Int64; Origin: TSeekOrigin): Int64; override;
  end;

  { ── TLzma2DecompressStream ───────────────────────────────────────────
    Raw LZMA2 (1 props byte + chunks).  AThreads > 1 (or 0 = CPU count)
    decodes in parallel; this only helps when the stream has dictionary
    resets, as multithreaded TLzma2CompressStream output has. }
  TLzma2DecompressStream = class(TStream)
  private
    FInput     : TStream;
    FOwnsInput : Boolean;
    FDec       : TLzma2Dec;
    FMt        : TLzmaMtDecoder;
    FDone      : Boolean;
    FInBuf     : PByte;
    FInBufSize : Integer;
    FInFilled  : Integer;
    FInPos     : Integer;
    FEOF       : Boolean;
    FPos       : Int64;
    procedure EnsureInput;
    procedure GiveBackInput;
  public
    constructor Create(AInput: TStream; AOwnsInput: Boolean = False;
                       AThreads: Integer = 1; AMemLimit: Int64 = 0);
    destructor  Destroy; override;
    function    Read (var Buffer; Count: Longint): Longint; override;
    function    Write(const Buffer; Count: Longint): Longint; override;
    function    Seek (const Offset: Int64; Origin: TSeekOrigin): Int64; override;
  end;

{ ══════════════════════════════════════════════════════════════════════════
  4.  Convenience one-liners
  ══════════════════════════════════════════════════════════════════════════ }

procedure XZCompress(Input, Output: TStream; InSize: Int64 = 0;
                     Level: Integer = 6; Threads: Integer = 6;
                     CheckId: Integer = XZ_CHECK_CRC32;
                     DictSize: UInt32 = 0);
procedure XZDecompress(Input, Output: TStream);
procedure XZDecompressMT(Input, Output: TStream; Threads: Integer = 0);
procedure XZCompressStreamed(Input, Output: TStream; InSize: Int64 = 0;
                             Level: Integer = 6; Threads: Integer = 6;
                             CheckId: Integer = XZ_CHECK_CRC32;
                             DictSize: UInt32 = 0);

{ Raw LZMA2, stream-to-stream, MT-capable, bounded RAM.
  Writes 1 props byte first, then the raw LZMA2 chunk stream. }
procedure Lzma2CompressStreamed(Input, Output: TStream; InSize: Int64 = 0;
                                Level: Integer = 6; Threads: Integer = 6;
                                DictSize: UInt32 = 0);
procedure Lzma2Decompress(Input, Output: TStream; Threads: Integer = 1);

{ Raw LZMA1 with end marker. }
procedure LzmaCompressStreamed(Input, Output: TStream; InSize: Int64 = 0;
                               Level: Integer = 6; DictSize: UInt32 = 0;
                               WriteProps: Boolean = True);
procedure LzmaDecompress(Input, Output: TStream);

implementation

{ ══════════════════════════════════════════════════════════════════════════
  Helpers
  ══════════════════════════════════════════════════════════════════════════ }

const
  LZMA_DEC_INBUF = 256 * 1024;
  COPY_BUF_SIZE  = 1 shl 20;

{ Copies Src to Dst until Src.Read returns 0 (no Size / Seek needed) }
procedure PumpStream(Src, Dst: TStream);
var
  Buf: TBytes;
  N: Integer;
begin
  SetLength(Buf, COPY_BUF_SIZE);
  repeat
    N := Src.Read(Buf[0], COPY_BUF_SIZE);
    if N > 0 then
      Dst.WriteBuffer(Buf[0], N);
  until N <= 0;
end;

function NotSupported(const AClass: string): Exception;
begin
  Result := EStreamError.Create(AClass + ': operation not supported');
end;

{ Seek for forward-only streams: only reports the position, or accepts a
  "seek" to where the stream already is. }
function ForwardOnlySeek(AStream: TStream; Pos: Int64; const Offset: Int64;
  Origin: TSeekOrigin): Int64;
begin
  if ((Origin = soCurrent) and (Offset = 0)) or
     ((Origin = soBeginning) and (Offset = Pos)) then
    Result := Pos
  else
    raise NotSupported(AStream.ClassName + '.Seek');
end;

type
  { reads an input TStream for the encoders, with console progress like the
    old DirectInRead callback }
  TStreamReader_ = class
  public
    Stream: TStream;
    Total : Int64;
    Done  : Int64;
    function Read(Buf: PByte; Size: SizeT): SizeT;
  end;

function TStreamReader_.Read(Buf: PByte; Size: SizeT): SizeT;
var
  Got: Integer;
begin
  if Size > SizeT(High(Integer)) then
    Size := SizeT(High(Integer));
  Got := Stream.Read(Buf^, Integer(Size));
  if Got < 0 then Got := 0;
  Inc(Done, Got);
  if IsConsole and (Total > 0) then
    ShowProgress(Done, Total);
  Result := SizeT(Got);
end;

{ ══════════════════════════════════════════════════════════════════════════
  Props
  ══════════════════════════════════════════════════════════════════════════ }

procedure LzmaEncProps_Init(var p: CLzmaEncProps);
begin
  p.Init;
end;

procedure Lzma2EncProps_Init(var p: CLzma2EncProps);
begin
  p.Init;
end;

procedure XzFilterProps_Init(var p: CXzFilterProps);
begin
  p.Init;
end;

procedure XzProps_Init(var p: CXzProps);
begin
  p.Init;
end;

function BuildXzProps(Level, Threads, CheckId: Integer; DictSize: UInt32): CXzProps;
begin
  Result.Init;
  Result.CheckId := CheckId;
  Result.Lzma2Props.LzmaProps.Level := Level;
  if DictSize <> 0 then
    Result.Lzma2Props.LzmaProps.DictSize := DictSize;
  if Threads <= 1 then
    Result.BlockSize := XZ_PROPS_BLOCK_SIZE_SOLID
  else
  begin
    Result.BlockSize := XZ_PROPS_BLOCK_SIZE_AUTO;
    Result.NumBlockThreads_Max := Threads;
    Result.NumTotalThreads     := Threads;
    Result.Lzma2Props.NumBlockThreads_Max := Threads;
    Result.Lzma2Props.NumTotalThreads     := Threads;
  end;
end;

function MakeLzmaProps(Level: Integer; DictSize: UInt32): CLzmaEncProps;
begin
  Result.Init;
  Result.Level := Level;
  if DictSize <> 0 then
    Result.DictSize := DictSize;
end;

{ ══════════════════════════════════════════════════════════════════════════
  Buffer API
  ══════════════════════════════════════════════════════════════════════════ }

function LzmaEncode(dest: PByte; var destLen: SizeT; src: PByte; srcLen: SizeT;
  const props: CLzmaEncProps; propsEncoded: PByte; var propsSize: SizeT;
  writeEndMark: Integer; progress: Pointer; alloc, allocBig: ISzAlloc): SRes;
begin
  try
    Result := LzmaEncoder.LzmaEncode(dest, destLen, src, srcLen, props,
      propsEncoded, propsSize, writeEndMark <> 0);
  except
    on E: ELzmaError do Result := E.Code;
    on E: EOutOfMemory do Result := SZ_ERROR_MEM;
  end;
end;

function LzmaDecode(dest: PByte; var destLen: SizeT; src: PByte; var srcLen: SizeT;
  propData: PByte; propSize: Cardinal; finishMode: Integer;
  var status: ELzmaStatus; alloc: ISzAlloc): SRes;
var
  St: TLzmaStatus;
  Fm: TLzmaFinishMode;
begin
  if finishMode = LZMA_FINISH_END then Fm := lfEnd else Fm := lfAny;
  St := lsNotSpecified;
  try
    Result := LzmaDecoder.LzmaDecode(dest, destLen, src, srcLen, propData,
      propSize, Fm, St);
  except
    on E: ELzmaError do Result := E.Code;
    on E: EOutOfMemory do Result := SZ_ERROR_MEM;
  end;
  status := Ord(St);
end;

function LzmaCompressBuf(const Src; SrcLen: NativeUInt; var Dest; var DestLen: NativeUInt;
  var PropsOut: TBytes; Level: Integer; DictSize: UInt32): Boolean;
var
  Props    : CLzmaEncProps;
  PropsSize: SizeT;
  OutLen   : SizeT;
begin
  Props := MakeLzmaProps(Level, DictSize);
  Props.ReduceSize := SrcLen;
  SetLength(PropsOut, LZMA_PROPS_SIZE);
  PropsSize := LZMA_PROPS_SIZE;
  OutLen    := SizeT(DestLen);
  Result := LzmaEncode(@Dest, OutLen, @Src, SizeT(SrcLen), Props, @PropsOut[0],
    PropsSize, 0, nil, nil, nil) = SZ_OK;
  DestLen := NativeUInt(OutLen);
end;

function LzmaDecompressBuf(const Src; SrcLen: NativeUInt; var Dest; var DestLen: NativeUInt;
  const Props: TBytes): Boolean;
var
  OutLen, InLen: SizeT;
  Status: ELzmaStatus;
begin
  if Length(Props) < LZMA_PROPS_SIZE then
    raise ELzmaError.CreateMsg(SZ_ERROR_PARAM, 'LZMA: props blob too short');
  OutLen := SizeT(DestLen);
  InLen  := SizeT(SrcLen);
  Result := LzmaDecode(@Dest, OutLen, @Src, InLen, @Props[0], LZMA_PROPS_SIZE,
    LZMA_FINISH_END, Status, nil) = SZ_OK;
  DestLen := NativeUInt(OutLen);
end;

function LzmaBlockCompress(Src: Pointer; SrcLen: Int64; Dst: Pointer; DstCapacity: Int64;
  Level: Integer; DictSize: UInt32): Integer;
var
  Props    : CLzmaEncProps;
  PropsSize: SizeT;
  OutLen   : SizeT;
  P        : PByte;
begin
  Result := 0;
  if DstCapacity <= LZMA_PROPS_SIZE then Exit;
  Props := MakeLzmaProps(Level, DictSize);
  Props.ReduceSize := SrcLen;
  P := PByte(Dst);
  PropsSize := LZMA_PROPS_SIZE;
  OutLen    := SizeT(DstCapacity - LZMA_PROPS_SIZE);
  if LzmaEncode(P + LZMA_PROPS_SIZE, OutLen, PByte(Src), SizeT(SrcLen), Props, P,
       PropsSize, 0, nil, nil, nil) = SZ_OK then
    Result := Integer(OutLen) + LZMA_PROPS_SIZE;
end;

function LzmaBlockDecompress(Src: Pointer; SrcLen: Int64; Dst: Pointer; DstLen: Int64): Boolean;
var
  OutLen, InLen: SizeT;
  Status: ELzmaStatus;
  P: PByte;
begin
  Result := False;
  if SrcLen <= LZMA_PROPS_SIZE then Exit;
  P      := PByte(Src);
  OutLen := SizeT(DstLen);
  InLen  := SizeT(SrcLen - LZMA_PROPS_SIZE);
  Result := (LzmaDecode(PByte(Dst), OutLen, P + LZMA_PROPS_SIZE, InLen, P,
    LZMA_PROPS_SIZE, LZMA_FINISH_END, Status, nil) = SZ_OK) and
    (OutLen = SizeT(DstLen));
end;

{ ══════════════════════════════════════════════════════════════════════════
  TLzEncPipe
  ══════════════════════════════════════════════════════════════════════════ }

type
  TLzEncPipeThread = class(TThread)
  private
    FOwner: TLzEncPipe;
  protected
    procedure Execute; override;
  public
    constructor Create(AOwner: TLzEncPipe);
  end;

constructor TLzEncPipeThread.Create(AOwner: TLzEncPipe);
begin
  FOwner := AOwner;
  FreeOnTerminate := False;
  inherited Create(False);
end;

procedure TLzEncPipeThread.Execute;
begin
  FOwner.RunEncoder;
end;

constructor TLzEncPipe.Create(AEncode: TLzPipeEncodeFunc; ABufSize: SizeT);
begin
  inherited Create;
  FEncode := AEncode;
  FBufSize := ABufSize;
  GetMem(FBuf, FBufSize);
  FLock := TCriticalSection.Create;
  FCanRead := TEvent.Create(nil, True, False, '');
  FCanWrite := TEvent.Create(nil, True, True, '');
  FRes := SZ_OK;
  { the thread starts lazily on the first Push / Finish }
end;

destructor TLzEncPipe.Destroy;
begin
  if FThread <> nil then
  begin
    FLock.Enter;
    FWriterDone := True;
    FLock.Leave;
    FCanRead.SetEvent;
    FThread.WaitFor;
    FThread.Free;
  end;
  FCanRead.Free;
  FCanWrite.Free;
  FLock.Free;
  FreeMem(FBuf);
  inherited;
end;

procedure TLzEncPipe.RunEncoder;
var
  Res: SRes;
  Msg: string;
begin
  Msg := '';
  try
    Res := FEncode(Pull);
  except
    on E: ELzmaError do
    begin
      Res := E.Code;
      Msg := E.Message;
    end;
    on E: EOutOfMemory do
    begin
      Res := SZ_ERROR_MEM;
      Msg := E.Message;
    end;
    on E: Exception do
    begin
      Res := SZ_ERROR_WRITE;
      Msg := E.ClassName + ': ' + E.Message;
    end;
  end;
  FLock.Enter;
  FRes := Res;
  FErrMsg := Msg;
  FEncDone := True;
  FLock.Leave;
  FCanWrite.SetEvent;
end;

function TLzEncPipe.Pull(Dst: PByte; Want: SizeT): SizeT;
var
  First: SizeT;
begin
  Result := 0;
  if Want = 0 then
    Exit;
  while True do
  begin
    FLock.Enter;
    try
      if FCount > 0 then
      begin
        Result := FCount;
        if Result > Want then Result := Want;
        First := FBufSize - FTail;
        if First > Result then First := Result;
        Move(FBuf[FTail], Dst^, First);
        if Result > First then
          Move(FBuf^, Dst[First], Result - First);
        FTail := (FTail + Result) mod FBufSize;
        Dec(FCount, Result);
        FCanWrite.SetEvent;
        Exit;
      end;
      if FWriterDone then
        Exit;                      // end of data
      FCanRead.ResetEvent;
    finally
      FLock.Leave;
    end;
    FCanRead.WaitFor(200);
  end;
end;

procedure TLzEncPipe.RaiseError;
begin
  if FErrMsg <> '' then
    raise ELzmaError.CreateMsg(FRes, FErrMsg)
  else
    raise ELzmaError.CreateCode(FRes, 'encoder');
end;

procedure TLzEncPipe.Push(Src: PByte; Len: SizeT);
var
  N, First: SizeT;
begin
  if FThread = nil then
    FThread := TLzEncPipeThread.Create(Self);
  while Len > 0 do
  begin
    FLock.Enter;
    try
      if FEncDone then
      begin
        if FRes = SZ_OK then
          FRes := SZ_ERROR_FAIL;
        RaiseError;
      end;
      N := FBufSize - FCount;
      if N > 0 then
      begin
        if N > Len then N := Len;
        First := FBufSize - FHead;
        if First > N then First := N;
        Move(Src^, FBuf[FHead], First);
        if N > First then
          Move(Src[First], FBuf^, N - First);
        FHead := (FHead + N) mod FBufSize;
        Inc(FCount, N);
        Inc(Src, N);
        Dec(Len, N);
        FCanRead.SetEvent;
        Continue;
      end;
      FCanWrite.ResetEvent;
    finally
      FLock.Leave;
    end;
    FCanWrite.WaitFor(200);
  end;
end;

procedure TLzEncPipe.Finish;
begin
  if FThread = nil then
    FThread := TLzEncPipeThread.Create(Self);
  FLock.Enter;
  FWriterDone := True;
  FLock.Leave;
  FCanRead.SetEvent;
  FThread.WaitFor;
  FreeAndNil(FThread);
  if FRes <> SZ_OK then
    RaiseError;
end;

{ ══════════════════════════════════════════════════════════════════════════
  TXZCompressStream
  ══════════════════════════════════════════════════════════════════════════ }

constructor TXZCompressStream.Create(AOutput: TStream; ALevel, AThreads, ACheckId: Integer;
  AExpectedSize: Int64; AOwnsOutput: Boolean; ADictSize: UInt32);
begin
  inherited Create;
  FOutput     := AOutput;
  FOwnsOutput := AOwnsOutput;
  FEnc := TXzEncoder.Create;
  LzmaCheck(FEnc.SetProps(BuildXzProps(ALevel, AThreads, ACheckId, ADictSize)), 'XZ props');
  if AExpectedSize > 0 then
    FEnc.SetDataSize(UInt64(AExpectedSize));
  FOut := TLzStreamOut.Create(FOutput);
  if FEnc.IsMultiThreaded then
    FEnc.BeginStream(FOut)              // workers do the job, no pipe
  else
    FPipe := TLzEncPipe.Create(PipeEncode);
end;

function TXZCompressStream.PipeEncode(Reader: TLzInputReader): SRes;
begin
  Result := FEnc.Encode(FOut, Reader);
end;

procedure TXZCompressStream.Finish;
begin
  if FFinished then Exit;
  FFinished := True;
  if FPipe <> nil then
    FPipe.Finish
  else
    FEnc.EndStream;
end;

destructor TXZCompressStream.Destroy;
begin
  if not FFinished then
    try Finish; except end;
  FPipe.Free;
  FEnc.Free;
  FOut.Free;
  if FOwnsOutput then FOutput.Free;
  inherited;
end;

function TXZCompressStream.Write(const Buffer; Count: Longint): Longint;
begin
  if FFinished then
    raise EStreamError.Create('TXZCompressStream: write after Finish');
  if Count > 0 then
  begin
    if FPipe <> nil then
      FPipe.Push(@Buffer, Count)
    else
      FEnc.Write(@Buffer, Count);
    Inc(FTotalIn, Count);
  end;
  Result := Count;
end;

function TXZCompressStream.Read(var Buffer; Count: Longint): Longint;
begin
  Result := 0;
  raise NotSupported('TXZCompressStream.Read');
end;

function TXZCompressStream.Seek(const Offset: Int64; Origin: TSeekOrigin): Int64;
begin
  Result := ForwardOnlySeek(Self, FTotalIn, Offset, Origin);
end;

{ ══════════════════════════════════════════════════════════════════════════
  TXZDecompressStream
  ══════════════════════════════════════════════════════════════════════════ }

constructor TXZDecompressStream.Create(AInput: TStream; AOwnsInput: Boolean;
  ASingleStream: Boolean);
begin
  inherited Create;
  FInput     := AInput;
  FOwnsInput := AOwnsInput;
  FDec := TXzDecoder.Create(AInput);
  FDec.SingleStream := ASingleStream;   // stop right after our stream's footer
end;

destructor TXZDecompressStream.Destroy;
begin
  FDec.Free;
  if FOwnsInput then FInput.Free;
  inherited;
end;

function TXZDecompressStream.Read(var Buffer; Count: Longint): Longint;
begin
  Result := 0;
  if Count <= 0 then Exit;
  Result := Longint(FDec.Read(@Buffer, Count));
  Inc(FPos, Result);
end;

function TXZDecompressStream.Write(const Buffer; Count: Longint): Longint;
begin
  Result := 0;
  raise NotSupported('TXZDecompressStream.Write');
end;

function TXZDecompressStream.Seek(const Offset: Int64; Origin: TSeekOrigin): Int64;
begin
  Result := ForwardOnlySeek(Self, FPos, Offset, Origin);
end;

{ ══════════════════════════════════════════════════════════════════════════
  TXZDecompressMTStream
  ══════════════════════════════════════════════════════════════════════════ }

constructor TXZDecompressMTStream.Create(AInput: TStream; AOwnsInput: Boolean;
  AThreads: Integer; AMemLimit: Int64; ASingleStream: Boolean);
begin
  inherited Create;
  FInput     := AInput;
  FOwnsInput := AOwnsInput;
  FDec := TLzmaMtDecoder.Create(AInput, mtfXz, AThreads, AMemLimit);
  FDec.SingleStream := ASingleStream;
end;

destructor TXZDecompressMTStream.Destroy;
begin
  FDec.Free;               // stops and joins the worker threads
  if FOwnsInput then FInput.Free;
  inherited;
end;

function TXZDecompressMTStream.Read(var Buffer; Count: Longint): Longint;
begin
  Result := 0;
  if Count <= 0 then Exit;
  Result := Longint(FDec.Read(@Buffer, Count));
  Inc(FPos, Result);
end;

function TXZDecompressMTStream.Write(const Buffer; Count: Longint): Longint;
begin
  Result := 0;
  raise NotSupported('TXZDecompressMTStream.Write');
end;

function TXZDecompressMTStream.Seek(const Offset: Int64; Origin: TSeekOrigin): Int64;
begin
  Result := ForwardOnlySeek(Self, FPos, Offset, Origin);
end;

{ ══════════════════════════════════════════════════════════════════════════
  TLzmaCompressStream
  ══════════════════════════════════════════════════════════════════════════ }

constructor TLzmaCompressStream.Create(AOutput: TStream; ALevel: Integer;
  AExpectedSize: Int64; ADictSize: UInt32; AWriteProps, AOwnsOutput: Boolean);
var
  Props    : CLzmaEncProps;
  PropsBuf : array[0..LZMA_PROPS_SIZE - 1] of Byte;
  PropsSize: SizeT;
begin
  inherited Create;
  FOutput     := AOutput;
  FOwnsOutput := AOwnsOutput;
  Props := MakeLzmaProps(ALevel, ADictSize);
  if AExpectedSize > 0 then Props.ReduceSize := AExpectedSize;
  Props.WriteEndMark := 1;
  FEnc := TLzmaEncoder.Create;
  LzmaCheck(FEnc.SetProps(Props), 'LZMA props');
  if AExpectedSize > 0 then
    FEnc.SetDataSize(UInt64(AExpectedSize));
  if AWriteProps then
  begin
    PropsSize := LZMA_PROPS_SIZE;
    LzmaCheck(FEnc.WriteProperties(@PropsBuf[0], PropsSize), 'LZMA props');
    FOutput.WriteBuffer(PropsBuf[0], LZMA_PROPS_SIZE);
  end;
  FOut := TLzStreamOut.Create(FOutput);
  FPipe := TLzEncPipe.Create(PipeEncode);
end;

function TLzmaCompressStream.PipeEncode(Reader: TLzInputReader): SRes;
begin
  Result := FEnc.Encode(FOut, Reader);
end;

procedure TLzmaCompressStream.Finish;
begin
  if FFinished then Exit;
  FFinished := True;
  FPipe.Finish;
end;

destructor TLzmaCompressStream.Destroy;
begin
  if not FFinished then
    try Finish; except end;
  FPipe.Free;
  FEnc.Free;
  FOut.Free;
  if FOwnsOutput then FOutput.Free;
  inherited;
end;

function TLzmaCompressStream.Write(const Buffer; Count: Longint): Longint;
begin
  if FFinished then
    raise EStreamError.Create('TLzmaCompressStream: write after Finish');
  if Count > 0 then
  begin
    FPipe.Push(@Buffer, Count);
    Inc(FTotalIn, Count);
  end;
  Result := Count;
end;

function TLzmaCompressStream.Read(var Buffer; Count: Longint): Longint;
begin
  Result := 0;
  raise NotSupported('TLzmaCompressStream.Read');
end;

function TLzmaCompressStream.Seek(const Offset: Int64; Origin: TSeekOrigin): Int64;
begin
  Result := ForwardOnlySeek(Self, FTotalIn, Offset, Origin);
end;

{ ══════════════════════════════════════════════════════════════════════════
  TLzmaDecompressStream
  ══════════════════════════════════════════════════════════════════════════ }

constructor TLzmaDecompressStream.Create(AInput: TStream; AOwnsInput: Boolean;
  AReadProps: Boolean; AUnpackSize: Int64);
var
  PropsBuf: array[0..LZMA_PROPS_SIZE - 1] of Byte;
begin
  inherited Create;
  FInput      := AInput;
  FOwnsInput  := AOwnsInput;
  FUnpackSize := AUnpackSize;
  if not AReadProps then
    raise ELzmaError.CreateMsg(SZ_ERROR_PARAM, 'LZMA: props must be supplied');
  GetMem(FInBuf, LZMA_DEC_INBUF);
  FInBufSize := LZMA_DEC_INBUF;
  FDec := TLzmaDec.Create;
  FInput.ReadBuffer(PropsBuf[0], LZMA_PROPS_SIZE);
  LzmaCheck(FDec.Allocate(@PropsBuf[0], LZMA_PROPS_SIZE), 'LZMA');
  FDec.Init;
  if FUnpackSize = 0 then
    FDone := True;
end;

destructor TLzmaDecompressStream.Destroy;
begin
  FDec.Free;
  if FInBuf <> nil then FreeMem(FInBuf);
  if FOwnsInput then FInput.Free;
  inherited;
end;

procedure TLzmaDecompressStream.EnsureInput;
var
  Got: Integer;
begin
  if (FInPos < FInFilled) or FEOF then Exit;
  FInPos := 0;
  FInFilled := 0;
  Got := FInput.Read(FInBuf^, FInBufSize);
  if Got > 0 then
    FInFilled := Got
  else
    FEOF := True;
end;

procedure TLzmaDecompressStream.GiveBackInput;
begin
  if FInFilled > FInPos then
  try
    FInput.Seek(-Int64(FInFilled - FInPos), soCurrent);
    FInPos := FInFilled;
  except
    { not seekable: the bytes after the LZMA data are lost, as before }
  end;
end;

function TLzmaDecompressStream.Read(var Buffer; Count: Longint): Longint;
var
  Dst   : PByte;
  Remain: SizeT;
  OutLen: SizeT;
  InLen : SizeT;
  Status: TLzmaStatus;
  Fm    : TLzmaFinishMode;
begin
  Dst    := @Buffer;
  Result := 0;
  if Count <= 0 then Exit;
  Remain := Count;
  while (Remain > 0) and not FDone do
  begin
    EnsureInput;
    OutLen := Remain;
    Fm := lfAny;
    if (FUnpackSize >= 0) and (Int64(OutLen) >= FUnpackSize - FPos) then
    begin
      OutLen := SizeT(FUnpackSize - FPos);
      Fm := lfEnd;
    end;
    InLen := SizeT(FInFilled - FInPos);
    LzmaCheck(FDec.DecodeToBuf(Dst, OutLen, FInBuf + FInPos, InLen, Fm, Status), 'LZMA');
    Inc(FInPos, Integer(InLen));
    Inc(Dst, OutLen);
    Dec(Remain, OutLen);
    Inc(Result, Integer(OutLen));
    Inc(FPos, OutLen);

    if (Status = lsFinishedWithMark) or
       ((FUnpackSize >= 0) and (FPos = FUnpackSize)) then
    begin
      FDone := True;
      GiveBackInput;
      Break;
    end;
    if (OutLen = 0) and (InLen = 0) and FEOF then
      raise ELzmaError.CreateMsg(SZ_ERROR_INPUT_EOF, 'LZMA: unexpected end of input');
  end;
end;

function TLzmaDecompressStream.Write(const Buffer; Count: Longint): Longint;
begin
  Result := 0;
  raise NotSupported('TLzmaDecompressStream.Write');
end;

function TLzmaDecompressStream.Seek(const Offset: Int64; Origin: TSeekOrigin): Int64;
begin
  Result := ForwardOnlySeek(Self, FPos, Offset, Origin);
end;

{ ══════════════════════════════════════════════════════════════════════════
  TLzma2CompressStream
  ══════════════════════════════════════════════════════════════════════════ }

function MakeLzma2Props(Level, Threads: Integer; ExpectedSize: Int64;
  DictSize: UInt32): CLzma2EncProps;
begin
  Result.Init;
  Result.LzmaProps.Level := Level;
  if DictSize <> 0 then Result.LzmaProps.DictSize := DictSize;
  if ExpectedSize > 0 then Result.LzmaProps.ReduceSize := ExpectedSize;
  if Threads > 1 then
  begin
    Result.NumBlockThreads_Max := Threads;
    Result.NumTotalThreads     := Threads;
    Result.BlockSize           := LZMA2_ENC_PROPS_BLOCK_SIZE_AUTO;
  end
  else
    Result.BlockSize := LZMA2_ENC_PROPS_BLOCK_SIZE_SOLID;
end;

constructor TLzma2CompressStream.Create(AOutput: TStream; ALevel, AThreads: Integer;
  AExpectedSize: Int64; ADictSize: UInt32; AWriteProps, AOwnsOutput: Boolean);
var
  PropByte: Byte;
begin
  inherited Create;
  FOutput     := AOutput;
  FOwnsOutput := AOwnsOutput;
  FEnc := TLzma2Encoder.Create;
  LzmaCheck(FEnc.SetProps(MakeLzma2Props(ALevel, AThreads, AExpectedSize, ADictSize)),
    'LZMA2 props');
  if AExpectedSize > 0 then
    FEnc.SetDataSize(UInt64(AExpectedSize));
  if AWriteProps then
  begin
    PropByte := FEnc.WriteProperties;
    FOutput.WriteBuffer(PropByte, 1);
  end;
  FOut := TLzStreamOut.Create(FOutput);
  if FEnc.IsMultiThreaded then
    FEnc.BeginStream(FOut)
  else
    FPipe := TLzEncPipe.Create(PipeEncode);
end;

function TLzma2CompressStream.PipeEncode(Reader: TLzInputReader): SRes;
begin
  Result := FEnc.Encode(FOut, Reader);
end;

procedure TLzma2CompressStream.Finish;
begin
  if FFinished then Exit;
  FFinished := True;
  if FPipe <> nil then
    FPipe.Finish
  else
    FEnc.EndStream;
end;

destructor TLzma2CompressStream.Destroy;
begin
  if not FFinished then
    try Finish; except end;
  FPipe.Free;
  FEnc.Free;
  FOut.Free;
  if FOwnsOutput then FOutput.Free;
  inherited;
end;

function TLzma2CompressStream.Write(const Buffer; Count: Longint): Longint;
begin
  if FFinished then
    raise EStreamError.Create('TLzma2CompressStream: write after Finish');
  if Count > 0 then
  begin
    if FPipe <> nil then
      FPipe.Push(@Buffer, Count)
    else
      FEnc.Write(@Buffer, Count);
    Inc(FTotalIn, Count);
  end;
  Result := Count;
end;

function TLzma2CompressStream.Read(var Buffer; Count: Longint): Longint;
begin
  Result := 0;
  raise NotSupported('TLzma2CompressStream.Read');
end;

function TLzma2CompressStream.Seek(const Offset: Int64; Origin: TSeekOrigin): Int64;
begin
  Result := ForwardOnlySeek(Self, FTotalIn, Offset, Origin);
end;

{ ══════════════════════════════════════════════════════════════════════════
  TLzma2DecompressStream
  ══════════════════════════════════════════════════════════════════════════ }

constructor TLzma2DecompressStream.Create(AInput: TStream; AOwnsInput: Boolean;
  AThreads: Integer; AMemLimit: Int64);
var
  PropByte: Byte;
begin
  inherited Create;
  FInput     := AInput;
  FOwnsInput := AOwnsInput;
  FInput.ReadBuffer(PropByte, 1);
  if PropByte > 40 then
    raise ELzmaError.CreateMsg(SZ_ERROR_UNSUPPORTED, 'LZMA2: bad dictionary property');
  if AThreads <> 1 then
    FMt := TLzmaMtDecoder.Create(AInput, mtfLzma2, AThreads, AMemLimit, PropByte)
  else
  begin
    GetMem(FInBuf, LZMA_DEC_INBUF);
    FInBufSize := LZMA_DEC_INBUF;
    FDec := TLzma2Dec.Create;
    LzmaCheck(FDec.Allocate(PropByte), 'LZMA2');
    FDec.Init;
  end;
end;

destructor TLzma2DecompressStream.Destroy;
begin
  FMt.Free;
  FDec.Free;
  if FInBuf <> nil then FreeMem(FInBuf);
  if FOwnsInput then FInput.Free;
  inherited;
end;

procedure TLzma2DecompressStream.EnsureInput;
var
  Got: Integer;
begin
  if (FInPos < FInFilled) or FEOF then Exit;
  FInPos := 0;
  FInFilled := 0;
  Got := FInput.Read(FInBuf^, FInBufSize);
  if Got > 0 then
    FInFilled := Got
  else
    FEOF := True;
end;

procedure TLzma2DecompressStream.GiveBackInput;
begin
  if FInFilled > FInPos then
  try
    FInput.Seek(-Int64(FInFilled - FInPos), soCurrent);
    FInPos := FInFilled;
  except
  end;
end;

function TLzma2DecompressStream.Read(var Buffer; Count: Longint): Longint;
var
  Dst   : PByte;
  Remain: SizeT;
  OutLen: SizeT;
  InLen : SizeT;
  Status: TLzmaStatus;
begin
  Result := 0;
  if Count <= 0 then Exit;
  if FMt <> nil then
  begin
    Result := Longint(FMt.Read(@Buffer, Count));
    Inc(FPos, Result);
    Exit;
  end;
  Dst    := @Buffer;
  Remain := Count;
  while (Remain > 0) and not FDone do
  begin
    EnsureInput;
    OutLen := Remain;
    InLen  := SizeT(FInFilled - FInPos);
    LzmaCheck(FDec.DecodeToBuf(Dst, OutLen, FInBuf + FInPos, InLen, lfAny, Status), 'LZMA2');
    Inc(FInPos, Integer(InLen));
    Inc(Dst, OutLen);
    Dec(Remain, OutLen);
    Inc(Result, Integer(OutLen));
    Inc(FPos, OutLen);
    if Status = lsFinishedWithMark then
    begin
      FDone := True;
      GiveBackInput;
      Break;
    end;
    if (OutLen = 0) and (InLen = 0) and FEOF then
      raise ELzmaError.CreateMsg(SZ_ERROR_INPUT_EOF, 'LZMA2: unexpected end of input');
  end;
end;

function TLzma2DecompressStream.Write(const Buffer; Count: Longint): Longint;
begin
  Result := 0;
  raise NotSupported('TLzma2DecompressStream.Write');
end;

function TLzma2DecompressStream.Seek(const Offset: Int64; Origin: TSeekOrigin): Int64;
begin
  Result := ForwardOnlySeek(Self, FPos, Offset, Origin);
end;

{ ══════════════════════════════════════════════════════════════════════════
  Convenience wrappers
  ══════════════════════════════════════════════════════════════════════════ }

procedure XZCompress(Input, Output: TStream; InSize: Int64;
                     Level, Threads, CheckId: Integer; DictSize: UInt32);
var
  S: TXZCompressStream;
begin
  S := TXZCompressStream.Create(Output, Level, Threads, CheckId, InSize, False, DictSize);
  try
    if IsConsole then
      CopyStreamPR(Input, S, InSize, ShowProgress)
    else
      CopyStream(Input, S);
    S.Finish;
  finally
    S.Free;
  end;
end;

procedure XZDecompress(Input, Output: TStream);
var
  S: TXZDecompressStream;
begin
  S := TXZDecompressStream.Create(Input);
  try
    PumpStream(S, Output);
  finally
    S.Free;
  end;
end;

procedure XZDecompressMT(Input, Output: TStream; Threads: Integer);
var
  S: TXZDecompressMTStream;
begin
  S := TXZDecompressMTStream.Create(Input, False, Threads);
  try
    PumpStream(S, Output);
  finally
    S.Free;
  end;
end;

procedure XZCompressStreamed(Input, Output: TStream; InSize: Int64;
                             Level, Threads, CheckId: Integer; DictSize: UInt32);
var
  Enc: TXzEncoder;
  Rd : TStreamReader_;
  Wr : TLzStreamOut;
begin
  Enc := TXzEncoder.Create;
  Rd := TStreamReader_.Create;
  Wr := TLzStreamOut.Create(Output);
  try
    Rd.Stream := Input;
    Rd.Total := InSize;
    LzmaCheck(Enc.SetProps(BuildXzProps(Level, Threads, CheckId, DictSize)), 'XZ props');
    if InSize > 0 then
      Enc.SetDataSize(UInt64(InSize));
    LzmaCheck(Enc.Encode(Wr, Rd.Read), 'XZ');
  finally
    Wr.Free;
    Rd.Free;
    Enc.Free;
  end;
end;

procedure Lzma2CompressStreamed(Input, Output: TStream; InSize: Int64;
                                Level, Threads: Integer; DictSize: UInt32);
var
  Enc: TLzma2Encoder;
  Rd : TStreamReader_;
  Wr : TLzStreamOut;
  PropByte: Byte;
begin
  Enc := TLzma2Encoder.Create;
  Rd := TStreamReader_.Create;
  Wr := TLzStreamOut.Create(Output);
  try
    Rd.Stream := Input;
    Rd.Total := InSize;
    LzmaCheck(Enc.SetProps(MakeLzma2Props(Level, Threads, InSize, DictSize)), 'LZMA2 props');
    if InSize > 0 then
      Enc.SetDataSize(UInt64(InSize));
    PropByte := Enc.WriteProperties;
    Output.WriteBuffer(PropByte, 1);
    LzmaCheck(Enc.Encode(Wr, Rd.Read), 'LZMA2');
  finally
    Wr.Free;
    Rd.Free;
    Enc.Free;
  end;
end;

procedure Lzma2Decompress(Input, Output: TStream; Threads: Integer);
var
  S: TLzma2DecompressStream;
begin
  S := TLzma2DecompressStream.Create(Input, False, Threads);
  try
    PumpStream(S, Output);
  finally
    S.Free;
  end;
end;

procedure LzmaCompressStreamed(Input, Output: TStream; InSize: Int64;
                               Level: Integer; DictSize: UInt32; WriteProps: Boolean);
var
  Enc: TLzmaEncoder;
  Rd : TStreamReader_;
  Wr : TLzStreamOut;
  Props: CLzmaEncProps;
  PropsBuf: array[0..LZMA_PROPS_SIZE - 1] of Byte;
  PropsSize: SizeT;
begin
  Enc := TLzmaEncoder.Create;
  Rd := TStreamReader_.Create;
  Wr := TLzStreamOut.Create(Output);
  try
    Rd.Stream := Input;
    Rd.Total := InSize;
    Props := MakeLzmaProps(Level, DictSize);
    if InSize > 0 then Props.ReduceSize := InSize;
    Props.WriteEndMark := 1;
    LzmaCheck(Enc.SetProps(Props), 'LZMA props');
    if InSize > 0 then
      Enc.SetDataSize(UInt64(InSize));
    if WriteProps then
    begin
      PropsSize := LZMA_PROPS_SIZE;
      LzmaCheck(Enc.WriteProperties(@PropsBuf[0], PropsSize), 'LZMA props');
      Output.WriteBuffer(PropsBuf[0], LZMA_PROPS_SIZE);
    end;
    LzmaCheck(Enc.Encode(Wr, Rd.Read), 'LZMA');
  finally
    Wr.Free;
    Rd.Free;
    Enc.Free;
  end;
end;

procedure LzmaDecompress(Input, Output: TStream);
var
  S: TLzmaDecompressStream;
begin
  S := TLzmaDecompressStream.Create(Input);
  try
    PumpStream(S, Output);
  finally
    S.Free;
  end;
end;

end.
