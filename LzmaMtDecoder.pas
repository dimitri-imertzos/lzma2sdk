unit LzmaMtDecoder;

{ Native multithreaded decoder for xz and raw LZMA2 streams.

  Why the SDK's XzDecMt "did not work": it only goes parallel when every xz
  block header stores BOTH the packed and the unpacked size, and only while
  blockUnpackSize * 2 * threads <= memUseMax.  Files from xz-utils without
  -T, or with big blocks, silently fall back to one thread.

  This engine:
  * splits xz input at block boundaries.  If a block header has no packed
    size, the parser walks the LZMA2 chunk headers (cheap, no decoding) to
    find where the block ends, so any multi-block xz file decodes in parallel.
  * splits raw LZMA2 input at dictionary-reset chunks (what Lzma2Enc emits
    at every block start when compressing with more than one thread).
  * streams: a block is decoded while its input is still arriving, and the
    oldest block is handed to the reader as soon as pieces are ready, so a
    single huge block (solid stream) works with bounded memory, just without
    parallelism.
  * bounds memory: compressed input in flight is limited, and blocks that
    are not yet at the front of the queue may buffer at most
    MemLimit / Threads bytes of output before they pause.

  Threads: 1 parser (reads the TStream), N workers, and the caller's thread
  which pulls decoded data with Read(). }

{$IFDEF FPC}{$MODE DELPHI}{$ENDIF}
{$Q-}{$R-}
{$POINTERMATH ON}

interface

uses
  SysUtils, Classes, SyncObjs, LzmaTypes, LzmaDecoder, LzmaChecks, XzDecoder;

type
  TLzmaMtFormat = (mtfXz, mtfLzma2);

  TLzmaMtDecoder = class;

  TMtSlice = class
    Data: TBytes;
    Ofs : Integer;
    Len : Integer;
    Next: TMtSlice;
  end;

  TMtPiece = class
    Data: TBytes;
    Len : Integer;
    Next: TMtPiece;
  end;

  TMtJobKind = (jkData, jkIndex, jkEnd, jkError);

  TMtJob = class
    Kind      : TMtJobKind;
    Next      : TMtJob;
    { input }
    InFirst   : TMtSlice;
    InLast    : TMtSlice;
    InFinished: Boolean;
    { what to decode }
    Header    : TXzBlockHeader;   // xz
    CheckType : Cardinal;         // xz
    Lzma2Prop : Byte;             // raw LZMA2
    Expected  : Int64;            // unpacked size from the header, or -1
    ParsedUnpack: Int64;          // unpacked size found by the parser (set
                                  // with InFinished), or -1
    { output }
    OutFirst  : TMtPiece;
    OutLast   : TMtPiece;
    OutBytes  : Int64;
    { state }
    Taken     : Boolean;
    Done      : Boolean;
    IsHead    : Boolean;
    WorkerIdx : Integer;
    { results }
    ErrCode   : SRes;
    ErrMsg    : string;
    Unpadded  : UInt64;
    UnpackSize: UInt64;
    { index job }
    IndexCount : UInt64;
    IndexDigest: array[0..31] of Byte;
    destructor Destroy; override;
  end;

  TMtWorker = class(TThread)
  private
    FOwner : TLzmaMtDecoder;
    FIndex : Integer;
    FEvent : TEvent;
    FXzDec : TXzBlockDecoder;
    FLz2   : TLzma2Dec;
    procedure DecodeJob(Job: TMtJob);
  protected
    procedure Execute; override;
  public
    constructor Create(AOwner: TLzmaMtDecoder; AIndex: Integer);
    destructor Destroy; override;
  end;

  TMtParser = class(TThread)
  private
    FOwner: TLzmaMtDecoder;
  protected
    procedure Execute; override;
  public
    constructor Create(AOwner: TLzmaMtDecoder);
  end;

  TMtReader = class
  private
    FStream   : TStream;
    FChunk    : TBytes;
    FPos      : Integer;
    FLen      : Integer;
    FEof      : Boolean;
    FTotal    : Int64;
    FChunkSize: Integer;
  public
    constructor Create(AStream: TStream; AChunkSize: Integer);
    function  Fill: Boolean;
    function  ReadByte(out B: Byte): Boolean;
    function  PeekByte(out B: Byte): Boolean;
    function  ReadExact(Dest: PByte; N: Integer): Boolean;
    function  TakeSlice(MaxLen: Integer): TMtSlice;
    procedure GiveBackUnused;
    property  Total: Int64 read FTotal;
  end;

  TLzmaMtDecoder = class
  private
    FInput       : TStream;
    FFormat      : TLzmaMtFormat;
    FNumThreads  : Integer;
    FLzma2Prop   : Byte;
    FLock        : TCriticalSection;
    FConsumerEv  : TEvent;
    FParserEv    : TEvent;
    FWorkers     : array of TMtWorker;
    FParser      : TMtParser;
    FReader      : TMtReader;
    FHead        : TMtJob;
    FTail        : TMtJob;
    FNextToTake  : TMtJob;
    FInFlight    : Int64;
    FInLimit     : Int64;
    FJobOutLimit : Int64;
    FHeadOutLimit: Int64;
    FAbort       : Boolean;
    FStarted     : Boolean;
    { consumer side }
    FCurPiece    : TMtPiece;
    FCurOfs      : Integer;
    FHash        : TXzIndexHash;
    FOutSize     : Int64;
    FFinished    : Boolean;
    FNumStreams  : Integer;
    FNumBlocks   : Int64;
    FDataAfterEnd: Boolean;
    FInSize      : Int64;
    FSingleStream: Boolean;

    procedure Start;
    procedure WakeWorkers;
    procedure WakeJobWorker(Job: TMtJob);
    procedure WaitOn(Ev: TEvent);
    { parser side }
    procedure AppendJob(Job: TMtJob);
    procedure AddSlice(Job: TMtJob; Slice: TMtSlice);
    procedure AddBytes(Job: TMtJob; Src: PByte; N: Integer);
    procedure FinishJobInput(Job: TMtJob; ParsedUnpack: Int64);
    procedure FeedFromReader(Job: TMtJob; N: Int64);
    procedure AppendError(Code: SRes; const Msg: string);
    procedure ParseXz;
    procedure ParseLzma2;
    function  ScanLzma2Chunk(Job: TMtJob; out Control: Byte;
                             out UnpackLen: Int64; out PackTotal: Int64): Boolean;
    { worker side }
    function  TakeJob(W: TMtWorker): TMtJob;
    function  NextSlice(Job: TMtJob; W: TMtWorker; Prev: TMtSlice): TMtSlice;
    procedure PushPiece(Job: TMtJob; W: TMtWorker; Piece: TMtPiece);
    procedure JobDone(Job: TMtJob);
    { consumer side }
    function  AcquirePiece: Boolean;
    procedure ReleasePiece;
    function  FinishHeadJob: Boolean;
  public
    { AThreads <= 0: number of CPUs.  AMemLimit <= 0: default
      (2 GB on 64-bit, 512 MB on 32-bit).  ALzma2Prop: dictionary prop byte
      for raw LZMA2 (already read from the stream by the caller). }
    constructor Create(AInput: TStream; AFormat: TLzmaMtFormat;
                       AThreads: Integer = 0; AMemLimit: Int64 = 0;
                       ALzma2Prop: Byte = 0);
    destructor  Destroy; override;
    function    Read(Dest: PByte; Count: SizeT): SizeT;

    property OutSize: Int64 read FOutSize;
    property InSize: Int64 read FInSize;           // valid at the end
    property NumStreams: Integer read FNumStreams;
    property NumBlocks: Int64 read FNumBlocks;
    property DataAfterEnd: Boolean read FDataAfterEnd;
    property ThreadCount: Integer read FNumThreads;
    property SingleStream: Boolean read FSingleStream write FSingleStream;
  end;

implementation

const
  READ_CHUNK_SIZE = 1 shl 20;     // parser read granularity
  SLICE_MAX       = 256 * 1024;   // max bytes per input slice
  PIECE_SIZE      = 1 shl 20;     // output piece size

{ ---------------------------------------------------------------------------
  TMtJob
  --------------------------------------------------------------------------- }

destructor TMtJob.Destroy;
var
  S, SN: TMtSlice;
  P, PN: TMtPiece;
begin
  S := InFirst;
  while S <> nil do
  begin
    SN := S.Next;
    S.Free;
    S := SN;
  end;
  P := OutFirst;
  while P <> nil do
  begin
    PN := P.Next;
    P.Free;
    P := PN;
  end;
  inherited;
end;

{ ---------------------------------------------------------------------------
  TMtReader
  --------------------------------------------------------------------------- }

constructor TMtReader.Create(AStream: TStream; AChunkSize: Integer);
begin
  inherited Create;
  FStream := AStream;
  FChunkSize := AChunkSize;
end;

function TMtReader.Fill: Boolean;
var
  Got: Integer;
begin
  if FPos < FLen then
    Exit(True);
  if FEof then
    Exit(False);
  { always a fresh array: slices of the old one may still be referenced }
  SetLength(FChunk, 0);
  SetLength(FChunk, FChunkSize);
  FPos := 0;
  FLen := 0;
  Got := FStream.Read(FChunk[0], FChunkSize);
  if Got <= 0 then
  begin
    FEof := True;
    Exit(False);
  end;
  FLen := Got;
  Result := True;
end;

function TMtReader.ReadByte(out B: Byte): Boolean;
begin
  if not Fill then
    Exit(False);
  B := FChunk[FPos];
  Inc(FPos);
  Inc(FTotal);
  Result := True;
end;

function TMtReader.PeekByte(out B: Byte): Boolean;
begin
  if not Fill then
    Exit(False);
  B := FChunk[FPos];
  Result := True;
end;

function TMtReader.ReadExact(Dest: PByte; N: Integer): Boolean;
var
  C: Integer;
begin
  while N > 0 do
  begin
    if not Fill then
      Exit(False);
    C := FLen - FPos;
    if C > N then C := N;
    Move(FChunk[FPos], Dest^, C);
    Inc(FPos, C);
    Inc(FTotal, C);
    Inc(Dest, C);
    Dec(N, C);
  end;
  Result := True;
end;

function TMtReader.TakeSlice(MaxLen: Integer): TMtSlice;
var
  C: Integer;
begin
  Result := nil;
  if not Fill then
    Exit;
  C := FLen - FPos;
  if C > MaxLen then C := MaxLen;
  Result := TMtSlice.Create;
  Result.Data := FChunk;     // shared reference, refcounted
  Result.Ofs := FPos;
  Result.Len := C;
  Inc(FPos, C);
  Inc(FTotal, C);
end;

procedure TMtReader.GiveBackUnused;
var
  Unused: Integer;
begin
  Unused := FLen - FPos;
  if Unused <= 0 then Exit;
  try
    FStream.Seek(-Int64(Unused), soCurrent);
    FLen := FPos;
  except
  end;
end;

{ ---------------------------------------------------------------------------
  TLzmaMtDecoder : setup
  --------------------------------------------------------------------------- }

constructor TLzmaMtDecoder.Create(AInput: TStream; AFormat: TLzmaMtFormat;
  AThreads: Integer; AMemLimit: Int64; ALzma2Prop: Byte);
begin
  inherited Create;
  FInput := AInput;
  FFormat := AFormat;
  FLzma2Prop := ALzma2Prop;
  if AThreads <= 0 then
    AThreads := LzmaCpuCount;
  if AThreads > 64 then
    AThreads := 64;
  FNumThreads := AThreads;

  if AMemLimit <= 0 then
  begin
    if SizeOf(Pointer) >= 8 then
      AMemLimit := Int64(2) shl 30
    else
      AMemLimit := Int64(512) shl 20;
  end;
  FInLimit := AMemLimit div 4;
  if FInLimit < 16 shl 20 then FInLimit := 16 shl 20;
  FJobOutLimit := AMemLimit div FNumThreads;
  if FJobOutLimit < 4 shl 20 then FJobOutLimit := 4 shl 20;
  FHeadOutLimit := 8 shl 20;

  FLock := TCriticalSection.Create;
  FConsumerEv := TEvent.Create(nil, True, False, '');
  FParserEv := TEvent.Create(nil, True, False, '');
  FReader := TMtReader.Create(FInput, READ_CHUNK_SIZE);
  FHash.Init;
end;

procedure TLzmaMtDecoder.Start;
var
  I: Integer;
begin
  FStarted := True;
  SetLength(FWorkers, FNumThreads);
  for I := 0 to FNumThreads - 1 do
    FWorkers[I] := TMtWorker.Create(Self, I);
  FParser := TMtParser.Create(Self);
end;

destructor TLzmaMtDecoder.Destroy;
var
  I: Integer;
  J, JN: TMtJob;
begin
  if FStarted then
  begin
    FLock.Enter;
    FAbort := True;
    FLock.Leave;
    FParserEv.SetEvent;
    FConsumerEv.SetEvent;
    WakeWorkers;
    if FParser <> nil then
    begin
      FParser.WaitFor;
      FParser.Free;
    end;
    for I := 0 to High(FWorkers) do
      if FWorkers[I] <> nil then
      begin
        FWorkers[I].FEvent.SetEvent;
        FWorkers[I].WaitFor;
        FWorkers[I].Free;
      end;
  end;
  FCurPiece.Free;
  J := FHead;
  while J <> nil do
  begin
    JN := J.Next;
    J.Free;
    J := JN;
  end;
  FReader.Free;
  FParserEv.Free;
  FConsumerEv.Free;
  FLock.Free;
  inherited;
end;

procedure TLzmaMtDecoder.WakeWorkers;
var
  I: Integer;
begin
  for I := 0 to High(FWorkers) do
    if FWorkers[I] <> nil then
      FWorkers[I].FEvent.SetEvent;
end;

procedure TLzmaMtDecoder.WakeJobWorker(Job: TMtJob);
begin
  if Job.Taken and (Job.WorkerIdx >= 0) then
    FWorkers[Job.WorkerIdx].FEvent.SetEvent;
end;

{ Must be called with FLock held.  Each event has exactly one waiter, which
  resets it under the lock before checking its condition, so no wake-up can
  be lost.  The timeout is only a safety net. }
procedure TLzmaMtDecoder.WaitOn(Ev: TEvent);
begin
  Ev.ResetEvent;
  FLock.Leave;
  try
    Ev.WaitFor(200);
  finally
    FLock.Enter;
  end;
end;

{ ---------------------------------------------------------------------------
  Parser side
  --------------------------------------------------------------------------- }

procedure TLzmaMtDecoder.AppendJob(Job: TMtJob);
begin
  Job.WorkerIdx := -1;
  if Job.Kind <> jkData then
  begin
    Job.Done := True;
    Job.InFinished := True;
  end;
  FLock.Enter;
  try
    if FTail = nil then
    begin
      FHead := Job;
      Job.IsHead := True;
    end
    else
      FTail.Next := Job;
    FTail := Job;
    if FNextToTake = nil then
      FNextToTake := Job;
  finally
    FLock.Leave;
  end;
  WakeWorkers;
  FConsumerEv.SetEvent;
end;

procedure TLzmaMtDecoder.AddSlice(Job: TMtJob; Slice: TMtSlice);
begin
  FLock.Enter;
  try
    while not FAbort and (FInFlight > 0) and (FInFlight + Slice.Len > FInLimit) do
      WaitOn(FParserEv);
    if FAbort or Job.Done then
    begin
      Slice.Free;   // job failed early (or aborting): drop its input
      Exit;
    end;
    if Job.InLast = nil then
      Job.InFirst := Slice
    else
      Job.InLast.Next := Slice;
    Job.InLast := Slice;
    Inc(FInFlight, Slice.Len);
    WakeJobWorker(Job);
  finally
    FLock.Leave;
  end;
end;

procedure TLzmaMtDecoder.AddBytes(Job: TMtJob; Src: PByte; N: Integer);
var
  S: TMtSlice;
begin
  if N <= 0 then Exit;
  S := TMtSlice.Create;
  SetLength(S.Data, N);
  Move(Src^, S.Data[0], N);
  S.Ofs := 0;
  S.Len := N;
  AddSlice(Job, S);
end;

procedure TLzmaMtDecoder.FinishJobInput(Job: TMtJob; ParsedUnpack: Int64);
begin
  FLock.Enter;
  try
    Job.ParsedUnpack := ParsedUnpack;
    Job.InFinished := True;
    WakeJobWorker(Job);
  finally
    FLock.Leave;
  end;
end;

procedure TLzmaMtDecoder.FeedFromReader(Job: TMtJob; N: Int64);
var
  S: TMtSlice;
  C: Integer;
begin
  while N > 0 do
  begin
    if FAbort then
      Abort;
    if N > SLICE_MAX then C := SLICE_MAX else C := Integer(N);
    S := FReader.TakeSlice(C);
    if S = nil then
      LzmaRaise(SZ_ERROR_INPUT_EOF, 'xz');
    Dec(N, S.Len);
    AddSlice(Job, S);
  end;
end;

procedure TLzmaMtDecoder.AppendError(Code: SRes; const Msg: string);
var
  J: TMtJob;
begin
  { close the input of every open job so its worker can finish (with an
    "unexpected end of input" error); the consumer then reaches this error }
  FLock.Enter;
  try
    J := FHead;
    while J <> nil do
    begin
      if not J.InFinished then
      begin
        J.ParsedUnpack := -1;
        J.InFinished := True;
        WakeJobWorker(J);
      end;
      J := J.Next;
    end;
  finally
    FLock.Leave;
  end;
  J := TMtJob.Create;
  J.Kind := jkError;
  J.ErrCode := Code;
  J.ErrMsg := Msg;
  AppendJob(J);
end;

{ Reads one LZMA2 chunk header from the reader, copies the header bytes and
  the chunk data into Job.  Returns False at the end marker (0x00, which is
  also passed to the job). }
function TLzmaMtDecoder.ScanLzma2Chunk(Job: TMtJob; out Control: Byte;
  out UnpackLen: Int64; out PackTotal: Int64): Boolean;
var
  H: array[0..5] of Byte;
  N: Integer;
  PackLen: Int64;
begin
  if not FReader.ReadByte(Control) then
    LzmaRaise(SZ_ERROR_INPUT_EOF, 'lzma2');
  H[0] := Control;
  UnpackLen := 0;
  PackLen := 0;
  if Control = 0 then
  begin
    AddBytes(Job, @H[0], 1);
    PackTotal := 1;
    Exit(False);
  end;
  if Control < $80 then
  begin
    if Control > 2 then
      LzmaRaise(SZ_ERROR_DATA, 'lzma2 chunk');
    if not FReader.ReadExact(@H[1], 2) then
      LzmaRaise(SZ_ERROR_INPUT_EOF, 'lzma2');
    UnpackLen := ((Int64(H[1]) shl 8) or H[2]) + 1;
    PackLen := UnpackLen;
    N := 3;
  end
  else
  begin
    if Control >= $C0 then N := 6 else N := 5;
    if not FReader.ReadExact(@H[1], N - 1) then
      LzmaRaise(SZ_ERROR_INPUT_EOF, 'lzma2');
    UnpackLen := ((Int64(Control and $1F) shl 16) or (Int64(H[1]) shl 8) or H[2]) + 1;
    PackLen := ((Int64(H[3]) shl 8) or H[4]) + 1;
  end;
  AddBytes(Job, @H[0], N);
  FeedFromReader(Job, PackLen);
  PackTotal := N + PackLen;
  Result := True;
end;

procedure TLzmaMtDecoder.ParseXz;
var
  Buf: array[0..XZ_BLOCK_HEADER_SIZE_MAX - 1] of Byte;
  StreamFlags: Word;
  CheckType, CheckSize, Pad: Cardinal;
  Res: SRes;
  H: TXzBlockHeader;
  Job: TMtJob;
  Control, B: Byte;
  PackSize, UnpackSum, Ul, Pt: Int64;
  IndexCrc: UInt32;
  IndexSize, Count, I, Unpadded, Unpacked: UInt64;
  Hash: TXzIndexHash;
  Footer: array[0..XZ_STREAM_FOOTER_SIZE - 1] of Byte;
  Tmp: array[0..15] of Byte;
  PadCount: Integer;

  function ReadVli(out V: UInt64): Boolean;
  var
    N: Integer;
  begin
    N := 0;
    repeat
      if (N >= 9) or not FReader.ReadByte(Tmp[N]) then
        Exit(False);
      Inc(N);
    until (Tmp[N - 1] and $80) = 0;
    Result := XzReadVarInt(@Tmp[0], N, V) = Cardinal(N);
    if Result then
    begin
      IndexCrc := CrcUpdate(IndexCrc, @Tmp[0], N);
      Inc(IndexSize, N);
    end;
  end;

begin
  while True do
  begin
    { ---- stream header ---- }
    if not FReader.ReadExact(@Buf[0], XZ_STREAM_HEADER_SIZE) then
    begin
      if FNumStreams = 0 then
        LzmaRaise(SZ_ERROR_NO_ARCHIVE, 'xz')
      else
        LzmaRaise(SZ_ERROR_INPUT_EOF, 'xz stream header');
    end;
    Res := XzParseStreamHeader(@Buf[0], StreamFlags);
    LzmaCheck(Res, 'xz stream header');
    Inc(FNumStreams);
    CheckType := StreamFlags and $F;
    CheckSize := XzCheckSize(CheckType);
    Hash.Init;

    { ---- blocks ---- }
    while True do
    begin
      if not FReader.ReadByte(Buf[0]) then
        LzmaRaise(SZ_ERROR_INPUT_EOF, 'xz block header');
      if Buf[0] = 0 then
        Break;   // index
      if not FReader.ReadExact(@Buf[1], (Integer(Buf[0]) + 1) * 4 - 1) then
        LzmaRaise(SZ_ERROR_INPUT_EOF, 'xz block header');
      LzmaCheck(XzParseBlockHeader(@Buf[0], H), 'xz block header');
      if not XzBlockFiltersSupported(H) then
        LzmaRaise(SZ_ERROR_UNSUPPORTED, 'xz block filters');

      Job := TMtJob.Create;
      Job.Kind := jkData;
      Job.Header := H;
      Job.CheckType := CheckType;
      Job.Expected := H.UnpackSize;
      AppendJob(Job);
      Inc(FNumBlocks);

      UnpackSum := -1;
      if H.PackSize <> XZ_SIZE_UNKNOWN then
      begin
        PackSize := H.PackSize;
        FeedFromReader(Job, PackSize + ((4 - (PackSize and 3)) and 3) + CheckSize);
      end
      else
      begin
        { walk LZMA2 chunk headers to find the end of the block }
        PackSize := 0;
        UnpackSum := 0;
        while ScanLzma2Chunk(Job, Control, Ul, Pt) do
        begin
          Inc(PackSize, Pt);
          Inc(UnpackSum, Ul);
        end;
        Inc(PackSize, Pt);   // end marker
        FeedFromReader(Job, ((4 - (PackSize and 3)) and 3) + CheckSize);
      end;
      FinishJobInput(Job, UnpackSum);
    end;

    { ---- index ---- }
    Tmp[0] := 0;
    IndexCrc := CrcUpdate(CRC_INIT_VAL, @Tmp[0], 1);
    IndexSize := 1;
    if not ReadVli(Count) then
      LzmaRaise(SZ_ERROR_ARCHIVE, 'xz index');
    I := 0;
    while I < Count do
    begin
      if not ReadVli(Unpadded) or not ReadVli(Unpacked) then
        LzmaRaise(SZ_ERROR_ARCHIVE, 'xz index');
      Hash.Add(Unpadded, Unpacked);
      Inc(I);
    end;
    while (IndexSize and 3) <> 0 do
    begin
      if not FReader.ReadByte(B) then
        LzmaRaise(SZ_ERROR_INPUT_EOF, 'xz index');
      if B <> 0 then
        LzmaRaise(SZ_ERROR_ARCHIVE, 'xz index padding');
      IndexCrc := CrcUpdate(IndexCrc, @B, 1);
      Inc(IndexSize);
    end;
    if not FReader.ReadExact(@Tmp[0], 4) then
      LzmaRaise(SZ_ERROR_INPUT_EOF, 'xz index');
    if GetUi32(@Tmp[0]) <> (IndexCrc xor CRC_INIT_VAL) then
      LzmaRaise(SZ_ERROR_CRC, 'xz index');
    Inc(IndexSize, 4);
    if not FReader.ReadExact(@Footer[0], XZ_STREAM_FOOTER_SIZE) then
      LzmaRaise(SZ_ERROR_INPUT_EOF, 'xz stream footer');
    if not XzCheckFooter(@Footer[0], StreamFlags, IndexSize) then
      LzmaRaise(SZ_ERROR_ARCHIVE, 'xz stream footer');

    Job := TMtJob.Create;
    Job.Kind := jkIndex;
    Job.IndexCount := Count;
    Hash.Final(@Job.IndexDigest[0]);
    AppendJob(Job);

        if FSingleStream then
    begin
      FReader.GiveBackUnused;
      Break;
    end;

    { ---- stream padding / next stream ---- }
    PadCount := 0;
    while FReader.PeekByte(B) and (B = 0) do
    begin
      FReader.ReadByte(B);
      Inc(PadCount);
    end;
    if not FReader.PeekByte(B) then
    begin
      if (PadCount and 3) <> 0 then
        LzmaRaise(SZ_ERROR_DATA, 'xz stream padding');
      Break;
    end;
    if ((PadCount and 3) = 0) and (B = XZ_SIG[0]) then
      Continue;
    FDataAfterEnd := True;
    FReader.GiveBackUnused;
    Break;
  end;
end;

procedure TLzmaMtDecoder.ParseLzma2;
var
  Job: TMtJob;
  Control: Byte;
  Ul, Pt, Sum: Int64;
  B: Byte;
  More: Boolean;
begin
  Job := nil;
  More := True;
  Sum := 0;
  while More do
  begin
    if not FReader.PeekByte(B) then
      LzmaRaise(SZ_ERROR_INPUT_EOF, 'lzma2');
    { a dictionary reset starts an independent segment }
    if (Job <> nil) and ((B = 1) or (B >= $E0)) then
    begin
      FinishJobInput(Job, Sum);
      Job := nil;
    end;
    if Job = nil then
    begin
      Job := TMtJob.Create;
      Job.Kind := jkData;
      Job.Lzma2Prop := FLzma2Prop;
      Job.Expected := -1;
      Sum := 0;
      AppendJob(Job);
      Inc(FNumBlocks);
    end;
    More := ScanLzma2Chunk(Job, Control, Ul, Pt);
    Inc(Sum, Ul);
  end;
  FinishJobInput(Job, Sum);
  FReader.GiveBackUnused;
end;

constructor TMtParser.Create(AOwner: TLzmaMtDecoder);
begin
  FOwner := AOwner;
  FreeOnTerminate := False;
  inherited Create(False);
end;

procedure TMtParser.Execute;
var
  J: TMtJob;
begin
  try
    if FOwner.FFormat = mtfXz then
      FOwner.ParseXz
    else
      FOwner.ParseLzma2;
    FOwner.FInSize := FOwner.FReader.Total;
    J := TMtJob.Create;
    J.Kind := jkEnd;
    FOwner.AppendJob(J);
  except
    on E: EAbort do ;
    on E: ELzmaError do
      FOwner.AppendError(E.Code, E.Message);
    on E: Exception do
      FOwner.AppendError(SZ_ERROR_READ, E.ClassName + ': ' + E.Message);
  end;
end;

{ ---------------------------------------------------------------------------
  Worker side
  --------------------------------------------------------------------------- }

function TLzmaMtDecoder.TakeJob(W: TMtWorker): TMtJob;
begin
  Result := nil;
  FLock.Enter;
  try
    while not FAbort do
    begin
      while (FNextToTake <> nil) and (FNextToTake.Kind <> jkData) do
        FNextToTake := FNextToTake.Next;
      if FNextToTake <> nil then
      begin
        Result := FNextToTake;
        Result.Taken := True;
        Result.WorkerIdx := W.FIndex;
        FNextToTake := Result.Next;
        Exit;
      end;
      WaitOn(W.FEvent);
    end;
  finally
    FLock.Leave;
  end;
end;

{ Releases Prev (if any) and returns the next input slice of the job, or nil
  when the job input is complete. }
function TLzmaMtDecoder.NextSlice(Job: TMtJob; W: TMtWorker; Prev: TMtSlice): TMtSlice;
begin
  Result := nil;
  FLock.Enter;
  try
    if Prev <> nil then
    begin
      Dec(FInFlight, Prev.Len);
      FParserEv.SetEvent;
    end;
    while True do
    begin
      if FAbort then
        Break;
      if Job.InFirst <> nil then
      begin
        Result := Job.InFirst;
        Job.InFirst := Result.Next;
        if Job.InFirst = nil then
          Job.InLast := nil;
        Result.Next := nil;
        Break;
      end;
      if Job.InFinished then
        Break;
      WaitOn(W.FEvent);
    end;
  finally
    FLock.Leave;
  end;
  Prev.Free;
  if FAbort then
  begin
    Result.Free;
    Abort;
  end;
end;

procedure TLzmaMtDecoder.PushPiece(Job: TMtJob; W: TMtWorker; Piece: TMtPiece);
var
  Limit: Int64;
begin
  FLock.Enter;
  try
    if Job.OutLast = nil then
      Job.OutFirst := Piece
    else
      Job.OutLast.Next := Piece;
    Job.OutLast := Piece;
    Inc(Job.OutBytes, Piece.Len);
    if Job.IsHead then
      FConsumerEv.SetEvent;
    while not FAbort do
    begin
      if Job.IsHead then Limit := FHeadOutLimit else Limit := FJobOutLimit;
      if Job.OutBytes <= Limit then
        Break;
      WaitOn(W.FEvent);
    end;
  finally
    FLock.Leave;
  end;
  if FAbort then
    Abort;
end;

procedure TLzmaMtDecoder.JobDone(Job: TMtJob);
var
  S, SN: TMtSlice;
  Freed: Int64;
begin
  FLock.Enter;
  try
    { drop input that was not consumed (error case) }
    Freed := 0;
    S := Job.InFirst;
    while S <> nil do
    begin
      SN := S.Next;
      Inc(Freed, S.Len);
      S.Free;
      S := SN;
    end;
    Job.InFirst := nil;
    Job.InLast := nil;
    if Freed > 0 then
    begin
      Dec(FInFlight, Freed);
      FParserEv.SetEvent;
    end;
    Job.Done := True;
    if Job.IsHead then
      FConsumerEv.SetEvent;
  finally
    FLock.Leave;
  end;
end;

constructor TMtWorker.Create(AOwner: TLzmaMtDecoder; AIndex: Integer);
begin
  FOwner := AOwner;
  FIndex := AIndex;
  FEvent := TEvent.Create(nil, True, False, '');
  FreeOnTerminate := False;
  inherited Create(False);
end;

destructor TMtWorker.Destroy;
begin
  inherited;
  FXzDec.Free;
  FLz2.Free;
  FEvent.Free;
end;

procedure TMtWorker.Execute;
var
  Job: TMtJob;
begin
  while True do
  begin
    Job := FOwner.TakeJob(Self);
    if Job = nil then
      Break;
    try
      DecodeJob(Job);
    except
      on E: EAbort do
        Break;
      on E: ELzmaError do
      begin
        Job.ErrCode := E.Code;
        Job.ErrMsg := E.Message;
      end;
      on E: EOutOfMemory do
      begin
        Job.ErrCode := SZ_ERROR_MEM;
        Job.ErrMsg := E.Message;
      end;
      on E: Exception do
      begin
        Job.ErrCode := SZ_ERROR_FAIL;
        Job.ErrMsg := E.ClassName + ': ' + E.Message;
      end;
    end;
    FOwner.JobDone(Job);
  end;
end;

procedure TMtWorker.DecodeJob(Job: TMtJob);
var
  Slice, Prev: TMtSlice;
  SP: Integer;
  Src: PByte;
  Avail, InLen, OutLen: SizeT;
  Piece: TMtPiece;
  Res: SRes;
  St: TLzmaStatus;
  Phase: Integer;          // 0 = packed data, 1 = padding+check, 2 = done
  PadLeft, CheckLeft, CheckPos: Cardinal;
  Check: array[0..XZ_CHECK_SIZE_MAX - 1] of Byte;
  Produced: Int64;
  PieceCap: Int64;
  Finished: Boolean;
  IsXz: Boolean;

  procedure NewPiece;
  begin
    Piece := TMtPiece.Create;
    PieceCap := PIECE_SIZE;
    if Job.Expected >= 0 then
    begin
      if Job.Expected - Produced < PieceCap then
        PieceCap := Job.Expected - Produced;
      if PieceCap < 1 then PieceCap := 1;
    end;
    SetLength(Piece.Data, PieceCap);
    Piece.Len := 0;
  end;

  procedure FlushPiece;
  var
    P: TMtPiece;
  begin
    if (Piece <> nil) and (Piece.Len > 0) then
    begin
      P := Piece;
      Piece := nil;   // owned by the job from now on, even if PushPiece raises
      FOwner.PushPiece(Job, Self, P);
    end;
  end;

begin
  IsXz := FOwner.FFormat = mtfXz;
  if IsXz then
  begin
    if FXzDec = nil then
      FXzDec := TXzBlockDecoder.Create;
    FXzDec.Init(Job.Header, Job.CheckType);
  end
  else
  begin
    if FLz2 = nil then
      FLz2 := TLzma2Dec.Create;
    LzmaCheck(FLz2.Allocate(Job.Lzma2Prop), 'lzma2');
    if Job.Expected > 0 then
      FLz2.LimitDicToOutputSize(UInt64(Job.Expected));
    FLz2.Init;
  end;

  Slice := nil;
  SP := 0;
  Piece := nil;
  Produced := 0;
  Phase := 0;
  PadLeft := 0;
  CheckLeft := 0;
  CheckPos := 0;
  Finished := False;
  try
    while Phase < 2 do
    begin
      if (Slice = nil) or (SP >= Slice.Len) then
      begin
        Prev := Slice;
        Slice := nil;   // NextSlice frees Prev, even when it raises
        Slice := FOwner.NextSlice(Job, Self, Prev);
        SP := 0;
      end;
      if Slice <> nil then
      begin
        Src := @Slice.Data[Slice.Ofs + SP];
        Avail := Slice.Len - SP;
      end
      else
      begin
        Src := nil;
        Avail := 0;
      end;

      if Phase = 0 then
      begin
        if Piece = nil then
          NewPiece;
        InLen := Avail;
        OutLen := SizeT(PieceCap - Piece.Len);
        if IsXz then
        begin
          Res := FXzDec.Code(@Piece.Data[Piece.Len], OutLen, Src, InLen);
          Finished := FXzDec.Finished;
        end
        else
        begin
          Res := FLz2.DecodeToBuf(@Piece.Data[Piece.Len], OutLen, Src, InLen, lfAny, St);
          Finished := St = lsFinishedWithMark;
        end;
        Inc(SP, InLen);
        Inc(Piece.Len, OutLen);
        Inc(Produced, OutLen);
        LzmaCheck(Res, 'MT block decode');
        if (Job.Expected >= 0) and (Produced > Job.Expected) then
          LzmaRaise(SZ_ERROR_DATA, 'decode (size)');
        if Piece.Len >= PieceCap then
          FlushPiece;

        if Finished then
        begin
          FlushPiece;
          if IsXz then
          begin
            Phase := 1;
            PadLeft := FXzDec.PaddingSize;
            CheckLeft := FXzDec.CheckSize;
          end
          else
            Phase := 2;
        end
        else if (InLen = 0) and (OutLen = 0) then
        begin
          if Slice = nil then
          begin
            { input of this job is complete }
            if (not IsXz) and FLz2.AtChunkBoundary then
            begin
              FlushPiece;
              Phase := 2;   // segment ends between chunks
            end
            else
              LzmaRaise(SZ_ERROR_INPUT_EOF, 'decode');
          end
          else if Avail > 0 then
            LzmaRaise(SZ_ERROR_FAIL, 'decode (no progress)');
        end;
      end
      else
      begin
        { padding + check (xz) }
        if Avail = 0 then
        begin
          if Slice = nil then
            LzmaRaise(SZ_ERROR_INPUT_EOF, 'xz block check');
          Continue;
        end;
        while (Avail > 0) and (PadLeft > 0) do
        begin
          if Src^ <> 0 then
            LzmaRaise(SZ_ERROR_DATA, 'xz block padding');
          Inc(Src); Dec(Avail); Inc(SP); Dec(PadLeft);
        end;
        while (Avail > 0) and (PadLeft = 0) and (CheckLeft > 0) do
        begin
          Check[CheckPos] := Src^;
          Inc(CheckPos);
          Inc(Src); Dec(Avail); Inc(SP); Dec(CheckLeft);
        end;
        if (PadLeft = 0) and (CheckLeft = 0) then
        begin
          if (CheckPos > 0) and not FXzDec.VerifyCheck(@Check[0]) then
            LzmaRaise(SZ_ERROR_CRC, 'xz block check');
          Phase := 2;
        end;
      end;
    end;

    if (Slice <> nil) and (SP < Slice.Len) then
      LzmaRaise(SZ_ERROR_DATA, 'decode (extra data)');
    { release the last slice; waits until the parser marked the input
      complete, which also publishes ParsedUnpack }
    if Slice <> nil then
    begin
      Prev := Slice;
      Slice := nil;
      Slice := FOwner.NextSlice(Job, Self, Prev);
      if Slice <> nil then
        LzmaRaise(SZ_ERROR_DATA, 'decode (extra data)');
    end;
    if (Job.Expected >= 0) and (Produced <> Job.Expected) then
      LzmaRaise(SZ_ERROR_DATA, 'decode (size)');
    if (Job.ParsedUnpack >= 0) and (Produced <> Job.ParsedUnpack) then
      LzmaRaise(SZ_ERROR_DATA, 'decode (size)');

    if IsXz then
      Job.Unpadded := FXzDec.UnpaddedSize;
    Job.UnpackSize := UInt64(Produced);
  finally
    Piece.Free;
    if Slice <> nil then
    begin
      FOwner.FLock.Enter;
      Dec(FOwner.FInFlight, Slice.Len);
      FOwner.FParserEv.SetEvent;
      FOwner.FLock.Leave;
      Slice.Free;
    end;
  end;
end;

{ ---------------------------------------------------------------------------
  Consumer side
  --------------------------------------------------------------------------- }

{ Gets the next output piece of the head job into FCurPiece.
  Returns False at the end of all data. Raises on errors. }
function TLzmaMtDecoder.AcquirePiece: Boolean;
var
  J: TMtJob;
begin
  Result := False;
  if not FStarted then
    Start;
  FLock.Enter;
  try
    while True do
    begin
      J := FHead;
      if J <> nil then
      begin
        if J.OutFirst <> nil then
        begin
          FCurPiece := J.OutFirst;
          J.OutFirst := FCurPiece.Next;
          if J.OutFirst = nil then
            J.OutLast := nil;
          FCurPiece.Next := nil;
          FCurOfs := 0;
          Exit(True);
        end;
        if J.Done then
        begin
          if not FinishHeadJob then
            Exit(False);
          Continue;
        end;
      end;
      WaitOn(FConsumerEv);
    end;
  finally
    FLock.Leave;
  end;
end;

{ Called with FLock held when the head job is done and drained.
  Returns False when the end of the data was reached. }
function TLzmaMtDecoder.FinishHeadJob: Boolean;
var
  J: TMtJob;
  D: array[0..31] of Byte;
  Code: SRes;
  Msg: string;
begin
  J := FHead;
  case J.Kind of
    jkData:
      begin
        if J.ErrCode <> SZ_OK then
        begin
          Code := J.ErrCode;
          Msg := J.ErrMsg;
          raise ELzmaError.CreateMsg(Code, Msg);
        end;
        if FFormat = mtfXz then
          FHash.Add(J.Unpadded, J.UnpackSize);
      end;
    jkIndex:
      begin
        FHash.Final(@D[0]);
        if (FHash.NumBlocks <> J.IndexCount) or
           not CompareMem(@D[0], @J.IndexDigest[0], 32) then
          LzmaRaise(SZ_ERROR_ARCHIVE, 'xz index does not match blocks');
        FHash.Init;
      end;
    jkError:
      begin
        Code := J.ErrCode;
        Msg := J.ErrMsg;
        raise ELzmaError.CreateMsg(Code, Msg);
      end;
    jkEnd:
      begin
        FFinished := True;
        Exit(False);
      end;
  end;
  { advance }
  FHead := J.Next;
  if FHead = nil then
    FTail := nil
  else
  begin
    FHead.IsHead := True;
    WakeJobWorker(FHead);
  end;
  if FNextToTake = J then
    FNextToTake := J.Next;
  J.Free;
  Result := True;
end;

procedure TLzmaMtDecoder.ReleasePiece;
var
  J: TMtJob;
begin
  FLock.Enter;
  try
    J := FHead;
    if J <> nil then
    begin
      Dec(J.OutBytes, FCurPiece.Len);
      WakeJobWorker(J);
    end;
  finally
    FLock.Leave;
  end;
  FreeAndNil(FCurPiece);
end;

function TLzmaMtDecoder.Read(Dest: PByte; Count: SizeT): SizeT;
var
  N: SizeT;
begin
  Result := 0;
  while Count > 0 do
  begin
    if FCurPiece = nil then
    begin
      if FFinished then
        Break;
      if not AcquirePiece then
        Break;
    end;
    N := FCurPiece.Len - FCurOfs;
    if N > Count then N := Count;
    Move(FCurPiece.Data[FCurOfs], Dest^, N);
    Inc(FCurOfs, N);
    Inc(Dest, N);
    Dec(Count, N);
    Inc(Result, N);
    Inc(FOutSize, N);
    if FCurOfs >= FCurPiece.Len then
      ReleasePiece;
  end;
end;

end.
