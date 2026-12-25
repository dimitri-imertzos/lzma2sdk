unit LzmaMtEncoder;

{ Generic block-parallel encoder engine (the role MtCoder.c plays in the
  SDK, redesigned as a push API).

  The caller pushes uncompressed data with Write(); every BlockSize bytes
  form a job that one of the worker threads encodes independently.  Encoded
  blocks are handed back to the caller *in order* through OnWrite, always
  on the caller's thread, so the output TStream is never touched by a
  worker.  At most Threads + 1 blocks are in flight. }

{$IFDEF FPC}{$MODE DELPHI}{$ENDIF}
{$Q-}{$R-}
{$POINTERMATH ON}

interface

uses
  SysUtils, Classes, SyncObjs, LzmaTypes;

type
  TMtEncBlockInfo = record
    UnpackSize: UInt64;
    TotalSize : UInt64;
    HeaderSize: UInt64;
  end;

  { Runs on a worker thread.  Worker is 0..Threads-1 (each worker can keep
    its own encoder objects).  Must fill Dest/DestLen.  Raise on error. }
  TMtEncCodeEvent = procedure(Worker: Integer; Src: PByte; SrcLen: SizeT;
    var Dest: TBytes; var DestLen: SizeT; var Info: TMtEncBlockInfo) of object;

  { Runs on the caller's thread, in block order. }
  TMtEncWriteEvent = procedure(const Dest: TBytes; DestLen: SizeT;
    const Info: TMtEncBlockInfo) of object;

  TMtEncJob = class
    Input   : TBytes;
    InLen   : SizeT;
    Output  : TBytes;
    OutLen  : SizeT;
    Info    : TMtEncBlockInfo;
    Done    : Boolean;
    Taken   : Boolean;
    ErrCode : SRes;
    ErrMsg  : string;
    Next    : TMtEncJob;
  end;

  TLzmaMtEncoder = class;

  TMtEncWorker = class(TThread)
  private
    FOwner: TLzmaMtEncoder;
    FIndex: Integer;
  protected
    procedure Execute; override;
  public
    constructor Create(AOwner: TLzmaMtEncoder; AIndex: Integer);
  end;

  TLzmaMtEncoder = class
  private
    FThreads    : Integer;
    FBlockSize  : SizeT;
    FOnCode     : TMtEncCodeEvent;
    FOnWrite    : TMtEncWriteEvent;
    FLock       : TCriticalSection;
    FWorkEv     : TEvent;      // signalled when a job is queued / abort
    FDoneEv     : TEvent;      // signalled when a job completes
    FWorkers    : array of TMtEncWorker;
    FHead       : TMtEncJob;   // oldest in-flight job
    FTail       : TMtEncJob;
    FFree       : TMtEncJob;   // recycled jobs
    FCur        : TMtEncJob;   // job being filled by Write
    FInFlight   : Integer;
    FAbort      : Boolean;
    FStarted    : Boolean;
    FFinished   : Boolean;
    FTotalIn    : Int64;
    function  GetJob: TMtEncJob;
    procedure Submit(J: TMtEncJob);
    procedure WriteCompleted(Wait: Boolean);
    function  TakeWork: TMtEncJob;
    procedure Start;
  public
    constructor Create(AThreads: Integer; ABlockSize: SizeT;
                       AOnCode: TMtEncCodeEvent; AOnWrite: TMtEncWriteEvent);
    destructor  Destroy; override;
    procedure Write(Data: PByte; Size: SizeT);
    { Encodes and writes everything that is left.  Afterwards the engine
      can not be used again. }
    procedure Finish;
    property  TotalIn: Int64 read FTotalIn;
    property  BlockSize: SizeT read FBlockSize;
  end;

implementation

{ ---------------------------------------------------------------------------
  Worker
  --------------------------------------------------------------------------- }

constructor TMtEncWorker.Create(AOwner: TLzmaMtEncoder; AIndex: Integer);
begin
  FOwner := AOwner;
  FIndex := AIndex;
  FreeOnTerminate := False;
  inherited Create(False);
end;

procedure TMtEncWorker.Execute;
var
  J: TMtEncJob;
begin
  while True do
  begin
    J := FOwner.TakeWork;
    if J = nil then
      Break;
    try
      J.OutLen := 0;
      FOwner.FOnCode(FIndex, @J.Input[0], J.InLen, J.Output, J.OutLen, J.Info);
    except
      on E: ELzmaError do
      begin
        J.ErrCode := E.Code;
        J.ErrMsg := E.Message;
      end;
      on E: EOutOfMemory do
      begin
        J.ErrCode := SZ_ERROR_MEM;
        J.ErrMsg := E.Message;
      end;
      on E: Exception do
      begin
        J.ErrCode := SZ_ERROR_FAIL;
        J.ErrMsg := E.ClassName + ': ' + E.Message;
      end;
    end;
    FOwner.FLock.Enter;
    J.Done := True;
    FOwner.FLock.Leave;
    FOwner.FDoneEv.SetEvent;
  end;
end;

{ ---------------------------------------------------------------------------
  Engine
  --------------------------------------------------------------------------- }

constructor TLzmaMtEncoder.Create(AThreads: Integer; ABlockSize: SizeT;
  AOnCode: TMtEncCodeEvent; AOnWrite: TMtEncWriteEvent);
begin
  inherited Create;
  if AThreads < 1 then AThreads := 1;
  if AThreads > 64 then AThreads := 64;
  if ABlockSize < 4096 then ABlockSize := 4096;
  FThreads := AThreads;
  FBlockSize := ABlockSize;
  FOnCode := AOnCode;
  FOnWrite := AOnWrite;
  FLock := TCriticalSection.Create;
  FWorkEv := TEvent.Create(nil, True, False, '');
  FDoneEv := TEvent.Create(nil, False, False, '');
end;

destructor TLzmaMtEncoder.Destroy;
var
  I: Integer;
  J, JN: TMtEncJob;
begin
  FLock.Enter;
  FAbort := True;
  FLock.Leave;
  FWorkEv.SetEvent;
  for I := 0 to High(FWorkers) do
    if FWorkers[I] <> nil then
    begin
      FWorkers[I].WaitFor;
      FWorkers[I].Free;
    end;
  J := FHead;
  while J <> nil do
  begin
    JN := J.Next;
    J.Free;
    J := JN;
  end;
  J := FFree;
  while J <> nil do
  begin
    JN := J.Next;
    J.Free;
    J := JN;
  end;
  FCur.Free;
  FDoneEv.Free;
  FWorkEv.Free;
  FLock.Free;
  inherited;
end;

procedure TLzmaMtEncoder.Start;
var
  I: Integer;
begin
  FStarted := True;
  SetLength(FWorkers, FThreads);
  for I := 0 to FThreads - 1 do
    FWorkers[I] := TMtEncWorker.Create(Self, I);
end;

function TLzmaMtEncoder.GetJob: TMtEncJob;
begin
  if FFree <> nil then
  begin
    Result := FFree;
    FFree := Result.Next;
  end
  else
  begin
    Result := TMtEncJob.Create;
    SetLength(Result.Input, FBlockSize);
  end;
  Result.Next := nil;
  Result.InLen := 0;
  Result.OutLen := 0;
  Result.Done := False;
  Result.Taken := False;
  Result.ErrCode := SZ_OK;
  Result.ErrMsg := '';
  FillChar(Result.Info, SizeOf(Result.Info), 0);
end;

function TLzmaMtEncoder.TakeWork: TMtEncJob;
var
  J: TMtEncJob;
begin
  while True do
  begin
    FLock.Enter;
    try
      if FAbort then
        Exit(nil);
      J := FHead;
      while (J <> nil) and J.Taken do
        J := J.Next;
      if J <> nil then
      begin
        J.Taken := True;
        Exit(J);
      end;
      FWorkEv.ResetEvent;
    finally
      FLock.Leave;
    end;
    FWorkEv.WaitFor(200);
  end;
end;

procedure TLzmaMtEncoder.Submit(J: TMtEncJob);
begin
  if not FStarted then
    Start;
  FLock.Enter;
  try
    if FTail = nil then
      FHead := J
    else
      FTail.Next := J;
    FTail := J;
    Inc(FInFlight);
  finally
    FLock.Leave;
  end;
  FWorkEv.SetEvent;
end;

{ Writes completed jobs at the head of the queue.  With Wait = True it
  blocks until the head job is complete (and writes it). }
procedure TLzmaMtEncoder.WriteCompleted(Wait: Boolean);
var
  J: TMtEncJob;
  Done: Boolean;
  Code: SRes;
  Msg: string;
begin
  while True do
  begin
    FLock.Enter;
    J := FHead;
    Done := (J <> nil) and J.Done;
    FLock.Leave;
    if J = nil then
      Exit;
    if not Done then
    begin
      if not Wait then
        Exit;
      FDoneEv.WaitFor(200);
      Continue;
    end;
    { J is complete; only this thread removes jobs }
    FLock.Enter;
    FHead := J.Next;
    if FHead = nil then
      FTail := nil;
    Dec(FInFlight);
    FLock.Leave;
    J.Next := nil;
    try
      if J.ErrCode <> SZ_OK then
      begin
        Code := J.ErrCode;
        Msg := J.ErrMsg;
        raise ELzmaError.CreateMsg(Code, Msg);
      end;
      FOnWrite(J.Output, J.OutLen, J.Info);
    finally
      J.Next := FFree;
      FFree := J;
    end;
    Wait := False;   // only wait for the first one
  end;
end;

procedure TLzmaMtEncoder.Write(Data: PByte; Size: SizeT);
var
  N: SizeT;
begin
  if FFinished then
    raise ELzmaError.CreateCode(SZ_ERROR_PARAM, 'MT encoder: write after finish');
  while Size > 0 do
  begin
    if FCur = nil then
      FCur := GetJob;
    N := FBlockSize - FCur.InLen;
    if N > Size then N := Size;
    Move(Data^, FCur.Input[FCur.InLen], N);
    Inc(FCur.InLen, N);
    Inc(Data, N);
    Dec(Size, N);
    Inc(FTotalIn, N);
    if FCur.InLen = FBlockSize then
    begin
      { keep at most Threads + 1 blocks in flight }
      while FInFlight >= FThreads + 1 do
        WriteCompleted(True);
      Submit(FCur);
      FCur := nil;
      WriteCompleted(False);
    end;
  end;
end;

procedure TLzmaMtEncoder.Finish;
begin
  if FFinished then
    Exit;
  FFinished := True;
  if (FCur <> nil) and (FCur.InLen > 0) then
  begin
    while FInFlight >= FThreads + 1 do
      WriteCompleted(True);
    Submit(FCur);
    FCur := nil;
  end;
  while FHead <> nil do
    WriteCompleted(True);
end;

end.
