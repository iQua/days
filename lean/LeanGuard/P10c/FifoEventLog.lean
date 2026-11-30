import DaysExecutor.Image
import LeanGuard.P10c.MechanismEventLog

namespace LeanGuard.P10c.MechanismEventLog.FifoLog

open LeanGuard.Shared

inductive Kind
  | initial | initialQueued | initialInService | enqueue | schedule | depart
  deriving DecidableEq

def Kind.isInitial : Kind → Bool
  | .initial | .initialQueued | .initialInService => true
  | _ => false

def parseKind : String → Except String Kind
  | "initial" => pure .initial
  | "initial_queued" => pure .initialQueued
  | "initial_in_service" => pure .initialInService
  | "enqueue" => pure .enqueue
  | "schedule" => pure .schedule
  | "depart" => pure .depart
  | other => throw s!"invalid FIFO kind: '{other}'"

structure Packet where
  payload : Nat
  flow : Nat
  sizeBytes : Nat
  priority : Nat
  deriving DecidableEq, BEq

abbrev QueueId := Nat × Nat

structure Row where
  key : DaysExecutor.EventKey
  kind : Kind
  id : QueueId
  rate : Nat
  monitor : Bool
  packet : Option Packet
  paused : List Nat
  departure : Option Nat
  line : Nat

def parseRow (line : Nat) (idx : Std.HashMap String Nat) (fields : Array String) :
    Except String Row := do
  let read := getField idx fields
  let parse : Except String Row := do
    let kind ← parseKind (← read "kind")
    let rate ← parseNat (← read "rate_bps")
    if rate = 0 then throw "FIFO rate must be positive"
    let monitor ← parseBit (← read "pfc_monitor")
    let packet ← if kind = .initial then do
        for name in ["payload", "flow_id", "size_bytes", "pfc_priority"] do
          unless (← read name).isEmpty do throw "FIFO initial row contains packet fields"
        pure none
      else do
        let priority ← parseNat (← read "pfc_priority")
        unless priority < 8 && (monitor || priority = 0) do throw "invalid FIFO PFC priority"
        let size ← parseNat (← read "size_bytes")
        if size = 0 then throw "FIFO packet size must be positive"
        pure (some { payload := ← parseNat (← read "payload"), flow := ← parseNat (← read "flow_id"),
                     sizeBytes := size, priority : Packet })
    let departure ← parseOpt parseNat (← read "departure_time_ns")
    unless departure.isSome = (kind == .schedule || kind == .depart || kind == .initialInService) do
      throw "invalid FIFO departure_time_ns field"
    let key ← WfqLog.parseKey (if kind.isInitial then .initial else .enqueue) idx fields
    let id := (← parseNat (← read "node_id"), ← parseNat (← read "queue_id"))
    unless kind.isInitial do
      let phase := if kind = .schedule then 2 else if kind = .depart then 1 else 0
      unless key.phase = phase do throw s!"FIFO event must have phase {phase}"
      unless kind = .enqueue || key.originNode = id.1 do throw "FIFO service event has the wrong origin"
    let paused ← parseNatList (← read "paused_priorities")
    unless WfqLog.strictlyIncreasing paused && paused.all (· < 8) &&
           (monitor || paused.isEmpty) do throw "invalid FIFO paused priorities"
    pure { kind, key, id, rate, monitor, packet, paused, departure, line }
  parse.mapError fun error => s!"line {line}: {error}"

def parseCsv (content : String) : Except String (List Row) := parseRows content parseRow

structure Queue where
  rate : Nat
  monitor : Bool
  waiting : List Packet := []
  inService : Option (Packet × Nat) := none
  pauses : Std.HashMap Nat WfqLog.PauseState := {}
  /-- Timestamp and source line of the enqueue, departure or resume whose service phase is due. -/
  decision : Option (Nat × Nat) := none

def Queue.isPaused (q : Queue) (priority : Nat) : Bool :=
  (q.pauses.getD priority (.controllers [])).paused

def Queue.firstEligible (q : Queue) : Option Packet :=
  q.waiting.find? fun packet => !q.isPaused packet.priority

def Queue.checkDecision (q : Queue) : Except String Unit := do
  if let some (time, line) := q.decision then
    if q.inService.isNone then
      if let some packet := q.firstEligible then
        throw s!"line {line}: FIFO idle at {time} ns with eligible payload {packet.payload}"

def checkConfig (q : Queue) (row : Row) : Except String Unit :=
  require row.line (q.rate = row.rate && q.monitor = row.monitor)
    "FIFO queue configuration changed"

def checkNewPacket (q : Queue) (packet : Packet) (line : Nat) : Except String Unit :=
  require line (!q.waiting.any (·.payload == packet.payload) &&
    q.inService.all (fun (busy, _) => busy.payload != packet.payload))
    s!"FIFO already holds payload {packet.payload}"

def initial (queues : Std.HashMap QueueId Queue) (row : Row) :
    Except String (Std.HashMap QueueId Queue) := do
  if row.kind = .initial then
    require row.line (!queues.contains row.id) "duplicate FIFO initial row"
    let pauses := row.paused.foldl (fun states priority => states.insert priority .pausedAtStart)
      ({} : Std.HashMap Nat WfqLog.PauseState)
    return queues.insert row.id { rate := row.rate, monitor := row.monitor, pauses }
  let some q := queues.get? row.id | throw s!"line {row.line}: missing FIFO initial row"
  checkConfig q row
  require row.line row.paused.isEmpty "FIFO initial packet repeats the paused set"
  let packet ← requireSome row.line "packet" row.packet
  checkNewPacket q packet row.line
  if row.kind = .initialInService then
    require row.line q.inService.isNone "multiple FIFO packets in service"
    let due ← requireSome row.line "departure_time_ns" row.departure
    return queues.insert row.id { q with inService := some (packet, due) }
  return queues.insert row.id { q with waiting := q.waiting ++ [packet] }

def step (q : Queue) (row : Row) : Except String Queue := do
  checkConfig q row
  require row.line (row.paused = (List.range 8).filter q.isPaused)
    "FIFO paused priorities disagree with the PFC certificate"
  let packet ← requireSome row.line "packet" row.packet
  let time := row.key.timeNs
  match row.kind with
  | .enqueue =>
    checkNewPacket q packet row.line
    return { q with waiting := q.waiting ++ [packet], decision := some (time, row.line) }
  | .schedule =>
    require row.line q.inService.isNone "FIFO schedule while transmitting"
    require row.line (!q.isPaused packet.priority)
      s!"FIFO served paused priority {packet.priority} for payload {packet.payload}"
    let some head := q.firstEligible | throw s!"line {row.line}: FIFO schedule without an eligible packet"
    require row.line (packet.payload = head.payload)
      s!"FIFO served payload {packet.payload} before head payload {head.payload}"
    require row.line (packet = head) "FIFO scheduled packet differs from its enqueue"
    let due := time + DaysExecutor.serializationTimeNs packet.sizeBytes q.rate
    require row.line (row.departure = some due && due < 2^64)
      s!"FIFO serialization deadline must be {due} ns"
    return { q with waiting := q.waiting.erase head, inService := some (packet, due) }
  | .depart =>
    let some (busy, due) := q.inService
      | throw s!"line {row.line}: FIFO departure before arrival or schedule for payload {packet.payload}"
    require row.line (packet = busy) "FIFO departed packet differs from the packet in service"
    require row.line (time = due && row.departure = some time)
      s!"FIFO departure must occur at the scheduled deadline {due} ns"
    return { q with inService := none, decision := some (time, row.line) }
  | _ => throw s!"line {row.line}: FIFO initial row among events"

/-- Threshold rows are verified by the PFC checker. Only delivered controls change eligibility. -/
def controlStep (q : Queue) (row : PfcLog.Row) : Except String Queue := do
  require row.srcLine q.monitor "PFC control for a FIFO queue without a monitor"
  let before := q.pauses.getD row.priority (.controllers [])
  match before with
  | .controllers set =>
    require row.srcLine (set = row.beforeControllers) "FIFO PFC controller-set discontinuity"
  | .pausedAtStart =>
    require row.srcLine (!row.beforeControllers.isEmpty) "FIFO checkpoint pause has no controller"
  let resumed := before.paused && row.afterControllers.isEmpty
  return { q with
    pauses := q.pauses.insert row.priority (.controllers row.afterControllers)
    decision := if resumed then some (row.key.timeNs, row.srcLine) else q.decision }

inductive Event
  | fifo (row : Row)
  | control (row : PfcLog.Row)

def Event.key : Event → DaysExecutor.EventKey
  | .fifo row => row.key
  | .control row => row.key

def Event.id : Event → QueueId
  | .fifo row => row.id
  | .control row => (row.nodeId, row.queueId)

def Event.line : Event → Nat
  | .fifo row => row.line
  | .control row => row.srcLine

/-- Replay a complete instant before checking its service decision. A later control at phase zero
can pause the last eligible priority even after an enqueue requested a same-time TxReady. -/
def checkRows (rows : List Row) (pfc : Option (List PfcLog.Row)) : Except String Unit := do
  let (initialRows, timed) := rows.span (·.kind.isInitial)
  let mut queues ← initialRows.foldlM initial {}
  let pfcRows := pfc.getD []
  if pfc.isNone then
    if let some row := initialRows.find? (·.monitor) then
      throw s!"line {row.line}: FIFO queue has a PFC monitor: pass the run's PFC certificate"
  else PfcLog.checkRows pfcRows
  let controls := pfcRows.filter fun row =>
    row.kind == .control && queues.contains (row.nodeId, row.queueId)
  let events := ((timed.map Event.fifo ++ controls.map Event.control).toArray).qsort
    fun a b => decide (a.key < b.key)
  let mut previous : Option DaysExecutor.EventKey := none
  for event in events do
    let key := event.key
    require event.line (previous != some key) "duplicate canonical event key"
    previous := some key
    let some q := queues.get? event.id | throw s!"line {event.line}: missing FIFO initial row"
    let mut q := q
    if let some (time, _) := q.decision then
      if time < key.timeNs then
        q.checkDecision
        q := { q with decision := none }
    if let some (_, due) := q.inService then
      require event.line (key.timeNs ≤ due) s!"FIFO missing departure at {due} ns"
    let next ← match event with
      | .fifo row => step q row
      | .control row => controlStep q row
    queues := queues.insert event.id next
  -- A prefix can end while a link is busy. Any deadline already reached by either log is due.
  let endTime := pfcRows.foldl (fun t row => max t row.key.timeNs)
    (previous.map (·.timeNs) |>.getD 0)
  for (_, q) in queues do
    q.checkDecision
    if let some (_, due) := q.inService then
      if (previous.isSome || !pfcRows.isEmpty) && due ≤ endTime then
        throw s!"FIFO missing departure at {due} ns"

end LeanGuard.P10c.MechanismEventLog.FifoLog
