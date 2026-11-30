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
  egress : Option Nat
  rate : Nat
  monitor : Bool
  packet : Option Packet
  paused : List Nat
  departure : Option Nat
  readyTime : Option Nat
  line : Nat

def parseRow (line : Nat) (idx : Std.HashMap String Nat) (fields : Array String) :
    Except String Row := do
  let read := getField idx fields
  let parse : Except String Row := do
    let kind ← parseKind (← read "kind")
    let rate ← parseNat (← read "rate_bps")
    if rate = 0 then throw "FIFO rate must be positive"
    if rate ≥ 2^64 then throw "FIFO rate exceeds u64"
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
        if size ≥ 2^64 then throw "FIFO packet size exceeds u64"
        pure (some { payload := ← parseNat (← read "payload"), flow := ← parseNat (← read "flow_id"),
                     sizeBytes := size, priority : Packet })
    let departure ← parseOpt parseNat (← read "departure_time_ns")
    unless departure.isSome = (kind == .schedule || kind == .depart || kind == .initialInService) do
      throw "invalid FIFO departure_time_ns field"
    let readyTime ← parseOpt parseNat (← read "ready_time_ns")
    unless (kind == .initial || readyTime.isNone) && readyTime.all (· < 2^64) do
      throw "invalid FIFO initial ready_time_ns"
    let key ← WfqLog.parseKey (if kind.isInitial then .initial else .enqueue) idx fields
    let id := (← parseNat (← read "node_id"), ← parseNat (← read "queue_id"))
    let egress ← parseOpt parseNat (← read "egress_link")
    unless egress.isSome = (kind == .initial) && egress.all (· < 2^64) do
      throw "FIFO initial declaration must name its egress link; other rows must leave it empty"
    unless kind.isInitial do
      let phase := if kind = .schedule then 2 else if kind = .depart then 1 else 0
      unless key.phase = phase do throw s!"FIFO event must have phase {phase}"
      unless kind = .enqueue || key.originNode = id.1 do throw "FIFO service event has the wrong origin"
    let paused ← parseNatList (← read "paused_priorities")
    unless WfqLog.strictlyIncreasing paused && paused.all (· < 8) &&
           (monitor || paused.isEmpty) do throw "invalid FIFO paused priorities"
    pure { kind, key, id, egress, rate, monitor, packet, paused, departure, readyTime, line }
  parse.mapError fun error => s!"line {line}: {error}"

def parseCsv (content : String) : Except String (List Row) := parseRows content parseRow

structure Queue where
  rate : Nat
  monitor : Bool
  waiting : List Packet := []
  inService : Option (Packet × Nat) := none
  pauses : Std.HashMap Nat WfqLog.PauseState := {}
  /-- Timestamp and source line of a pending service decision, including an imported TxReady. -/
  decision : Option (Nat × Nat) := none

def Queue.isPaused (q : Queue) (priority : Nat) : Bool :=
  (q.pauses.getD priority (.controllers [])).paused

def Queue.firstEligible (q : Queue) : Option Packet :=
  q.waiting.find? fun packet => !q.isPaused packet.priority

/-- An enqueue or effective resume cannot replace a TxReady already pending in the initial image. -/
def Queue.requestService (q : Queue) (time line : Nat) : Option (Nat × Nat) :=
  if q.decision.any (fun pending => time < pending.1) then q.decision else some (time, line)

def Queue.checkDecision (q : Queue) : Except String Unit := do
  if let some (time, line) := q.decision then
    if q.inService.isNone then
      if let some packet := q.firstEligible then
        throw s!"line {line}: FIFO idle at {time} ns with eligible payload {packet.payload}"

/-- A payload keeps its identity across switch hops. Its ownership at a hop runs from
admission to the end of serialization. A downstream phase-0 arrival can therefore take
ownership at exactly the upstream deadline, before the upstream phase-1 departure row. -/
structure PayloadHistory where
  flow : Nat
  sizeBytes : Nat
  visited : Std.HashSet Nat := {}
  releaseTime : Option Nat := none

abbrev Payloads := Std.HashMap Nat PayloadHistory

def trackPayload (payloads : Payloads) (row : Row) : Except String Payloads := do
  let some p := row.packet | return payloads
  match row.kind with
  | .initialQueued | .initialInService | .enqueue =>
    let prior := payloads.get? p.payload
    let history := prior.getD { flow := p.flow, sizeBytes := p.sizeBytes }
    require row.line (p.flow = history.flow && p.sizeBytes = history.sizeBytes)
      s!"FIFO payload {p.payload} changed flow or size"
    if prior.isSome then
      require row.line (row.kind == .enqueue && history.releaseTime.any (· ≤ row.key.timeNs))
        s!"FIFO payload {p.payload} still occupies another queue"
    require row.line (!history.visited.contains row.id.1)
      s!"FIFO payload {p.payload} revisits switch {row.id.1}"
    return payloads.insert p.payload { history with
      visited := history.visited.insert row.id.1
      releaseTime := row.departure }
  | .schedule =>
    -- The local queue replay has already matched this packet to its admission.
    let some history := payloads.get? p.payload
      | throw s!"line {row.line}: FIFO payload {p.payload} has no admission"
    return payloads.insert p.payload { history with releaseTime := row.departure }
  | .initial | .depart => return payloads

def checkConfig (q : Queue) (row : Row) : Except String Unit :=
  require row.line (q.rate = row.rate && q.monitor = row.monitor)
    "FIFO queue configuration changed"

def initial (queues : Std.HashMap QueueId Queue) (row : Row) :
    Except String (Std.HashMap QueueId Queue) := do
  if row.kind = .initial then
    require row.line (!queues.contains row.id) "duplicate FIFO initial row"
    let pauses := row.paused.foldl (fun states priority => states.insert priority .pausedAtStart)
      ({} : Std.HashMap Nat WfqLog.PauseState)
    let decision := row.readyTime.map (fun time => (time, row.line))
    return queues.insert row.id { rate := row.rate, monitor := row.monitor, pauses, decision }
  let some q := queues.get? row.id | throw s!"line {row.line}: missing FIFO initial row"
  checkConfig q row
  require row.line row.paused.isEmpty "FIFO initial packet repeats the paused set"
  let packet ← requireSome row.line "packet" row.packet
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
    return { q with waiting := q.waiting ++ [packet], decision := q.requestService time row.line }
  | .schedule =>
    require row.line q.inService.isNone "FIFO schedule while transmitting"
    if let some (reserved, _) := q.decision then
      require row.line (reserved ≤ time) s!"FIFO scheduled before reserved TxReady at {reserved} ns"
    require row.line (!q.isPaused packet.priority)
      s!"FIFO served paused priority {packet.priority} for payload {packet.payload}"
    let some head := q.firstEligible | throw s!"line {row.line}: FIFO schedule without an eligible packet"
    require row.line (packet.payload = head.payload)
      s!"FIFO served payload {packet.payload} before head payload {head.payload}"
    require row.line (packet = head) "FIFO scheduled packet differs from its enqueue"
    let due := time + DaysExecutor.serializationTimeNs packet.sizeBytes q.rate
    require row.line (row.departure = some due && due < 2^64)
      s!"FIFO serialization deadline must be {due} ns"
    return { q with waiting := q.waiting.erase head, inService := some (packet, due), decision := none }
  | .depart =>
    let some (busy, due) := q.inService
      | throw s!"line {row.line}: FIFO departure before arrival or schedule for payload {packet.payload}"
    require row.line (packet = busy) "FIFO departed packet differs from the packet in service"
    require row.line (time = due && row.departure = some time)
      s!"FIFO departure must occur at the scheduled deadline {due} ns"
    return { q with inService := none, decision := q.requestService time row.line }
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
    decision := if resumed then q.requestService row.key.timeNs row.srcLine else q.decision }

/-- Match the packet at one shared admission or service event. The controlled link on a threshold
row is the packet's ingress; a control delivery, in contrast, names the queue's egress. -/
private def checkThreshold (pfc : PfcLog.Row) (fifo : Row) : Except String Unit := do
  require pfc.srcLine (fifo.id = (pfc.nodeId, pfc.queueId) && fifo.monitor)
    "PFC threshold and FIFO event disagree on the monitored queue"
  let isDrain := pfc.occupancyAction == some .drain
  let action := if isDrain then "drain" else "admission"
  require pfc.srcLine (fifo.kind = if isDrain then .schedule else .enqueue)
    s!"PFC {action} has the wrong FIFO transition"
  let packet ← requireSome fifo.line "packet" fifo.packet
  require pfc.srcLine (pfc.amountBytes = some packet.sizeBytes)
    s!"PFC {action} bytes disagree with FIFO payload {packet.payload} at FIFO line {fifo.line}"
  require pfc.srcLine (pfc.priority = packet.priority)
    s!"PFC {action} priority disagrees with FIFO payload {packet.payload} at FIFO line {fifo.line}"

/-- A monitored ingress counts both the admission and the service of the same packet. Packets
already queued at the checkpoint have no in-run admission to match with their drain. -/
private def checkIngressPairs (timed : List Row)
    (thresholds : Std.TreeMap DaysExecutor.EventKey Nat) : Except String Unit := do
  if thresholds.isEmpty then return
  let mut admissions : Std.HashMap (QueueId × Nat) (Option Nat) := {}
  for row in timed.toArray.qsort (fun a b => decide (a.key < b.key)) do
    if let some packet := row.packet then
      let id := (row.id, packet.payload)
      let ingress := thresholds.get? row.key
      match row.kind with
      | .enqueue => admissions := admissions.insert id ingress
      | .schedule =>
        if let some expected := admissions.get? id then
          require row.line (ingress = expected)
            s!"FIFO payload {packet.payload} has different PFC ingress accounting at admission and service"
        admissions := admissions.erase id
      | _ => pure ()

/-- Check shared threshold events and route controls using both identifiers. PFC rows for hosts
and other disciplines are present in the companion even though their queues have no FIFO rows. -/
private def joinPfc (initialRows timed : List Row) (queues : Std.HashMap QueueId Queue)
    (pfcRows : List PfcLog.Row) : Except String (List PfcLog.Row) := do
  let mut owners : Std.HashMap Nat QueueId := {}
  for row in initialRows do
    if let some link := row.egress then
      require row.line (!owners.contains link) s!"multiple FIFO queues declare egress link {link}"
      owners := owners.insert link row.id
  if pfcRows.isEmpty then return []
  let fifoEvents := timed.foldl (fun byKey row => byKey.insert row.key row)
    ({} : Std.TreeMap DaysExecutor.EventKey Row)
  let mut thresholds : Std.TreeMap DaysExecutor.EventKey Nat := {}
  let mut controls := []
  for row in pfcRows do
    let id := (row.nodeId, row.queueId)
    match row.kind with
    | .control =>
      let owner := owners.get? row.controlledLink
      if queues.contains id || owner.isSome then
        require row.srcLine (owner = some id)
          s!"PFC control link {row.controlledLink} does not belong to FIFO queue {id}"
        controls := row :: controls
      else
        require row.srcLine (!fifoEvents.contains row.key) "PFC control shares a FIFO packet event key"
    | .threshold =>
      match fifoEvents.get? row.key with
      | some fifo =>
        checkThreshold row fifo
        thresholds := thresholds.insert row.key row.controlledLink
      | none =>
        if queues.contains id then
          let event := if row.occupancyAction == some .drain then "schedule" else "enqueue"
          throw s!"line {row.srcLine}: PFC threshold has no matching FIFO {event} on queue {id}"
  checkIngressPairs timed thresholds
  return controls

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
  for (id, q) in queues do
    if let some (_, line) := q.decision then
      require line (q.inService.isNone && !q.waiting.isEmpty)
        "FIFO initial TxReady requires an idle queue with a waiting packet"
    else if q.inService.isNone && q.firstEligible.isSome then
      throw s!"FIFO initial queue {id} has eligible backlog without a TxReady reservation"
  let mut payloads ← initialRows.foldlM trackPayload {}
  let pfcRows := pfc.getD []
  if pfc.isNone then
    if let some row := initialRows.find? (·.monitor) then
      throw s!"line {row.line}: FIFO queue has a PFC monitor: pass the run's PFC certificate"
  else PfcLog.checkRows pfcRows
  let controls ← joinPfc initialRows timed queues pfcRows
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
    if let .fifo row := event then
      payloads ← trackPayload payloads row
    queues := queues.insert event.id next
  -- A prefix can end while a link is busy. Any deadline already reached by either log is due.
  let endTime := pfcRows.foldl (fun t row => max t row.key.timeNs)
    (previous.map (·.timeNs) |>.getD 0)
  for (_, q) in queues do
    if (previous.isSome || !pfcRows.isEmpty) && q.decision.any (fun d => d.1 ≤ endTime) then
      q.checkDecision
    if let some (_, due) := q.inService then
      if (previous.isSome || !pfcRows.isEmpty) && due ≤ endTime then
        throw s!"FIFO missing departure at {due} ns"

end LeanGuard.P10c.MechanismEventLog.FifoLog
