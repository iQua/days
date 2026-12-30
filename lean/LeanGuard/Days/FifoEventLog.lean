import DaysExecutor.Image
import LeanGuard.Days.MechanismEventLog

namespace LeanGuard.Days.MechanismEventLog.FifoLog

open LeanGuard.Shared

inductive Kind
  | initial | initialQueued | initialInService | enqueue | schedule | depart
  deriving DecidableEq

def Kind.isInitial : Kind → Bool
  | .initial | .initialQueued | .initialInService => true
  | _ => false

def parseKind : String → Except String Kind
  | "initial" | "initial_trim" | "SP" | "DRR" | "WRR" | "WFQ" => pure .initial
  | "initial_queued" | "initial_high" => pure .initialQueued
  | "initial_in_service" => pure .initialInService
  | "enqueue" | "enqueue_high" | "trim" => pure .enqueue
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
  high : Bool
  trimmed : Bool
  trimSize : Option Nat
  id : QueueId
  egress : Option Nat
  ingress : Option Nat
  nextNode : Option Nat
  propagation : Option Nat
  initialPriority : Option Nat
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
    let name ← read "kind"
    let kind ← parseKind name
    let trimmed := name == "trim"
    let high := trimmed || name == "enqueue_high" || name == "initial_high"
    let rate ← parseNat (← read "rate_bps")
    if rate = 0 then throw "FIFO rate must be positive"
    if rate ≥ 2^64 then throw "FIFO rate exceeds u64"
    let monitor ← parseBit (← read "pfc_monitor")
    let trimSize ← if name == "initial_trim" then do
        let size ← parseNat (← read "size_bytes")
        unless !monitor && size ≥ 64 && size < 2^64 do throw "invalid FIFO trim size"
        pure (some size)
      else pure none
    let packet ← if kind = .initial then do
        if trimSize.isNone && !(← read "size_bytes").isEmpty then
          throw "FIFO initial row contains packet fields"
        for name in ["payload", "flow_id", "pfc_priority"] do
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
    let requiredFor := fun name (present : Bool) => do
      let value ← parseOpt parseNat (← read name)
      unless value.isSome = present && value.all (· < 2^64) do throw s!"invalid FIFO {name}"
      pure value
    let ingress ← requiredFor "ingress_link" (kind == .enqueue || kind == .initialQueued)
    let nextNode ← requiredFor "next_node" (kind == .depart)
    let propagation ← requiredFor "propagation_ns" (kind == .initial)
    let initialPriority ← requiredFor "initial_packet_priority"
      (!monitor && (kind == .initialQueued || kind == .initialInService))
    unless initialPriority.all (· < 8) do throw "invalid FIFO initial packet priority"
    unless kind.isInitial do
      let phase := if kind = .schedule then 2 else if kind = .depart then 1 else 0
      unless key.phase = phase do throw s!"FIFO event must have phase {phase}"
      unless kind = .enqueue || key.originNode = id.1 do throw "FIFO service event has the wrong origin"
    let paused ← parseNatList (← read "paused_priorities")
    unless WfqLog.strictlyIncreasing paused && paused.all (· < 8) &&
           (monitor || paused.isEmpty) do throw "invalid FIFO paused priorities"
    pure { kind, high, trimmed, trimSize, key, id, egress, ingress, nextNode, propagation, initialPriority, rate, monitor, packet, paused, departure, readyTime, line }
  parse.mapError fun error => s!"line {line}: {error}"

/-- Boundary row kinds: an external departure enqueued at a FIFO queue (`external_depart`),
an external departure dropped at a FIFO queue's admission gate (`external_drop`, consumed by the
companion TailDrop checker and forbidden from FIFO enqueue), or a `RemoteArrival` already in
flight when a checkpoint was loaded (`checkpoint_arrival`). -/
inductive BoundaryKind
  | externalDepart
  | externalDrop
  | checkpointArrival
  deriving DecidableEq

/-- Evidence from the Full result for an external sender (enqueued or admission-dropped), or a
RemoteArrival already in flight when the checkpoint was loaded. Only imported arrivals carry
their original sequence number. -/
structure Boundary where
  kind : BoundaryKind
  time : Nat
  sequence : Option Nat
  sender : Nat
  receiver : QueueId
  packet : Packet
  link : Nat
  propagation : Nat
  line : Nat

private def parseBoundary (line : Nat) (idx : Std.HashMap String Nat) (fields : Array String)
    (kind : BoundaryKind) : Except String Boundary := do
  let read := getField idx fields
  let number := fun name => do
    let value ← parseNat (← read name)
    if value ≥ 2^64 then throw s!"{name} exceeds u64"
    pure value
  let parse : Except String Boundary := do
    for name in ["rate_bps", "pfc_monitor", "paused_priorities", "departure_time_ns",
                 "egress_link", "ready_time_ns", "next_node", "initial_packet_priority"] do
      unless (← read name).isEmpty do throw s!"unexpected {name} on FIFO boundary row"
    let sequence ← if kind == .checkpointArrival then do
        unless (← number "event_phase") = 0 do throw "checkpoint arrival must have phase zero"
        pure (some (← number "event_origin_sequence"))
      else do
        unless (← read "event_phase").isEmpty && (← read "event_origin_sequence").isEmpty do
          throw "external departure carries only its time and sender"
        pure none
    let packet : Packet := { payload := ← number "payload", flow := ← number "flow_id",
                             sizeBytes := ← number "size_bytes", priority := ← number "pfc_priority" }
    unless packet.priority < 8 && packet.sizeBytes > 0 do throw "invalid FIFO boundary packet"
    pure { kind, sequence, packet, line
           sender := ← number "event_origin_node", time := ← number "time_ns"
           receiver := (← number "node_id", ← number "queue_id"), link := ← number "ingress_link"
           propagation := ← number "propagation_ns" }
  parse.mapError fun error => s!"line {line}: {error}"

inductive Record
  | fifo (row : Row)
  | boundary (row : Boundary)
  -- The TailDrop companion uses the same wire format on a non-FIFO fabric.
  | serviceQueue (row : Row)
  | selection (key : DaysExecutor.EventKey) (id : QueueId) (payload : Nat)

def parseCsv (content : String) (allowEmpty : Bool := false) : Except String (List Record) :=
  parseCsvRows content
    ["time_ns", "event_phase", "event_origin_node", "event_origin_sequence", "kind", "node_id",
     "queue_id", "rate_bps", "pfc_monitor", "payload", "flow_id", "size_bytes",
     "pfc_priority", "paused_priorities", "departure_time_ns", "egress_link",
     "ready_time_ns", "ingress_link", "next_node", "propagation_ns",
     "initial_packet_priority"]
    (allowEmpty := allowEmpty) fun line idx fields => do
      match ← getField idx fields "kind" with
      | "external_depart" => .boundary <$> parseBoundary line idx fields .externalDepart
      | "external_drop" => .boundary <$> parseBoundary line idx fields .externalDrop
      | "checkpoint_arrival" => .boundary <$> parseBoundary line idx fields .checkpointArrival
      | "SP" | "DRR" | "WRR" | "WFQ" => .serviceQueue <$> parseRow line idx fields
      | "select" =>
        let number := fun name => do parseNat (← getField idx fields name)
        return .selection (← WfqLog.parseKey .select idx fields)
          (← number "node_id", ← number "queue_id") (← number "payload")
      | _ => .fifo <$> parseRow line idx fields

structure Queue where
  rate : Nat
  monitor : Bool
  waiting : List Packet := []
  high : List Packet := []
  trimming : Bool := false
  inService : Option (Packet × Nat) := none
  pauses : Std.HashMap Nat WfqLog.PauseState := {}
  /-- Timestamp and source line of a pending service decision, including an imported TxReady. -/
  decision : Option (Nat × Nat) := none

def Queue.isPaused (q : Queue) (priority : Nat) : Bool :=
  (q.pauses.getD priority (.controllers [])).paused

def Queue.firstEligible (q : Queue) : Option Packet :=
  q.high.head?.orElse fun _ => q.waiting.find? fun packet => !q.isPaused packet.priority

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
  high : Bool := false
  /-- The first observed class from a monitor or an imported packet descriptor. -/
  priority : Option Nat := none
  visited : Std.HashSet Nat := {}
  releaseTime : Option Nat := none

abbrev Payloads := Std.HashMap Nat PayloadHistory

/-- Timed rows at unmonitored queues have a zero placeholder. For a packet already resident
there, the writer separately exports the actual class from its checkpoint descriptor. -/
private def knownPriority (row : Row) (packet : Packet) : Option Nat :=
  if row.monitor then some packet.priority else row.initialPriority

def trackPayload (payloads : Payloads) (row : Row) : Except String Payloads := do
  let some p := row.packet | return payloads
  match row.kind with
  | .initialQueued | .initialInService | .enqueue =>
    let prior := payloads.get? p.payload
    let history := prior.getD { flow := p.flow, sizeBytes := p.sizeBytes }
    require row.line (!history.high || (row.high && !row.trimmed))
      s!"FIFO payload {p.payload} left the high class or was trimmed twice"
    require row.line (p.flow = history.flow && (row.trimmed || p.sizeBytes = history.sizeBytes))
      s!"FIFO payload {p.payload} changed flow or size"
    let priority := knownPriority row p
    if let some observed := priority then
      require row.line (history.priority.all (· = observed))
        s!"FIFO payload {p.payload} changed PFC class across hops"
    if prior.isSome then
      require row.line (row.kind == .enqueue && history.releaseTime.any (· ≤ row.key.timeNs))
        s!"FIFO payload {p.payload} still occupies another queue"
    require row.line (!history.visited.contains row.id.1)
      s!"FIFO payload {p.payload} revisits switch {row.id.1}"
    return payloads.insert p.payload { history with
      high := row.high
      sizeBytes := p.sizeBytes
      priority := priority.orElse (fun _ => history.priority)
      visited := history.visited.insert row.id.1
      releaseTime := row.departure }
  | .schedule =>
    -- The local queue replay has already matched this packet to its admission.
    let some history := payloads.get? p.payload
      | throw s!"line {row.line}: FIFO payload {p.payload} has no admission"
    return payloads.insert p.payload { history with releaseTime := row.departure }
  | .initial | .depart => return payloads

def checkConfig (q : Queue) (row : Row) : Except String Unit := do
  require row.line (!row.high || q.trimming) "high FIFO without a trim declaration"
  require row.line (q.rate = row.rate && q.monitor = row.monitor)
    "FIFO queue configuration changed"

def initial (queues : Std.HashMap QueueId Queue) (row : Row) :
    Except String (Std.HashMap QueueId Queue) := do
  if row.kind = .initial then
    require row.line (!queues.contains row.id) "duplicate FIFO initial row"
    let pauses := row.paused.foldl (fun states priority => states.insert priority .pausedAtStart)
      ({} : Std.HashMap Nat WfqLog.PauseState)
    let decision := row.readyTime.map (fun time => (time, row.line))
    return queues.insert row.id { rate := row.rate, monitor := row.monitor, trimming := row.trimSize.isSome, pauses, decision }
  let some q := queues.get? row.id | throw s!"line {row.line}: missing FIFO initial row"
  checkConfig q row
  require row.line row.paused.isEmpty "FIFO initial packet repeats the paused set"
  let packet ← requireSome row.line "packet" row.packet
  if row.kind = .initialInService then
    require row.line q.inService.isNone "multiple FIFO packets in service"
    let due ← requireSome row.line "departure_time_ns" row.departure
    return queues.insert row.id { q with inService := some (packet, due) }
  if row.high then return queues.insert row.id { q with high := q.high ++ [packet] }
  return queues.insert row.id { q with waiting := q.waiting ++ [packet] }

def step (q : Queue) (row : Row) : Except String Queue := do
  checkConfig q row
  require row.line (row.paused = (List.range 8).filter q.isPaused)
    "FIFO paused priorities disagree with the PFC certificate"
  let packet ← requireSome row.line "packet" row.packet
  let time := row.key.timeNs
  match row.kind with
  | .enqueue =>
    let decision := q.requestService time row.line
    if row.high then return { q with high := q.high ++ [packet], decision }
    return { q with waiting := q.waiting ++ [packet], decision }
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
    let q := if q.high.isEmpty then { q with waiting := q.waiting.erase head }
      else { q with high := q.high.drop 1 }
    return { q with inService := some (packet, due), decision := none }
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
private def replay (rows : List Row) (pfc : Option (List PfcLog.Row)) : Except String Unit := do
  let (initialRows, timed) := rows.span (·.kind.isInitial)
  let mut queues ← initialRows.foldlM initial {}
  for (id, q) in queues do
    if let some (_, line) := q.decision then
      require line (q.inService.isNone && (!q.waiting.isEmpty || !q.high.isEmpty))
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

/-- One observed outgoing link, with its immutable owner and propagation delay. -/
private structure Link where
  sender : Nat
  propagation : Nat
  deriving BEq

/-- A completed transmission supplies one delivery. A checkpoint may instead supply an
already-in-flight arrival. Recipient queue slots are available on the boundary witnesses. -/
private structure Delivery where
  sender : Nat
  receiver : Nat
  queueSlot : Option Nat
  arrivalTime : Nat
  sequence : Option Nat
  packet : Packet
  boundary : Option Boundary

private abbrev Deliveries := Std.HashMap (Nat × Nat) Delivery

/-- The ingress counted by a PFC monitor is the physical link on which this packet reached the
queue. A drain counts the same ingress even for a packet already waiting in the checkpoint. -/
private def checkThresholdLinks (rows : List Row) (pfc : List PfcLog.Row)
    (links : Std.HashMap Nat Link) : Except String Unit := do
  if pfc.isEmpty then return
  let mut ingresses : Std.HashMap (QueueId × Nat) Nat := {}
  let mut events : Std.TreeMap DaysExecutor.EventKey Row := {}
  for row in rows do
    if let some packet := row.packet then
      if let some link := row.ingress then ingresses := ingresses.insert (row.id, packet.payload) link
    unless row.kind.isInitial do events := events.insert row.key row
  for threshold in pfc do
    if threshold.kind == .threshold then
      if let some fifo := events.get? threshold.key then
        let packet ← requireSome fifo.line "packet" fifo.packet
        if fifo.kind == .enqueue then
          if let some owner := links.get? threshold.controlledLink then
            require threshold.srcLine (owner.sender = fifo.key.originNode)
              s!"PFC ingress link {threshold.controlledLink} belongs to node {owner.sender}, but FIFO payload {packet.payload} arrived from node {fifo.key.originNode}"
        require threshold.srcLine (ingresses.get? (fifo.id, packet.payload) = some threshold.controlledLink)
          s!"PFC threshold names the wrong ingress link for FIFO payload {packet.payload}"

/-- Pair each enqueue with a single sending hop. Index departures before consuming them because
a zero-propagation phase-0 arrival precedes its sibling phase-1 completion in canonical order. -/
private def checkHops (rows : List Row) (boundaries : List Boundary) (pfc : List PfcLog.Row) :
    Except String Unit := do
  let mut egresses : Std.HashMap QueueId Nat := {}
  let mut trimSizes : Std.HashMap QueueId Nat := {}
  let mut fifoSenders : Std.HashSet Nat := {}
  let mut links : Std.HashMap Nat Link := {}
  let mut classes : Std.HashMap Nat Nat := {}
  let mut lastHop : Std.HashMap Nat QueueId := {}
  let mut deliveries : Deliveries := {}
  let mut arrivals : Array Row := #[]
  for row in rows do
    match row.kind with
    | .initial =>
      let egress ← requireSome row.line "egress_link" row.egress
      let propagation ← requireSome row.line "propagation_ns" row.propagation
      links := links.insert egress { sender := row.id.1, propagation }
      if let some size := row.trimSize then trimSizes := trimSizes.insert row.id size
      fifoSenders := fifoSenders.insert row.id.1
      egresses := egresses.insert row.id egress
    | _ =>
      let packet ← requireSome row.line "packet" row.packet
      if let some priority := knownPriority row packet then classes := classes.insert packet.payload priority
      if row.kind.isInitial then lastHop := lastHop.insert packet.payload row.id
      if row.kind == .enqueue then arrivals := arrivals.push row
      if row.kind == .depart then
        let egress ← requireSome row.line "declared FIFO egress" (egresses.get? row.id)
        let link ← requireSome row.line "declared FIFO link" (links.get? egress)
        let receiver ← requireSome row.line "next_node" row.nextNode
        let arrivalTime := row.key.timeNs + link.propagation
        let sequence := row.key.originSeq + 1
        require row.line (arrivalTime < 2^64 && sequence < 2^64)
          "FIFO transmission's remote arrival exceeds event-key bounds"
        deliveries := deliveries.insert (egress, packet.payload)
          { sender := link.sender, receiver, queueSlot := none, arrivalTime,
            sequence := some sequence, packet, boundary := none }
  let fifoLinks := links
  let mut externalCompletions : Std.HashSet (Nat × Nat) := {}
  for b in boundaries do
    let isCheckpoint := b.kind == .checkpointArrival
    require b.line (egresses.contains b.receiver)
      s!"FIFO boundary witness names undeclared queue {b.receiver}"
    require b.line (isCheckpoint || (!fifoLinks.contains b.link && !fifoSenders.contains b.sender))
      "external departure claims a FIFO sender or egress link"
    unless isCheckpoint do
      require b.line (!externalCompletions.contains (b.link, b.time))
        s!"two external transmissions complete on link {b.link} at {b.time} ns"
      externalCompletions := externalCompletions.insert (b.link, b.time)
    if isCheckpoint && fifoSenders.contains b.sender then
      require b.line (fifoLinks.contains b.link)
        s!"checkpoint arrival from FIFO node {b.sender} names undeclared egress link {b.link}"
    let link : Link := { sender := b.sender, propagation := b.propagation }
    require b.line ((links.get? b.link).all (· == link))
      s!"boundary sender or propagation disagrees with link {b.link}"
    links := links.insert b.link link
    require b.line ((classes.get? b.packet.payload).all (· = b.packet.priority))
      s!"FIFO boundary payload {b.packet.payload} changed PFC class"
    classes := classes.insert b.packet.payload b.packet.priority
    let id := (b.link, b.packet.payload)
    require b.line (!deliveries.contains id) s!"duplicate delivery evidence for FIFO payload {b.packet.payload}"
    let arrivalTime := if isCheckpoint then b.time else b.time + b.propagation
    require b.line (arrivalTime < 2^64) "FIFO boundary arrival exceeds event-key bounds"
    deliveries := deliveries.insert id
      { sender := b.sender, receiver := b.receiver.1, queueSlot := some b.receiver.2,
        packet := b.packet, sequence := b.sequence, arrivalTime, boundary := some b }
  checkThresholdLinks rows pfc links
  let mut used : Std.HashSet (Nat × Nat) := {}
  for row in arrivals.qsort (fun a b => decide (a.key < b.key)) do
    let packet ← requireSome row.line "packet" row.packet
    let ingress ← requireSome row.line "ingress_link" row.ingress
    require row.line (row.key.timeNs < 2^64 && row.key.originSeq < 2^64 && row.key.originNode < 2^64)
      "FIFO arrival exceeds event-key bounds"
    let id := (ingress, packet.payload)
    let some source := deliveries.get? id
      | throw s!"line {row.line}: FIFO arrival of payload {packet.payload} has no transmission on ingress link {ingress}"
    require row.line (!used.contains id) s!"FIFO transmission of payload {packet.payload} already delivered"
    require row.line (source.sender = row.key.originNode && source.receiver = row.id.1 &&
      source.queueSlot.all (· = row.id.2))
      s!"FIFO arrival of payload {packet.payload} disagrees with its sender or receiver"
    require row.line (source.arrivalTime = row.key.timeNs && source.sequence.all (· = row.key.originSeq))
      s!"FIFO arrival of payload {packet.payload} disagrees with its transmission's arrival key"
    let size := if row.trimmed then min source.packet.sizeBytes (trimSizes.getD row.id 0)
      else source.packet.sizeBytes
    require row.line (source.packet.flow = packet.flow && size = packet.sizeBytes)
      s!"FIFO arrival of payload {packet.payload} disagrees with its transmitted flow or size"
    let priorLink := (lastHop.get? packet.payload).bind egresses.get?
    match source.boundary with
    | none =>
      require row.line (priorLink = some ingress)
        s!"FIFO arrival of payload {packet.payload} does not come from its preceding hop"
    | some b =>
      require row.line (b.kind != .externalDrop)
        s!"FIFO enqueue of payload {packet.payload} cannot consume external_drop witness"
      if let some previous := priorLink then
        require row.line (b.kind != .checkpointArrival)
          s!"checkpoint arrival reuses previously observed FIFO payload {packet.payload}"
        let prior ← requireSome row.line "previous FIFO transmission" (deliveries.get? (previous, packet.payload))
        require row.line (!fifoSenders.contains prior.receiver)
          s!"external departure bypasses the preceding FIFO transmission of payload {packet.payload}"
        -- Each hidden link serializes a positive-sized packet for at least one nanosecond.
        let minTransmissions := if prior.receiver = b.sender then 1 else 2
        let earliest := prior.arrivalTime + minTransmissions
        require row.line (earliest ≤ b.time)
          s!"external departure of payload {packet.payload} at {b.time} ns precedes its earliest possible time {earliest} ns"
    used := used.insert id
    lastHop := lastHop.insert packet.payload row.id
  for b in boundaries do
    match b.kind with
    | .externalDepart | .checkpointArrival =>
      require b.line (used.contains (b.link, b.packet.payload))
        s!"unused FIFO boundary witness for payload {b.packet.payload}"
    | .externalDrop =>
      require b.line (!used.contains (b.link, b.packet.payload))
        s!"FIFO external_drop witness for payload {b.packet.payload} was enqueued"
      if let some previous := (lastHop.get? b.packet.payload).bind egresses.get? then
        let prior ← requireSome b.line "previous FIFO transmission"
          (deliveries.get? (previous, b.packet.payload))
        require b.line (!fifoSenders.contains prior.receiver)
          s!"external departure bypasses the preceding FIFO transmission of payload {b.packet.payload}"
        let minTransmissions := if prior.receiver = b.sender then 1 else 2
        let earliest := prior.arrivalTime + minTransmissions
        require b.line (earliest ≤ b.time)
          s!"external departure of payload {b.packet.payload} at {b.time} ns precedes its earliest possible time {earliest} ns"

def checkRows (records : List Record) (pfc : Option (List PfcLog.Row)) : Except String Unit := do
  let mut rows := []
  let mut boundaries := []
  for record in records do
    match record with
    | .fifo row =>
      require row.line boundaries.isEmpty "FIFO queue row after boundary witnesses"
      rows := row :: rows
    | .boundary witness => boundaries := witness :: boundaries
    | _ => throw "non-FIFO service witnesses require TailDrop replay"
  let orderedRows := rows.reverse
  replay orderedRows pfc
  checkHops orderedRows boundaries.reverse (pfc.getD [])

end LeanGuard.Days.MechanismEventLog.FifoLog
