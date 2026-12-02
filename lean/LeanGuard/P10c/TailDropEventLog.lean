import DaysExecutor.Event
import LeanGuard.P10c.FifoEventLog
import LeanGuard.P10c.MechanismEventLog

namespace LeanGuard.P10c.MechanismEventLog.TailDropLog

open LeanGuard.Shared

def u64Bound : Nat := 2 ^ 64

abbrev QueueId := Nat × Nat
abbrev IngressId := QueueId × Nat × Nat

inductive Policy
  | taildrop (capacityPackets : Nat)
  | ecnRamp (capacityBytes : Nat)
  deriving DecidableEq, Repr

inductive Disposition
  | admit
  | drop
  deriving DecidableEq, Repr

def Disposition.label : Disposition → String
  | .admit => "admit"
  | .drop => "drop"

inductive RowKind
  | queue
  | pfcIngress
  | arrival
  | drain
  | finalWaiting
  | queueFinal
  | switchFinal
  deriving DecidableEq, Repr

def parseRowKind : String → Except String RowKind
  | "queue" => pure .queue
  | "pfc_ingress" => pure .pfcIngress
  | "arrival" => pure .arrival
  | "drain" => pure .drain
  | "final_waiting" => pure .finalWaiting
  | "queue_final" => pure .queueFinal
  | "switch_final" => pure .switchFinal
  | other => throw s!"invalid TailDrop row kind: '{other}'"

def parseDisposition : String → Except String Disposition
  | "admit" => pure .admit
  | "drop" => pure .drop
  | other => throw s!"invalid TailDrop disposition: '{other}'"

def isValidTrafficPacketKind : String → Bool
  | "data" | "feedback" | "tcp_data" | "tcp_ack" | "dcqcn_cnp" | "roce_data" | "roce_ack"
  | "roce_nack" => true
  | _ => false

structure QueueDecl where
  id : QueueId
  policy : Policy
  monitor : Bool
  line : Nat

structure PfcIngressDecl where
  id : IngressId
  xoffBytes : Nat
  bufferCapacityBytes : Nat
  line : Nat

structure TimedRow where
  key : DaysExecutor.EventKey
  isDrain : Bool
  id : QueueId
  ingressLink : Nat
  pfcPriority : Nat
  payload : Nat
  flow : Nat
  packetKind : String
  sizeBytes : Nat
  disposition : Option Disposition
  line : Nat

structure FinalWaitingRow where
  id : QueueId
  payload : Nat
  flow : Nat
  packetKind : String
  sizeBytes : Nat
  line : Nat

structure QueueFinalRow where
  id : QueueId
  waitingPackets : Nat
  waitingBytes : Nat
  line : Nat

structure SwitchFinalRow where
  nodeId : Nat
  arrivedPackets : Nat
  droppedPackets : Nat
  line : Nat

inductive Record
  | queue (decl : QueueDecl)
  | pfcIngress (decl : PfcIngressDecl)
  | timed (row : TimedRow)
  | finalWaiting (row : FinalWaitingRow)
  | queueFinal (row : QueueFinalRow)
  | switchFinal (row : SwitchFinalRow)

private def requireEmpty (idx : Std.HashMap String Nat) (fields : Array String)
    (names : List String) : Except String Unit := do
  for name in names do
    unless (← getField idx fields name).isEmpty do
      throw s!"unexpected non-empty column '{name}'"

private def parseU64 (idx : Std.HashMap String Nat) (fields : Array String) (name : String) :
    Except String Nat := do
  let v ← parseNat (← getField idx fields name)
  if v ≥ u64Bound then
    throw s!"{name} exceeds u64"
  pure v

private def parseEventKey (idx : Std.HashMap String Nat) (fields : Array String) :
    Except String DaysExecutor.EventKey := do
  pure
    { timeNs := ← parseU64 idx fields "time_ns"
      phase := ← parseU64 idx fields "event_phase"
      originNode := ← parseU64 idx fields "event_origin_node"
      originSeq := ← parseU64 idx fields "event_origin_sequence" }

private def parseRecord (line : Nat) (idx : Std.HashMap String Nat) (fields : Array String) :
    Except String Record := do
  let read := getField idx fields
  let parse : Except String Record := do
    let kind ← parseRowKind (← read "kind")
    match kind with
    | .queue =>
      requireEmpty idx fields
        ["time_ns", "event_phase", "event_origin_node", "event_origin_sequence",
         "ingress_link", "pfc_priority", "xoff_bytes", "buffer_capacity_bytes",
         "payload", "flow_id", "packet_kind", "size_bytes", "disposition",
         "final_arrived_packets", "final_dropped_packets",
         "final_waiting_packets", "final_waiting_bytes"]
      let nodeId ← parseU64 idx fields "node_id"
      let queueId ← parseU64 idx fields "queue_id"
      let monitor ← parseBit (← read "pfc_monitor")
      let policy ← match ← read "policy" with
        | "taildrop" =>
          requireEmpty idx fields ["capacity_bytes"]
          pure (.taildrop (← parseU64 idx fields "capacity_packets"))
        | "ecn_ramp" =>
          requireEmpty idx fields ["capacity_packets"]
          let cap ← parseU64 idx fields "capacity_bytes"
          if cap = 0 then throw "ECN ramp capacity_bytes must be positive"
          pure (.ecnRamp cap)
        | other => throw s!"invalid TailDrop policy: '{other}'"
      pure (.queue { id := (nodeId, queueId), policy, monitor, line })
    | .pfcIngress =>
      requireEmpty idx fields
        ["time_ns", "event_phase", "event_origin_node", "event_origin_sequence",
         "policy", "capacity_packets", "capacity_bytes", "pfc_monitor",
         "payload", "flow_id", "packet_kind", "size_bytes", "disposition",
         "final_arrived_packets", "final_dropped_packets",
         "final_waiting_packets", "final_waiting_bytes"]
      let nodeId ← parseU64 idx fields "node_id"
      let queueId ← parseU64 idx fields "queue_id"
      let ingressLink ← parseU64 idx fields "ingress_link"
      let prio ← parseU64 idx fields "pfc_priority"
      unless prio < 8 do throw "invalid PFC priority"
      let xoff ← parseU64 idx fields "xoff_bytes"
      let cap ← parseU64 idx fields "buffer_capacity_bytes"
      unless xoff > 0 && xoff ≤ cap do throw "invalid PFC ingress thresholds"
      pure (.pfcIngress
        { id := ((nodeId, queueId), ingressLink, prio)
          xoffBytes := xoff
          bufferCapacityBytes := cap
          line })
    | .arrival | .drain =>
      let isDrain := kind == .drain
      requireEmpty idx fields
        ["policy", "capacity_packets", "capacity_bytes", "pfc_monitor",
         "xoff_bytes", "buffer_capacity_bytes",
         "final_arrived_packets", "final_dropped_packets",
         "final_waiting_packets", "final_waiting_bytes"]
      let key ← parseEventKey idx fields
      let nodeId ← parseU64 idx fields "node_id"
      let queueId ← parseU64 idx fields "queue_id"
      let ingressLink ← parseU64 idx fields "ingress_link"
      let prio ← parseU64 idx fields "pfc_priority"
      unless prio < 8 do throw "invalid PFC priority"
      let payload ← parseU64 idx fields "payload"
      let flow ← parseU64 idx fields "flow_id"
      let packetKind ← read "packet_kind"
      unless isValidTrafficPacketKind packetKind do
        throw s!"invalid packet_kind for TailDrop event: '{packetKind}'"
      let sizeBytes ← parseU64 idx fields "size_bytes"
      if sizeBytes = 0 then throw "packet size_bytes must be positive"
      let disposition ← if isDrain then do
          requireEmpty idx fields ["disposition"]
          unless key.phase = 2 do throw "TailDrop drain must have event_phase 2"
          unless key.originNode = nodeId do throw "TailDrop drain origin_node must equal node_id"
          pure none
        else do
          unless key.phase = 0 do throw "TailDrop arrival must have event_phase 0"
          some <$> parseDisposition (← read "disposition")
      pure (.timed
        { key, isDrain, id := (nodeId, queueId), ingressLink, pfcPriority := prio,
          payload, flow, packetKind, sizeBytes, disposition, line })
    | .finalWaiting =>
      requireEmpty idx fields
        ["time_ns", "event_phase", "event_origin_node", "event_origin_sequence",
         "policy", "capacity_packets", "capacity_bytes", "pfc_monitor",
         "ingress_link", "pfc_priority", "xoff_bytes", "buffer_capacity_bytes",
         "disposition", "final_arrived_packets", "final_dropped_packets",
         "final_waiting_packets", "final_waiting_bytes"]
      let nodeId ← parseU64 idx fields "node_id"
      let queueId ← parseU64 idx fields "queue_id"
      let payload ← parseU64 idx fields "payload"
      let flow ← parseU64 idx fields "flow_id"
      let packetKind ← read "packet_kind"
      unless isValidTrafficPacketKind packetKind do
        throw s!"invalid packet_kind for final_waiting: '{packetKind}'"
      let sizeBytes ← parseU64 idx fields "size_bytes"
      if sizeBytes = 0 then throw "final_waiting size_bytes must be positive"
      pure (.finalWaiting { id := (nodeId, queueId), payload, flow, packetKind, sizeBytes, line })
    | .queueFinal =>
      requireEmpty idx fields
        ["time_ns", "event_phase", "event_origin_node", "event_origin_sequence",
         "policy", "capacity_packets", "capacity_bytes", "pfc_monitor",
         "ingress_link", "pfc_priority", "xoff_bytes", "buffer_capacity_bytes",
         "payload", "flow_id", "packet_kind", "size_bytes", "disposition",
         "final_arrived_packets", "final_dropped_packets"]
      let nodeId ← parseU64 idx fields "node_id"
      let queueId ← parseU64 idx fields "queue_id"
      let waitingPackets ← parseU64 idx fields "final_waiting_packets"
      let waitingBytes ← parseU64 idx fields "final_waiting_bytes"
      pure (.queueFinal { id := (nodeId, queueId), waitingPackets, waitingBytes, line })
    | .switchFinal =>
      requireEmpty idx fields
        ["time_ns", "event_phase", "event_origin_node", "event_origin_sequence",
         "queue_id", "policy", "capacity_packets", "capacity_bytes", "pfc_monitor",
         "ingress_link", "pfc_priority", "xoff_bytes", "buffer_capacity_bytes",
         "payload", "flow_id", "packet_kind", "size_bytes", "disposition",
         "final_waiting_packets", "final_waiting_bytes"]
      let nodeId ← parseU64 idx fields "node_id"
      let arrivedPackets ← parseU64 idx fields "final_arrived_packets"
      let droppedPackets ← parseU64 idx fields "final_dropped_packets"
      pure (.switchFinal { nodeId, arrivedPackets, droppedPackets, line })
  parse.mapError fun error => s!"line {line}: {error}"

def parseCsv (content : String) : Except String (List Record) :=
  parseRows content parseRecord

private structure WaitingEntry where
  flow : Nat
  packetKind : String
  sizeBytes : Nat
  ingressLink : Nat
  pfcPriority : Nat
  deriving DecidableEq

private structure QueueState where
  policy : Policy
  monitor : Bool
  waiting : Std.HashMap Nat WaitingEntry := {}
  waitingBytes : Nat := 0
  admittedPackets : Nat := 0
  admittedBytes : Nat := 0
  droppedPackets : Nat := 0
  drainedPackets : Nat := 0
  drainedBytes : Nat := 0

private structure IngressState where
  xoffBytes : Nat
  capacityBytes : Nat
  occupancyBytes : Nat := 0
  admittedBytes : Nat := 0
  drainedBytes : Nat := 0

private def checkCompanionPfc
    (queues : Std.HashMap QueueId QueueState)
    (ingresses : Std.HashMap IngressId IngressState)
    (timed : List TimedRow)
    (pfcRows : List PfcLog.Row) : Except String Unit := do
  PfcLog.checkRows pfcRows
  let mut byKey : Std.TreeMap DaysExecutor.EventKey TimedRow := {}
  for row in timed do
    byKey := byKey.insert row.key row
  let mut matchedKeys : Std.TreeSet DaysExecutor.EventKey := {}
  for pfc in pfcRows do
    if pfc.kind == .threshold then
      let qId : QueueId := (pfc.nodeId, pfc.queueId)
      if queues.contains qId then
        let some td := byKey.get? pfc.key
          | throw s!"line {pfc.srcLine}: PFC threshold on queue {qId} has no matching TailDrop event"
        require pfc.srcLine (td.id = qId)
          s!"PFC threshold queue {qId} disagrees with TailDrop queue {td.id}"
        require pfc.srcLine (td.ingressLink = pfc.controlledLink)
          s!"PFC threshold link {pfc.controlledLink} disagrees with TailDrop ingress {td.ingressLink}"
        require pfc.srcLine (td.pfcPriority = pfc.priority)
          s!"PFC threshold priority {pfc.priority} disagrees with TailDrop priority {td.pfcPriority}"
        require pfc.srcLine (pfc.amountBytes = some td.sizeBytes)
          s!"PFC threshold bytes disagree with TailDrop size {td.sizeBytes}"
        match pfc.occupancyAction with
        | some .admit =>
          require pfc.srcLine (!td.isDrain && td.disposition == some .admit)
            s!"PFC threshold admit at key {pfc.key.timeNs} must join an admitted TailDrop arrival"
        | some .drain =>
          require pfc.srcLine td.isDrain
            s!"PFC threshold drain at key {pfc.key.timeNs} must join a TailDrop drain"
        | none =>
          throw s!"line {pfc.srcLine}: PFC threshold missing occupancy action"
        matchedKeys := matchedKeys.insert pfc.key
  for row in timed do
    let isMonitoredEvent :=
      ingresses.contains (row.id, row.ingressLink, row.pfcPriority) &&
      (row.isDrain || row.disposition == some .admit)
    if isMonitoredEvent then
      require row.line (matchedKeys.contains row.key)
        s!"monitored TailDrop event for payload {row.payload} on queue {row.id} lacks matching PFC threshold row"

private def checkCompanionFifo
    (queues : Std.HashMap QueueId QueueState)
    (timed : List TimedRow)
    (fifoRecords : List FifoLog.Record)
    (pfc : Option (List PfcLog.Row)) : Except String Unit := do
  FifoLog.checkRows fifoRecords pfc
  let mut fifoQueues : Std.HashSet QueueId := {}
  let mut fifoEvents : Std.TreeMap DaysExecutor.EventKey FifoLog.Row := {}
  for rec in fifoRecords do
    if let .fifo row := rec then
      if row.kind == .initial then
        fifoQueues := fifoQueues.insert row.id
      else if row.kind == .enqueue || row.kind == .schedule then
        fifoEvents := fifoEvents.insert row.key row
  let mut tdByKey : Std.TreeMap DaysExecutor.EventKey TimedRow := {}
  for row in timed do
    tdByKey := tdByKey.insert row.key row
  for rec in fifoRecords do
    if let .fifo frow := rec then
      if (frow.kind == .enqueue || frow.kind == .schedule) && queues.contains frow.id then
        let some td := tdByKey.get? frow.key
          | throw s!"line {frow.line}: FIFO event on queue {frow.id} has no matching TailDrop event"
        let some pkt := frow.packet
          | throw s!"line {frow.line}: FIFO event missing packet"
        require frow.line (td.id = frow.id && td.payload = pkt.payload && td.flow = pkt.flow &&
            td.sizeBytes = pkt.sizeBytes && td.pfcPriority = pkt.priority)
          s!"FIFO event for payload {pkt.payload} disagrees with TailDrop event at line {td.line}"
        if frow.kind == .enqueue then
          require frow.line (!td.isDrain && td.disposition == some .admit)
            s!"FIFO enqueue for payload {pkt.payload} does not join an admitted TailDrop arrival"
          require frow.line (frow.ingress = some td.ingressLink)
            s!"FIFO enqueue ingress disagrees with TailDrop ingress {td.ingressLink}"
        else
          require frow.line td.isDrain
            s!"FIFO schedule for payload {pkt.payload} does not join a TailDrop drain"
  for row in timed do
    if fifoQueues.contains row.id then
      if row.isDrain then
        let some frow := fifoEvents.get? row.key
          | throw s!"line {row.line}: TailDrop drain for payload {row.payload} missing in FIFO certificate"
        require row.line (frow.kind == .schedule)
          s!"TailDrop drain for payload {row.payload} joined non-schedule FIFO row"
      else if row.disposition == some .admit then
        let some frow := fifoEvents.get? row.key
          | throw s!"line {row.line}: TailDrop admit for payload {row.payload} missing in FIFO certificate"
        require row.line (frow.kind == .enqueue)
          s!"TailDrop admit for payload {row.payload} joined non-enqueue FIFO row"
      else
        require row.line (!fifoEvents.contains row.key)
          s!"dropped TailDrop arrival for payload {row.payload} appears in FIFO certificate"

def checkRows
    (records : List Record)
    (pfc : Option (List PfcLog.Row))
    (fifo : Option (List FifoLog.Record)) : Except String Unit := do
  let mut queues : Std.HashMap QueueId QueueState := {}
  let mut ingresses : Std.HashMap IngressId IngressState := {}
  let mut timedRev : List TimedRow := []
  let mut finalWaitingsRev : List FinalWaitingRow := []
  let mut queueFinalsRev : List QueueFinalRow := []
  let mut switchFinalsRev : List SwitchFinalRow := []
  -- Part 0 = declarations, 1 = timed events, 2 = final reconciliation.
  let mut part : Nat := 0
  for rec in records do
    match rec with
    | .queue decl =>
      require decl.line (part = 0) "TailDrop queue declaration after timed or final rows"
      require decl.line (!queues.contains decl.id) s!"duplicate TailDrop queue declaration {decl.id}"
      queues := queues.insert decl.id { policy := decl.policy, monitor := decl.monitor }
    | .pfcIngress decl =>
      require decl.line (part = 0) "TailDrop pfc_ingress declaration after timed or final rows"
      let some q := queues.get? decl.id.1
        | throw s!"line {decl.line}: pfc_ingress references undeclared queue {decl.id.1}"
      require decl.line q.monitor
        s!"pfc_ingress declared for queue {decl.id.1} with pfc_monitor = 0"
      require decl.line (!ingresses.contains decl.id)
        s!"duplicate TailDrop pfc_ingress declaration {decl.id}"
      ingresses := ingresses.insert decl.id
        { xoffBytes := decl.xoffBytes, capacityBytes := decl.bufferCapacityBytes }
    | .timed row =>
      require row.line (part ≤ 1) "TailDrop timed event after final reconciliation rows"
      part := 1
      timedRev := row :: timedRev
    | .finalWaiting row =>
      part := 2
      finalWaitingsRev := row :: finalWaitingsRev
    | .queueFinal row =>
      part := 2
      queueFinalsRev := row :: queueFinalsRev
    | .switchFinal row =>
      part := 2
      switchFinalsRev := row :: switchFinalsRev

  let timed := timedRev.reverse
  let finalWaitings := finalWaitingsRev.reverse
  let queueFinals := queueFinalsRev.reverse
  let switchFinals := switchFinalsRev.reverse

  if queues.isEmpty then
    throw "TailDrop certificate declares no switch queues"
  let arrivalCount := timed.foldl (fun acc r => if r.isDrain then acc else acc + 1) 0
  if arrivalCount = 0 then
    throw "TailDrop certificate contains zero arrival rows"

  let mut anyMonitor := false
  for (_, q) in queues do
    if q.monitor then anyMonitor := true
  if anyMonitor && pfc.isNone then
    throw "TailDrop certificate has a PFC-monitored queue: pass --pfc <pfc.csv>"

  let mut prevKey : Option DaysExecutor.EventKey := none
  let mut droppedPayloads : Std.HashSet Nat := {}
  let mut payloadMeta : Std.HashMap Nat (Nat × String × Nat) := {}
  let mut visitedQueues : Std.HashSet (QueueId × Nat) := {}

  for row in timed do
    if let some prev := prevKey then
      require row.line (prev < row.key)
        s!"TailDrop events not in strictly increasing EventKey order at {row.key.timeNs} ns"
    prevKey := some row.key

    let some q := queues.get? row.id
      | throw s!"line {row.line}: TailDrop event references undeclared queue {row.id}"
    require row.line (q.monitor || row.pfcPriority = 0)
      s!"unmonitored queue {row.id} has nonzero pfc_priority {row.pfcPriority}"

    let pktMeta := (row.flow, row.packetKind, row.sizeBytes)
    if let some prior := payloadMeta.get? row.payload then
      require row.line (prior = pktMeta)
        s!"payload {row.payload} changed flow, packet_kind, or size_bytes across events"
    else
      payloadMeta := payloadMeta.insert row.payload pktMeta

    let ingId : IngressId := (row.id, row.ingressLink, row.pfcPriority)
    if !row.isDrain then
      require row.line (!droppedPayloads.contains row.payload)
        s!"dropped payload {row.payload} arrived again at queue {row.id}"
      require row.line (!visitedQueues.contains (row.id, row.payload))
        s!"payload {row.payload} arrived twice at queue {row.id}"
      let observed ← requireSome row.line "disposition" row.disposition

      let pfcOverflow :=
        match ingresses.get? ingId with
        | some ing =>
          ing.occupancyBytes + row.sizeBytes ≥ u64Bound ||
            ing.occupancyBytes + row.sizeBytes > ing.capacityBytes
        | none => false

      let (expected, reason) ←
        if pfcOverflow then
          pure (Disposition.drop, "PFC ingress byte capacity overflow")
        else
          match q.policy with
          | .taildrop capPackets =>
            require row.line (q.waiting.size + 1 < u64Bound)
              "TailDrop waiting packet count overflows u64"
            if q.waitingBytes + row.sizeBytes ≥ u64Bound then
              pure (Disposition.drop, "u64 byte-sum overflow")
            else if capPackets != 0 && q.waiting.size + 1 > capPackets then
              pure (Disposition.drop, s!"packet capacity {capPackets} exceeded")
            else
              pure (Disposition.admit, "within packet and byte limits")
          | .ecnRamp capBytes =>
            if q.waitingBytes + row.sizeBytes ≥ u64Bound then
              pure (Disposition.drop, "u64 byte-sum overflow")
            else if q.waitingBytes + row.sizeBytes > capBytes then
              pure (Disposition.drop, s!"ECN byte capacity {capBytes} exceeded")
            else
              pure (Disposition.admit, "within ECN byte capacity")

      require row.line (observed = expected)
        s!"TailDrop disposition mismatch at queue {row.id} for payload {row.payload}: observed {observed.label}, expected {expected.label} ({reason})"

      match observed with
      | .admit =>
        let entry : WaitingEntry :=
          { flow := row.flow
            packetKind := row.packetKind
            sizeBytes := row.sizeBytes
            ingressLink := row.ingressLink
            pfcPriority := row.pfcPriority }
        let qNext : QueueState :=
          { q with
            waiting := q.waiting.insert row.payload entry
            waitingBytes := q.waitingBytes + row.sizeBytes
            admittedPackets := q.admittedPackets + 1
            admittedBytes := q.admittedBytes + row.sizeBytes }
        queues := queues.insert row.id qNext
        visitedQueues := visitedQueues.insert (row.id, row.payload)
        if let some ing := ingresses.get? ingId then
          ingresses := ingresses.insert ingId
            { ing with
              occupancyBytes := ing.occupancyBytes + row.sizeBytes
              admittedBytes := ing.admittedBytes + row.sizeBytes }
      | .drop =>
        droppedPayloads := droppedPayloads.insert row.payload
        queues := queues.insert row.id { q with droppedPackets := q.droppedPackets + 1 }
    else
      require row.line (!droppedPayloads.contains row.payload)
        s!"drain of dropped payload {row.payload} at queue {row.id}"
      let some entry := q.waiting.get? row.payload
        | throw s!"line {row.line}: drain of payload {row.payload} not waiting in queue {row.id}"
      require row.line
        (entry.flow = row.flow && entry.packetKind = row.packetKind &&
          entry.sizeBytes = row.sizeBytes && entry.ingressLink = row.ingressLink &&
          entry.pfcPriority = row.pfcPriority)
        s!"drain of payload {row.payload} at queue {row.id} disagrees with its admission"
      require row.line (q.waitingBytes ≥ row.sizeBytes)
        s!"waiting byte underflow draining payload {row.payload} at queue {row.id}"
      let qNext : QueueState :=
        { q with
          waiting := q.waiting.erase row.payload
          waitingBytes := q.waitingBytes - row.sizeBytes
          drainedPackets := q.drainedPackets + 1
          drainedBytes := q.drainedBytes + row.sizeBytes }
      queues := queues.insert row.id qNext
      if let some ing := ingresses.get? ingId then
        require row.line (ing.occupancyBytes ≥ row.sizeBytes)
          s!"PFC ingress occupancy underflow draining payload {row.payload} at {ingId}"
        ingresses := ingresses.insert ingId
          { ing with
            occupancyBytes := ing.occupancyBytes - row.sizeBytes
            drainedBytes := ing.drainedBytes + row.sizeBytes }

  -- Reconcile final waiting payloads.
  let mut seenWaiting : Std.HashSet (QueueId × Nat) := {}
  for fw in finalWaitings do
    let some q := queues.get? fw.id
      | throw s!"line {fw.line}: final_waiting references undeclared queue {fw.id}"
    require fw.line (!seenWaiting.contains (fw.id, fw.payload))
      s!"duplicate final_waiting payload {fw.payload} at queue {fw.id}"
    let some entry := q.waiting.get? fw.payload
      | throw s!"line {fw.line}: final_waiting payload {fw.payload} is not waiting in queue {fw.id}"
    require fw.line
      (entry.flow = fw.flow && entry.packetKind = fw.packetKind && entry.sizeBytes = fw.sizeBytes)
      s!"final_waiting payload {fw.payload} at queue {fw.id} disagrees with admitted descriptor"
    seenWaiting := seenWaiting.insert (fw.id, fw.payload)

  let mut totalRemaining : Nat := 0
  for (_, q) in queues do
    totalRemaining := totalRemaining + q.waiting.size
  if seenWaiting.size != totalRemaining then
    throw s!"final_waiting count ({seenWaiting.size}) disagrees with replayed waiting payloads ({totalRemaining})"

  -- Reconcile queue_final rows and conservation recurrences.
  let mut seenQueueFinals : Std.HashSet QueueId := {}
  for qf in queueFinals do
    let some q := queues.get? qf.id
      | throw s!"line {qf.line}: queue_final references undeclared queue {qf.id}"
    require qf.line (!seenQueueFinals.contains qf.id)
      s!"duplicate queue_final for queue {qf.id}"
    require qf.line (q.waiting.size + q.drainedPackets = q.admittedPackets)
      s!"packet conservation violated at queue {qf.id}"
    require qf.line (q.waitingBytes + q.drainedBytes = q.admittedBytes)
      s!"byte conservation violated at queue {qf.id}"
    require qf.line (qf.waitingPackets = q.waiting.size && qf.waitingBytes = q.waitingBytes)
      s!"queue_final at {qf.id} ({qf.waitingPackets} pkts, {qf.waitingBytes} B) disagrees with replayed state ({q.waiting.size} pkts, {q.waitingBytes} B)"
    seenQueueFinals := seenQueueFinals.insert qf.id
  if seenQueueFinals.size != queues.size then
    throw s!"missing queue_final rows: saw {seenQueueFinals.size}, expected {queues.size}"

  -- Reconcile per-switch arrival and drop totals.
  let mut switchTotals : Std.HashMap Nat (Nat × Nat) := {}
  for (qId, q) in queues do
    let (arr, drp) := switchTotals.getD qId.1 (0, 0)
    switchTotals := switchTotals.insert qId.1
      (arr + q.admittedPackets + q.droppedPackets, drp + q.droppedPackets)
  let mut seenSwitchFinals : Std.HashSet Nat := {}
  for sf in switchFinals do
    let some (expArr, expDrp) := switchTotals.get? sf.nodeId
      | throw s!"line {sf.line}: switch_final references undeclared switch {sf.nodeId}"
    require sf.line (!seenSwitchFinals.contains sf.nodeId)
      s!"duplicate switch_final for switch {sf.nodeId}"
    require sf.line (sf.arrivedPackets = expArr && sf.droppedPackets = expDrp)
      s!"switch_final at switch {sf.nodeId} (arrived={sf.arrivedPackets}, dropped={sf.droppedPackets}) disagrees with replayed counts (arrived={expArr}, dropped={expDrp})"
    seenSwitchFinals := seenSwitchFinals.insert sf.nodeId
  if seenSwitchFinals.size != switchTotals.size then
    throw s!"missing switch_final rows: saw {seenSwitchFinals.size}, expected {switchTotals.size}"

  -- Verify ingress byte conservation.
  for (ingId, ing) in ingresses do
    if ing.occupancyBytes + ing.drainedBytes != ing.admittedBytes then
      throw s!"PFC ingress byte conservation violated at {ingId}"

  -- Companion certificate cross-checks.
  if let some pfcRows := pfc then
    checkCompanionPfc queues ingresses timed pfcRows
  if let some fifoRecords := fifo then
    checkCompanionFifo queues timed fifoRecords pfc

end LeanGuard.P10c.MechanismEventLog.TailDropLog
