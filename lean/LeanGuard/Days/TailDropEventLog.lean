import DaysExecutor.Event
import LeanGuard.Days.FifoEventLog
import LeanGuard.Days.MechanismEventLog

namespace LeanGuard.Days.MechanismEventLog.TailDropLog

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
  | flow
  | arrival
  | drain
  | upstreamTx
  | finalWaiting
  | queueFinal
  | switchFinal
  deriving DecidableEq, Repr

def parseRowKind : String → Except String RowKind
  | "queue" => pure .queue
  | "pfc_ingress" => pure .pfcIngress
  | "flow" => pure .flow
  | "arrival" => pure .arrival
  | "drain" => pure .drain
  | "upstream_tx" => pure .upstreamTx
  | "final_waiting" => pure .finalWaiting
  | "queue_final" => pure .queueFinal
  | "switch_final" => pure .switchFinal
  | other => throw s!"invalid TailDrop row kind: '{other}'"

def parseDisposition : String → Except String Disposition
  | "admit" => pure .admit
  | "drop" => pure .drop
  | other => throw s!"invalid TailDrop disposition: '{other}'"

def isValidTrafficPacketKind : String → Bool
  | "data" | "feedback" | "tcp_data" | "tcp_ack" | "tcp_sack_ack" | "roce_data" | "roce_trimmed" | "roce_ack"
  | "roce_nack" | "roce_selective_ack" | "roce_nscc_ack" | "roce_selective_nack"
  | "swift_data" | "swift_ack" | "swift_nack" | "swift_resource_nack" | "hpcc_data" | "hpcc_ack"
  | "hpcc_nack" | "falcon_data" | "falcon_ack" | "falcon_eack" | "falcon_nack" => true
  | _ => false

/-- Independently derives the IEEE 802.1Q PFC priority class from declared per-flow priorities
and packet kind (matching `FlowDescriptor::packet_priority`: only RoCE ACKs/NACKs, Swift
ACKs/NACKs/ResourceNACKs and HPCC ACKs/NACKs use `feedback_priority`; all other traffic uses
`data_priority`; unmonitored queues use class 0). -/
def derivePfcPriority (monitor : Bool) (dataPriority feedbackPriority : Nat) (packetKind : String) :
    Except String Nat :=
  if !monitor then
    pure 0
  else
    match packetKind with
    | "roce_ack" | "roce_nack" | "roce_selective_ack" | "roce_nscc_ack" | "roce_selective_nack"
    | "swift_ack" | "swift_nack" | "swift_resource_nack"
    | "hpcc_ack" | "hpcc_nack" | "falcon_ack" | "falcon_eack" | "falcon_nack" =>
        pure feedbackPriority
    | "data" | "feedback" | "tcp_data" | "tcp_ack" | "tcp_sack_ack" | "roce_data" | "roce_trimmed" | "swift_data" | "hpcc_data"
    | "falcon_data" => pure dataPriority
    | other => throw s!"invalid packet_kind for PFC priority derivation: '{other}'"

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

structure FlowDecl where
  flowId : Nat
  dataPriority : Nat
  feedbackPriority : Nat
  line : Nat

structure TimedRow where
  key : DaysExecutor.EventKey
  isDrain : Bool
  id : QueueId
  ingressLink : Nat
  claimedPriority : Option Nat
  payload : Nat
  flow : Nat
  packetKind : String
  sizeBytes : Nat
  disposition : Option Disposition
  line : Nat

structure UpstreamTxRow where
  key : DaysExecutor.EventKey
  targetNode : Nat
  linkId : Nat
  payload : Nat
  flow : Nat
  packetKind : String
  sizeBytes : Nat
  departureTimeNs : Nat
  propagationNs : Nat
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
  | flow (decl : FlowDecl)
  | timed (row : TimedRow)
  | upstreamTx (row : UpstreamTxRow)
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

private def parseOptU64 (idx : Std.HashMap String Nat) (fields : Array String) (name : String) :
    Except String (Option Nat) := do
  let s ← getField idx fields name
  if s.isEmpty then
    pure none
  else
    let v ← parseNat s
    if v ≥ u64Bound then
      throw s!"{name} exceeds u64"
    pure (some v)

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
         "final_waiting_packets", "final_waiting_bytes",
         "data_priority", "feedback_priority", "departure_time_ns", "propagation_ns"]
      let nodeId ← parseU64 idx fields "node_id"
      let queueId ← parseU64 idx fields "queue_id"
      let monitor ← parseBit (← read "pfc_monitor")
      let policy : Policy ← match ← read "policy" with
        | "taildrop" =>
          requireEmpty idx fields ["capacity_bytes"]
          pure (Policy.taildrop (← parseU64 idx fields "capacity_packets"))
        | "ecn_ramp" =>
          requireEmpty idx fields ["capacity_packets"]
          let cap ← parseU64 idx fields "capacity_bytes"
          if cap = 0 then throw "ECN ramp capacity_bytes must be positive"
          pure (Policy.ecnRamp cap)
        | other => throw s!"invalid TailDrop policy: '{other}'"
      pure (.queue { id := (nodeId, queueId), policy, monitor, line })
    | .pfcIngress =>
      requireEmpty idx fields
        ["time_ns", "event_phase", "event_origin_node", "event_origin_sequence",
         "policy", "capacity_packets", "capacity_bytes", "pfc_monitor",
         "payload", "flow_id", "packet_kind", "size_bytes", "disposition",
         "final_arrived_packets", "final_dropped_packets",
         "final_waiting_packets", "final_waiting_bytes",
         "data_priority", "feedback_priority", "departure_time_ns", "propagation_ns"]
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
    | .flow =>
      requireEmpty idx fields
        ["time_ns", "event_phase", "event_origin_node", "event_origin_sequence",
         "node_id", "queue_id", "policy", "capacity_packets", "capacity_bytes", "pfc_monitor",
         "ingress_link", "pfc_priority", "xoff_bytes", "buffer_capacity_bytes",
         "payload", "packet_kind", "size_bytes", "disposition",
         "final_arrived_packets", "final_dropped_packets",
         "final_waiting_packets", "final_waiting_bytes",
         "departure_time_ns", "propagation_ns"]
      let flowId ← parseU64 idx fields "flow_id"
      let dataPriority ← parseU64 idx fields "data_priority"
      let feedbackPriority ← parseU64 idx fields "feedback_priority"
      unless dataPriority < 8 && feedbackPriority < 8 do
        throw "invalid flow priority (must be < 8)"
      pure (.flow { flowId, dataPriority, feedbackPriority, line })
    | .arrival | .drain =>
      let isDrain := kind == .drain
      requireEmpty idx fields
        ["policy", "capacity_packets", "capacity_bytes", "pfc_monitor",
         "xoff_bytes", "buffer_capacity_bytes",
         "final_arrived_packets", "final_dropped_packets",
         "final_waiting_packets", "final_waiting_bytes",
         "data_priority", "feedback_priority", "departure_time_ns", "propagation_ns"]
      let key ← parseEventKey idx fields
      let nodeId ← parseU64 idx fields "node_id"
      let queueId ← parseU64 idx fields "queue_id"
      let ingressLink ← parseU64 idx fields "ingress_link"
      let claimedPriority ← parseOptU64 idx fields "pfc_priority"
      if let some p := claimedPriority then
        unless p < 8 do throw "invalid PFC priority"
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
        { key, isDrain, id := (nodeId, queueId), ingressLink, claimedPriority,
          payload, flow, packetKind, sizeBytes, disposition, line })
    | .upstreamTx =>
      requireEmpty idx fields
        ["queue_id", "policy", "capacity_packets", "capacity_bytes", "pfc_monitor",
         "pfc_priority", "xoff_bytes", "buffer_capacity_bytes", "disposition",
         "final_arrived_packets", "final_dropped_packets",
         "final_waiting_packets", "final_waiting_bytes",
         "data_priority", "feedback_priority"]
      let key ← parseEventKey idx fields
      unless key.phase = 0 do throw "upstream_tx arrival key must have event_phase 0"
      let targetNode ← parseU64 idx fields "node_id"
      let linkId ← parseU64 idx fields "ingress_link"
      let payload ← parseU64 idx fields "payload"
      let flow ← parseU64 idx fields "flow_id"
      let packetKind ← read "packet_kind"
      unless isValidTrafficPacketKind packetKind do
        throw s!"invalid packet_kind for upstream_tx: '{packetKind}'"
      let sizeBytes ← parseU64 idx fields "size_bytes"
      if sizeBytes = 0 then throw "upstream_tx size_bytes must be positive"
      let departureTimeNs ← parseU64 idx fields "departure_time_ns"
      let propagationNs ← parseU64 idx fields "propagation_ns"
      unless departureTimeNs + propagationNs = key.timeNs do
        throw s!"upstream_tx departure ({departureTimeNs}) + propagation ({propagationNs}) != arrival ({key.timeNs})"
      pure (.upstreamTx
        { key, targetNode, linkId, payload, flow, packetKind, sizeBytes,
          departureTimeNs, propagationNs, line })
    | .finalWaiting =>
      requireEmpty idx fields
        ["time_ns", "event_phase", "event_origin_node", "event_origin_sequence",
         "policy", "capacity_packets", "capacity_bytes", "pfc_monitor",
         "ingress_link", "pfc_priority", "xoff_bytes", "buffer_capacity_bytes",
         "disposition", "final_arrived_packets", "final_dropped_packets",
         "final_waiting_packets", "final_waiting_bytes",
         "data_priority", "feedback_priority", "departure_time_ns", "propagation_ns"]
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
         "final_arrived_packets", "final_dropped_packets",
         "data_priority", "feedback_priority", "departure_time_ns", "propagation_ns"]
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
         "final_waiting_packets", "final_waiting_bytes",
         "data_priority", "feedback_priority", "departure_time_ns", "propagation_ns"]
      let nodeId ← parseU64 idx fields "node_id"
      let arrivedPackets ← parseU64 idx fields "final_arrived_packets"
      let droppedPackets ← parseU64 idx fields "final_dropped_packets"
      pure (.switchFinal { nodeId, arrivedPackets, droppedPackets, line })
  parse.mapError fun error => s!"line {line}: {error}"

def parseCsv (content : String) : Except String (List Record) :=
  parseCsvRows content
    ["time_ns", "event_phase", "event_origin_node", "event_origin_sequence", "kind", "node_id",
     "queue_id", "policy", "capacity_packets", "capacity_bytes", "pfc_monitor",
     "ingress_link", "pfc_priority", "xoff_bytes", "buffer_capacity_bytes", "payload",
     "flow_id", "packet_kind", "size_bytes", "disposition", "final_arrived_packets",
     "final_dropped_packets", "final_waiting_packets", "final_waiting_bytes",
     "data_priority", "feedback_priority", "departure_time_ns", "propagation_ns"]
    parseRecord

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

private structure ResolvedTimedRow where
  row : TimedRow
  derivedPriority : Nat
  packetPriority : Nat

private inductive DeliverySource
  | fifoDepart
  | externalDepart
  | externalDrop
  deriving DecidableEq

private structure FifoDelivery where
  sender : Nat
  receiver : Nat
  queueSlot : Option Nat
  departureTime : Nat
  propagation : Nat
  arrivalTime : Nat
  sequence : Option Nat
  flow : Nat
  sizeBytes : Nat
  priority : Option Nat
  source : DeliverySource

private def checkCompanionPfc
    (queues : Std.HashMap QueueId QueueState)
    (ingresses : Std.HashMap IngressId IngressState)
    (resolvedTimed : List ResolvedTimedRow)
    (replayedIngressSteps : Std.TreeMap DaysExecutor.EventKey (IngressId × Nat × Nat))
    (pfcRows : List PfcLog.Row) : Except String Unit := do
  PfcLog.checkRows pfcRows
  let mut byKey : Std.TreeMap DaysExecutor.EventKey ResolvedTimedRow := {}
  for r in resolvedTimed do
    byKey := byKey.insert r.row.key r
  let mut matchedKeys : Std.TreeSet DaysExecutor.EventKey := {}
  for pfc in pfcRows do
    if pfc.kind == .threshold then
      let qId : QueueId := (pfc.nodeId, pfc.queueId)
      if queues.contains qId then
        let ingId : IngressId := (qId, pfc.controlledLink, pfc.priority)
        let some ing := ingresses.get? ingId
          | throw s!"line {pfc.srcLine}: PFC threshold on undeclared TailDrop ingress {ingId}"
        require pfc.srcLine (pfc.xoffBytes = some ing.xoffBytes)
          s!"PFC threshold xoff_bytes {pfc.xoffBytes} disagrees with declared TailDrop ingress xoff {ing.xoffBytes}"
        require pfc.srcLine (pfc.bufferCapacityBytes = some ing.capacityBytes)
          s!"PFC threshold buffer_capacity_bytes {pfc.bufferCapacityBytes} disagrees with declared TailDrop ingress capacity {ing.capacityBytes}"
        let some res := byKey.get? pfc.key
          | throw s!"line {pfc.srcLine}: PFC threshold on queue {qId} has no matching TailDrop event"
        let td := res.row
        require pfc.srcLine (td.id = qId)
          s!"PFC threshold queue {qId} disagrees with TailDrop queue {td.id}"
        require pfc.srcLine (td.ingressLink = pfc.controlledLink)
          s!"PFC threshold link {pfc.controlledLink} disagrees with TailDrop ingress {td.ingressLink}"
        require pfc.srcLine (res.derivedPriority = pfc.priority)
          s!"PFC threshold priority {pfc.priority} disagrees with derived TailDrop priority {res.derivedPriority}"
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
        let some (repIng, repBefore, repAfter) := replayedIngressSteps.get? pfc.key
          | throw s!"line {pfc.srcLine}: PFC threshold at {pfc.key.timeNs} ns has no replayed TailDrop ingress step"
        require pfc.srcLine
          (repIng = ingId &&
            pfc.beforeOccupancyBytes = some repBefore &&
            pfc.afterOccupancyBytes = some repAfter)
          s!"PFC threshold occupancy ({pfc.beforeOccupancyBytes} -> {pfc.afterOccupancyBytes}) disagrees with from-zero TailDrop replay ({repBefore} -> {repAfter})"
        matchedKeys := matchedKeys.insert pfc.key
  for res in resolvedTimed do
    let row := res.row
    let isMonitoredEvent :=
      ingresses.contains (row.id, row.ingressLink, res.derivedPriority) &&
      (row.isDrain || row.disposition == some .admit)
    if isMonitoredEvent then
      require row.line (matchedKeys.contains row.key)
        s!"monitored TailDrop event for payload {row.payload} on queue {row.id} lacks matching PFC threshold row"

private def checkCompanionFifo
    (queues : Std.HashMap QueueId QueueState)
    (resolvedTimed : List ResolvedTimedRow)
    (upstreamTxs : List UpstreamTxRow)
    (fifoRecords : List FifoLog.Record)
    (pfc : Option (List PfcLog.Row)) : Except String Unit := do
  FifoLog.checkRows fifoRecords pfc
  -- Standalone logs start at zero and use the last FIFO or PFC event as the cut.
  -- Replay of a continuation supplies the exact cut separately.
  let mut cut := (pfc.getD []).foldl (fun t r => max t r.key.timeNs) 0
  let mut fifoQueues : Std.HashSet QueueId := {}
  let mut fifoSenders : Std.HashSet Nat := {}
  let mut fifoEgress : Std.HashMap QueueId Nat := {}
  let mut fifoLinks : Std.HashMap Nat (Nat × Nat) := {}
  let mut fifoEvents : Std.TreeMap DaysExecutor.EventKey FifoLog.Row := {}
  let mut fifoDeliveries : Std.HashMap (Nat × Nat) FifoDelivery := {}
  let mut externalBoundaries : Array FifoLog.Boundary := #[]
  let mut usedByFifoEnqueue : Std.HashSet (Nat × Nat) := {}
  for rec in fifoRecords do
    match rec with
    | .fifo row =>
      cut := max cut row.key.timeNs
      match row.kind with
      | .initial =>
        require row.line (row.paused.isEmpty && row.readyTime.isNone)
          "TailDrop FIFO companion requires an idle initial queue"
        fifoQueues := fifoQueues.insert row.id
        fifoSenders := fifoSenders.insert row.id.1
        if let (some egress, some prop) := (row.egress, row.propagation) then
          fifoEgress := fifoEgress.insert row.id egress
          fifoLinks := fifoLinks.insert egress (row.id.1, prop)
      | .enqueue =>
        fifoEvents := fifoEvents.insert row.key row
        if let (some pkt, some ing) := (row.packet, row.ingress) then
          usedByFifoEnqueue := usedByFifoEnqueue.insert (ing, pkt.payload)
      | .schedule =>
        fifoEvents := fifoEvents.insert row.key row
      | .depart =>
        if let (some pkt, some egress, some receiver) :=
            (row.packet, fifoEgress.get? row.id, row.nextNode) then
          if let some (sender, prop) := fifoLinks.get? egress then
            fifoDeliveries := fifoDeliveries.insert (egress, pkt.payload)
              { sender
                receiver
                queueSlot := none
                departureTime := row.key.timeNs
                propagation := prop
                arrivalTime := row.key.timeNs + prop
                sequence := some (row.key.originSeq + 1)
                flow := pkt.flow
                sizeBytes := pkt.sizeBytes
                priority := none
                source := .fifoDepart }
      | .initialQueued | .initialInService =>
        throw s!"line {row.line}: TailDrop FIFO companion cannot contain initial packets"
    | .serviceQueue _ | .selection .. => throw "mixed service companion"
    | .boundary b =>
      let source ← match b.kind with
        | .externalDepart => pure DeliverySource.externalDepart
        | .externalDrop => pure DeliverySource.externalDrop
        | .checkpointArrival =>
          throw s!"line {b.line}: TailDrop FIFO companion cannot contain checkpoint_arrival rows"
      externalBoundaries := externalBoundaries.push b
      fifoDeliveries := fifoDeliveries.insert (b.link, b.packet.payload)
        { sender := b.sender
          receiver := b.receiver.1
          queueSlot := some b.receiver.2
          departureTime := b.time
          propagation := b.propagation
          arrivalTime := b.time + b.propagation
          sequence := none
          flow := b.packet.flow
          sizeBytes := b.packet.sizeBytes
          priority := some b.packet.priority
          source }
  for (qId, _) in queues do
    unless fifoQueues.contains qId do
      throw s!"TailDrop queue {qId} is missing from required FIFO companion certificate"
  unless fifoQueues.size == queues.size do throw "unexpected FIFO queue in TailDrop companion"
  let mut tdByKey : Std.TreeMap DaysExecutor.EventKey ResolvedTimedRow := {}
  for res in resolvedTimed do
    cut := max cut res.row.key.timeNs
    tdByKey := tdByKey.insert res.row.key res
  for rec in fifoRecords do
    if let .fifo frow := rec then
      if (frow.kind == .enqueue || frow.kind == .schedule) && queues.contains frow.id then
        let some res := tdByKey.get? frow.key
          | throw s!"line {frow.line}: FIFO event on queue {frow.id} has no matching TailDrop event"
        let td := res.row
        let some pkt := frow.packet
          | throw s!"line {frow.line}: FIFO event missing packet"
        require frow.line (td.id = frow.id && td.payload = pkt.payload && td.flow = pkt.flow &&
            td.sizeBytes = pkt.sizeBytes && res.derivedPriority = pkt.priority)
          s!"FIFO event for payload {pkt.payload} disagrees with TailDrop event at line {td.line}"
        if frow.kind == .enqueue then
          require frow.line (!td.isDrain && td.disposition == some .admit)
            s!"FIFO enqueue for payload {pkt.payload} does not join an admitted TailDrop arrival"
          require frow.line (frow.ingress = some td.ingressLink)
            s!"FIFO enqueue ingress disagrees with TailDrop ingress {td.ingressLink}"
        else
          require frow.line td.isDrain
            s!"FIFO schedule for payload {pkt.payload} does not join a TailDrop drain"
  -- Cross-check EVERY upstream_tx row (whether from a FIFO switch queue or an external/host
  -- sender) against its independent FIFO companion departure witness.
  for tx in upstreamTxs do
    let fromFifo := fifoLinks.contains tx.linkId || fifoSenders.contains tx.key.originNode
    let linkKind := if fromFifo then "FIFO link" else "external link"
    let some d := fifoDeliveries.get? (tx.linkId, tx.payload)
      | throw s!"line {tx.line}: TailDrop upstream_tx for payload {tx.payload} on {linkKind} {tx.linkId} has no matching FIFO departure"
    let kindOk := if fromFifo then d.source == .fifoDepart else d.source != .fifoDepart
    require tx.line kindOk
      s!"TailDrop upstream_tx for payload {tx.payload} on {linkKind} {tx.linkId} disagrees with FIFO departure kind"
    require tx.line
      (d.sender = tx.key.originNode && d.receiver = tx.targetNode &&
        d.departureTime = tx.departureTimeNs && d.propagation = tx.propagationNs &&
        d.arrivalTime = tx.key.timeNs && d.sequence.all (· = tx.key.originSeq) &&
        d.flow = tx.flow && d.sizeBytes = tx.sizeBytes)
      s!"TailDrop upstream_tx for payload {tx.payload} disagrees with FIFO departure on {linkKind} {tx.linkId}"
  let mut usedByDrop : Std.HashSet (Nat × Nat) := {}
  for res in resolvedTimed do
    let row := res.row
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
        -- Bind EVERY dropped arrival (whether from a FIFO switch queue `depart` or an
        -- external/host `external_drop`) to its exact FIFO companion departure witness,
        -- consumed once and disjoint from admitted enqueues.
        let key := (row.ingressLink, row.payload)
        let fromFifo := fifoLinks.contains row.ingressLink || fifoSenders.contains row.key.originNode
        let linkKind := if fromFifo then "FIFO link" else "external link"
        let some d := fifoDeliveries.get? key
          | throw s!"line {row.line}: dropped TailDrop arrival of payload {row.payload} on {linkKind} {row.ingressLink} has no matching upstream FIFO transmission"
        let expectedSource := if fromFifo then DeliverySource.fifoDepart else DeliverySource.externalDrop
        require row.line (d.source == expectedSource)
          s!"dropped TailDrop arrival of payload {row.payload} on {linkKind} {row.ingressLink} disagrees with FIFO departure kind"
        require row.line (!usedByFifoEnqueue.contains key)
          s!"dropped TailDrop arrival of payload {row.payload} reuses an already-enqueued FIFO transmission"
        require row.line (!usedByDrop.contains key)
          s!"dropped TailDrop arrival of payload {row.payload} consumes FIFO transmission twice"
        require row.line
          (d.sender = row.key.originNode && d.receiver = row.id.1 &&
            d.queueSlot.all (· = row.id.2) &&
            d.arrivalTime = row.key.timeNs && d.sequence.all (· = row.key.originSeq) &&
            d.flow = row.flow && d.sizeBytes = row.sizeBytes &&
            d.priority.all (· = res.packetPriority))
          s!"dropped TailDrop arrival of payload {row.payload} disagrees with upstream FIFO transmission on {linkKind} {row.ingressLink}"
        usedByDrop := usedByDrop.insert key
  -- Internal departures have no external_drop row. A due delivery to a switch still
  -- needs either its admission or its drop, even if both TailDrop rows were omitted.
  for (key, d) in fifoDeliveries do
    if d.source == .fifoDepart && fifoSenders.contains d.receiver && d.arrivalTime ≤ cut then
      unless usedByFifoEnqueue.contains key || usedByDrop.contains key do
        throw s!"missing TailDrop arrival of payload {key.2} on link {key.1} at {d.arrivalTime} ns"
  -- Every external boundary targeting a TailDrop queue must match its exact disposition:
  -- `external_depart` by FIFO enqueue, `external_drop` by TailDrop drop.
  for b in externalBoundaries do
    if queues.contains b.receiver then
      let key := (b.link, b.packet.payload)
      match b.kind with
      | .externalDepart =>
        require b.line (usedByFifoEnqueue.contains key)
          s!"unused FIFO external_depart witness for payload {b.packet.payload}"
      | .externalDrop =>
        require b.line (usedByDrop.contains key)
          s!"unused FIFO external_drop witness for payload {b.packet.payload}"
      | .checkpointArrival => pure ()

/-- Admission is independent of the scheduling discipline. On non-FIFO fabrics the
scheduler's own selection must match each drain, and the Full physical observations
must account for each arrival (including drops) in both directions. -/
private def checkCompanionService
    (queues : Std.HashMap QueueId QueueState)
    (resolved : List ResolvedTimedRow)
    (upstream : Std.HashMap (Nat × Nat) UpstreamTxRow)
    (records : List FifoLog.Record) : Except String Unit := do
  let mut owners : Std.HashMap Nat Nat := {}
  let mut ports : Std.HashMap QueueId (Nat × Nat × Nat) := {}
  let mut selected : Std.TreeMap DaysExecutor.EventKey (QueueId × Nat) := {}
  let mut sent : Std.HashMap (Nat × Nat) FifoLog.Boundary := {}
  for record in records do
    match record with
    | .serviceQueue row =>
      let link ← requireSome row.line "egress_link" row.egress
      let delay ← requireSome row.line "propagation_ns" row.propagation
      require row.line ((queues.get? row.id).any (·.monitor == row.monitor) &&
        !ports.contains row.id && !owners.contains link && row.paused.isEmpty && row.readyTime.isNone)
        "invalid initial TailDrop service queue"
      ports := ports.insert row.id (link, row.rate, delay)
      owners := owners.insert link row.id.1
    | .selection key id payload =>
      if selected.contains key then throw "duplicate TailDrop service key"
      selected := selected.insert key (id, payload)
    | .boundary b =>
      let key := (b.link, b.packet.payload)
      let some tx := upstream.get? key | throw s!"line {b.line}: unused TailDrop departure"
      require b.line (!sent.contains key && b.sender == tx.key.originNode &&
        b.time == tx.departureTimeNs && b.propagation == tx.propagationNs)
        "inconsistent upstream TailDrop departure"
      sent := sent.insert key b
    | .fifo _ => throw "mixed service companion"
  unless ports.size == queues.size do throw "missing TailDrop service queue"
  let mut busy : Std.HashMap QueueId Nat := {}
  let mut deadlines : Std.HashMap (Nat × Nat) (Nat × Nat) := {}
  for r in resolved do
    let row := r.row
    if row.isDrain then
      require row.line (selected.get? row.key == some (row.id, row.payload))
        "TailDrop drain disagrees with scheduler selection"
      selected := selected.erase row.key
      let some (link, rate, delay) := ports.get? row.id | throw "missing TailDrop service queue"
      require row.line (busy.getD row.id 0 ≤ row.key.timeNs) "overlapping TailDrop service"
      let due := row.key.timeNs + DaysExecutor.serializationTimeNs row.sizeBytes rate
      busy := busy.insert row.id due
      deadlines := deadlines.insert (link, row.payload) (due, delay)
    else
      let key := (row.ingressLink, row.payload)
      let some b := sent.get? key | throw s!"line {row.line}: missing TailDrop departure"
      let kind := if row.disposition == some .admit then FifoLog.BoundaryKind.externalDepart
        else .externalDrop
      require row.line (b.receiver == row.id && b.kind == kind && b.packet.flow == row.flow &&
        b.packet.sizeBytes == row.sizeBytes && b.packet.priority == r.packetPriority)
        "TailDrop arrival disagrees with physical transmission"
      if let some owner := owners.get? row.ingressLink then
        require row.line (owner == b.sender && deadlines.get? key == some (b.time, b.propagation))
          "TailDrop arrival disagrees with switch serialization"
      sent := sent.erase key
  unless selected.isEmpty && sent.isEmpty do throw "unused TailDrop service witness"

def checkRows
    (records : List Record)
    (pfc : Option (List PfcLog.Row))
    (fifo : Option (List FifoLog.Record)) : Except String Unit := do
  let mut queues : Std.HashMap QueueId QueueState := {}
  let mut ingresses : Std.HashMap IngressId IngressState := {}
  let mut flows : Std.HashMap Nat FlowDecl := {}
  let mut timedRev : List TimedRow := []
  let mut upstreamRev : List UpstreamTxRow := []
  let mut finalWaitingsRev : List FinalWaitingRow := []
  let mut queueFinalsRev : List QueueFinalRow := []
  let mut switchFinalsRev : List SwitchFinalRow := []
  -- Part 0 = declarations, 1 = timed events, 2 = upstream_tx witnesses, 3 = final reconciliation.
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
    | .flow decl =>
      require decl.line (part = 0) "TailDrop flow declaration after timed or final rows"
      require decl.line (!flows.contains decl.flowId)
        s!"duplicate TailDrop flow declaration {decl.flowId}"
      flows := flows.insert decl.flowId decl
    | .timed row =>
      require row.line (part ≤ 1) "TailDrop timed event after upstream_tx or final rows"
      part := 1
      timedRev := row :: timedRev
    | .upstreamTx row =>
      require row.line (part ≤ 2) "TailDrop upstream_tx witness after final reconciliation rows"
      part := 2
      upstreamRev := row :: upstreamRev
    | .finalWaiting row =>
      part := 3
      finalWaitingsRev := row :: finalWaitingsRev
    | .queueFinal row =>
      part := 3
      queueFinalsRev := row :: queueFinalsRev
    | .switchFinal row =>
      part := 3
      switchFinalsRev := row :: switchFinalsRev

  let timed := timedRev.reverse
  let upstreamTxs := upstreamRev.reverse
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
  let some fifoRecords := fifo
    | throw "TailDrop certificate requires a FIFO companion: pass --fifo <fifo.csv>"

  -- Index upstream physical transmission witnesses and verify link-level consistency.
  let mut upstreamByLinkPayload : Std.HashMap (Nat × Nat) UpstreamTxRow := {}
  let mut linkMeta : Std.HashMap Nat (Nat × Nat) := {}
  for tx in upstreamTxs do
    let key := (tx.linkId, tx.payload)
    require tx.line (!upstreamByLinkPayload.contains key)
      s!"duplicate upstream_tx witness for link {tx.linkId} payload {tx.payload}"
    let lm := (tx.key.originNode, tx.propagationNs)
    if let some prev := linkMeta.get? tx.linkId then
      require tx.line (prev = lm)
        s!"upstream_tx link {tx.linkId} changed sender or propagation delay"
    else
      linkMeta := linkMeta.insert tx.linkId lm
    upstreamByLinkPayload := upstreamByLinkPayload.insert key tx

  let mut prevKey : Option DaysExecutor.EventKey := none
  let mut droppedPayloads : Std.HashSet Nat := {}
  let mut payloadMeta : Std.HashMap Nat (Nat × String × Nat) := {}
  let mut visitedQueues : Std.HashSet (QueueId × Nat) := {}
  let mut usedUpstream : Std.HashSet (Nat × Nat) := {}
  let mut resolvedTimedRev : List ResolvedTimedRow := []
  let mut replayedIngressSteps : Std.TreeMap DaysExecutor.EventKey (IngressId × Nat × Nat) := {}

  for row in timed do
    if let some prev := prevKey then
      require row.line (prev < row.key)
        s!"TailDrop events not in strictly increasing EventKey order at {row.key.timeNs} ns"
    prevKey := some row.key

    let some q := queues.get? row.id
      | throw s!"line {row.line}: TailDrop event references undeclared queue {row.id}"
    let some flowDecl := flows.get? row.flow
      | throw s!"line {row.line}: TailDrop event references undeclared flow {row.flow}"
    let derivedPrio ← derivePfcPriority q.monitor flowDecl.dataPriority flowDecl.feedbackPriority row.packetKind
    let pktPrio ← derivePfcPriority true flowDecl.dataPriority flowDecl.feedbackPriority row.packetKind
    if let some claimed := row.claimedPriority then
      require row.line (claimed = derivedPrio)
        s!"TailDrop pfc_priority {claimed} disagrees with declared flow {row.flow} priority {derivedPrio} for packet_kind '{row.packetKind}'"

    let pktMeta := (row.flow, row.packetKind, row.sizeBytes)
    if let some prior := payloadMeta.get? row.payload then
      require row.line (prior = pktMeta)
        s!"payload {row.payload} changed flow, packet_kind, or size_bytes across events"
    else
      payloadMeta := payloadMeta.insert row.payload pktMeta

    resolvedTimedRev := { row, derivedPriority := derivedPrio, packetPriority := pktPrio } :: resolvedTimedRev
    let ingId : IngressId := (row.id, row.ingressLink, derivedPrio)
    if !row.isDrain then
      require row.line (!droppedPayloads.contains row.payload)
        s!"dropped payload {row.payload} arrived again at queue {row.id}"
      require row.line (!visitedQueues.contains (row.id, row.payload))
        s!"payload {row.payload} arrived twice at queue {row.id}"

      -- Bind every arrival (admitted or dropped) to its exact upstream physical transmission,
      -- consuming each witness once.
      let txKey := (row.ingressLink, row.payload)
      let some tx := upstreamByLinkPayload.get? txKey
        | throw s!"line {row.line}: TailDrop arrival of payload {row.payload} on link {row.ingressLink} has no upstream_tx witness"
      require row.line (!usedUpstream.contains txKey)
        s!"TailDrop arrival of payload {row.payload} on link {row.ingressLink} consumes upstream_tx twice"
      require row.line
        (tx.key = row.key && tx.targetNode = row.id.1 && tx.flow = row.flow &&
          tx.packetKind = row.packetKind && tx.sizeBytes = row.sizeBytes)
        s!"TailDrop arrival of payload {row.payload} disagrees with upstream_tx witness at line {tx.line}"
      usedUpstream := usedUpstream.insert txKey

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
            pfcPriority := derivedPrio }
        let qNext : QueueState :=
          { q with
            waiting := q.waiting.insert row.payload entry
            waitingBytes := q.waitingBytes + row.sizeBytes
            admittedPackets := q.admittedPackets + 1
            admittedBytes := q.admittedBytes + row.sizeBytes }
        queues := queues.insert row.id qNext
        visitedQueues := visitedQueues.insert (row.id, row.payload)
        if let some ing := ingresses.get? ingId then
          let beforeOcc := ing.occupancyBytes
          let afterOcc := beforeOcc + row.sizeBytes
          replayedIngressSteps := replayedIngressSteps.insert row.key (ingId, beforeOcc, afterOcc)
          ingresses := ingresses.insert ingId
            { ing with
              occupancyBytes := afterOcc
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
          entry.pfcPriority = derivedPrio)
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
        let beforeOcc := ing.occupancyBytes
        let afterOcc := beforeOcc - row.sizeBytes
        replayedIngressSteps := replayedIngressSteps.insert row.key (ingId, beforeOcc, afterOcc)
        ingresses := ingresses.insert ingId
          { ing with
            occupancyBytes := afterOcc
            drainedBytes := ing.drainedBytes + row.sizeBytes }

  if usedUpstream.size != upstreamByLinkPayload.size then
    throw s!"unused TailDrop upstream_tx witnesses: matched {usedUpstream.size}, declared {upstreamByLinkPayload.size}"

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

  -- The companion is mandatory for every discipline.
  let resolvedTimed := resolvedTimedRev.reverse
  if let some pfcRows := pfc then
    checkCompanionPfc queues ingresses resolvedTimed replayedIngressSteps pfcRows
  if fifoRecords.any (fun r => match r with | .serviceQueue _ => true | _ => false) then
    checkCompanionService queues resolvedTimed upstreamByLinkPayload fifoRecords
  else
    checkCompanionFifo queues resolvedTimed upstreamTxs fifoRecords pfc

end LeanGuard.Days.MechanismEventLog.TailDropLog
