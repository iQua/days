import DaysExecutor.Event
import LeanGuard.Days.DcqcnEventLog
import LeanGuard.Days.RoceEventLog
import LeanGuard.Days.RoceSelective.Semantics
import LeanGuard.Shared.Check
import LeanGuard.Shared.Csv

namespace LeanGuard.Days.RoceSelectiveEventLog

open LeanGuard.Shared
open LeanGuard.Days
open LeanGuard.Days.RoceEventLog (parseBit parseU64 parseU128 parseOptU64 parseKey withLine
  checkKeyOrder requireAt inRole SenderKind parseSenderKind parsePacer parseCongestionControl
  parseStatus)

/-! # Event-log checkers for selective-recovery RoCE queue pairs (R25)

Replays `roce_selective_receiver_transitions_csv` and
`roce_selective_sender_transitions_csv` against `LeanGuard.Days.RoceSelective`,
tracking the canonical received, acknowledged and pending-repair ordinal sets
per flow and checking cross-role delivery and selective ACK provenance.
-/

def parseI32 (value : String) : Except String Int := do
  if value.startsWith "-" then
    let rest := (value.drop 1).toString
    let mag ← parseNat rest
    if mag ≤ 2 ^ 31 then pure (-(Int.ofNat mag))
    else throw s!"signed value below i32::MIN: '{value}'"
  else
    let mag ← parseNat value
    if mag < 2 ^ 31 then pure (Int.ofNat mag)
    else throw s!"signed value exceeds i32::MAX: '{value}'"

def parseOptI32 (value : String) : Except String (Option Int) :=
  parseOpt parseI32 value

def parseAction : String → Except String RoceSelective.ReceiverAction
  | "ack" => pure .ack
  | "ooo_ack" => pure .outOfOrderAck
  | "duplicate_ack" => pure .duplicateAck
  | "out_of_window_drop" => pure .outOfWindowDrop
  | "old_duplicate_drop" => pure .oldDuplicateDrop
  | other => throw s!"invalid selective RoCE receiver action: '{other}'"

structure ReceiverView where
  expectedOrd : Nat
  expectedPsn : Nat
  highOrd : Nat
  bufferedPackets : Nat
  deriving DecidableEq, Repr

structure AckWire where
  cackPsn : Nat
  sackBitmap : Nat
  triggerOffset : Int
  sackOffset : Nat
  ceEcho : Bool
  deriving DecidableEq, Repr

structure ReceiverRow where
  key : DaysExecutor.EventKey
  nodeId : Nat
  flowId : Nat
  totalBytes : Nat
  mtuBytes : Nat
  reorderPackets : Nat
  ackSizeBytes : Nat
  packet : Roce.DataArrival
  packetSentTimeNs : Nat
  packetRetransmission : Bool
  action : RoceSelective.ReceiverAction
  frontierAdvance : Nat
  feedbackPayload : Option Nat
  feedbackAck : Option AckWire
  before : ReceiverView
  after : ReceiverView
  srcLine : Nat
  deriving DecidableEq, Repr

def viewOfReceiver (mtu total : Nat) (r : RoceSelective.ReceiverState) : ReceiverView :=
  { expectedOrd := r.expectedOrd
    expectedPsn := RoceSelective.frontierBytes mtu total r.expectedOrd
    highOrd := r.highOrd
    bufferedPackets := r.received.length }

def wireOfAck (ack : RoceSelective.SelectiveAck) : AckWire :=
  { cackPsn := ack.cackPsn
    sackBitmap := ack.sackBitmap
    triggerOffset := Int.ofNat ack.triggerOrd - Int.ofNat ack.cackOrd
    sackOffset := ack.sackBaseOrd - ack.cackOrd
    ceEcho := ack.ceEcho }

def decodeAckWire (mtu total reorderPackets : Nat) (w : AckWire) :
    Option RoceSelective.SelectiveAck :=
  if w.cackPsn > total || (w.cackPsn != total && w.cackPsn % mtu != 0) then none
  else
    let cackOrd := RoceSelective.ordOfFrontier mtu total w.cackPsn
    let trigInt := Int.ofNat cackOrd + w.triggerOffset
    if trigInt < 0 then none
    else
      let triggerOrd := trigInt.toNat
      let sackBaseOrd := cackOrd + w.sackOffset
      if triggerOrd ≥ cackOrd + reorderPackets || cackOrd > triggerOrd + reorderPackets ||
          w.sackOffset ≥ reorderPackets then
        none
      else
        some
          { cackOrd := cackOrd
            cackPsn := w.cackPsn
            triggerOrd := triggerOrd
            sackBaseOrd := sackBaseOrd
            sackBitmap := w.sackBitmap
            ceEcho := w.ceEcho }

def parseReceiverView (p : String) (idx : Std.HashMap String Nat) (fields : Array String) :
    Except String ReceiverView := do
  pure
    { expectedOrd := ← parseU64 (← getField idx fields s!"{p}_expected_ord")
      expectedPsn := ← parseU64 (← getField idx fields s!"{p}_expected_psn")
      highOrd := ← parseU64 (← getField idx fields s!"{p}_high_ord")
      bufferedPackets := ← parseU64 (← getField idx fields s!"{p}_buffered_packets") }

def parseReceiverRow (lineNo : Nat) (idx : Std.HashMap String Nat) (fields : Array String) :
    Except String ReceiverRow := withLine lineNo do
  let cack ← parseOptU64 (← getField idx fields "feedback_cack_psn")
  let sack ← parseOptU64 (← getField idx fields "feedback_sack_bitmap")
  let trig ← parseOptI32 (← getField idx fields "feedback_trigger_offset")
  let off ← parseOptU64 (← getField idx fields "feedback_sack_offset")
  let echo ← parseOpt parseBit (← getField idx fields "feedback_ce_echo")
  let feedbackAck ←
    match cack, sack, trig, off, echo with
    | none, none, none, none, none => pure none
    | some c, some s, some t, some o, some e => pure (some ⟨c, s, t, o, e⟩)
    | _, _, _, _, _ => throw "selective feedback_ack fields must be all present or all blank"
  pure
    { key := ← parseKey idx fields
      nodeId := ← parseU64 (← getField idx fields "node_id")
      flowId := ← parseU64 (← getField idx fields "flow_id")
      totalBytes := ← parseU64 (← getField idx fields "total_bytes")
      mtuBytes := ← parseU64 (← getField idx fields "mtu_bytes")
      reorderPackets := ← parseU64 (← getField idx fields "reorder_packets")
      ackSizeBytes := ← parseU64 (← getField idx fields "ack_size_bytes")
      packet :=
        { psn := ← parseU64 (← getField idx fields "packet_psn")
          bytes := ← parseU64 (← getField idx fields "packet_bytes")
          ce := ← parseBit (← getField idx fields "packet_ce") }
      packetSentTimeNs := ← parseU64 (← getField idx fields "packet_sent_time_ns")
      packetRetransmission := ← parseBit (← getField idx fields "packet_retransmission")
      action := ← parseAction (← getField idx fields "action")
      frontierAdvance := ← parseU64 (← getField idx fields "frontier_advance")
      feedbackPayload := ← parseOptU64 (← getField idx fields "feedback_payload")
      feedbackAck := feedbackAck
      before := ← parseReceiverView "before" idx fields
      after := ← parseReceiverView "after" idx fields
      srcLine := lineNo }

def receiverSchema : List String := [
  "time_ns", "event_phase", "event_origin_node", "event_origin_sequence", "node_id", "flow_id",
  "total_bytes", "mtu_bytes", "reorder_packets", "ack_size_bytes", "packet_psn", "packet_bytes",
  "packet_sent_time_ns", "packet_retransmission", "packet_ce", "action", "frontier_advance",
  "feedback_payload", "feedback_cack_psn", "feedback_sack_bitmap", "feedback_trigger_offset",
  "feedback_sack_offset", "feedback_ce_echo", "before_expected_ord", "before_expected_psn",
  "before_high_ord", "before_buffered_packets", "after_expected_ord", "after_expected_psn",
  "after_high_ord", "after_buffered_packets"]

def parseReceiverCsv (content : String) (allowEmpty := false) : Except String (List ReceiverRow) :=
  parseCsvRows content receiverSchema parseReceiverRow allowEmpty

def checkReceiverStep (state : RoceSelective.ReceiverState) (row : ReceiverRow) :
    Except String RoceSelective.ReceiverState := do
  let line := row.srcLine
  require line (row.key.phase = 0) "selective RoCE data arrival must have phase 0"
  require line (row.mtuBytes > 0 && row.totalBytes > 0 &&
    row.reorderPackets ≥ 1 && row.reorderPackets ≤ RoceSelective.maxReorderPackets &&
    row.ackSizeBytes ≥ RoceSelective.minAckSizeBytes) "invalid selective RoCE receiver config"
  require line (row.packetSentTimeNs < row.key.timeNs) "data packet arrives before sent_time_ns"
  require line (row.before = viewOfReceiver row.mtuBytes row.totalBytes state)
    "selective RoCE receiver before-state mismatch"
  let some expected := RoceSelective.onData row.mtuBytes row.totalBytes row.reorderPackets state row.packet
    | throw s!"line {line}: invalid selective RoCE data packet alignment or size"
  require line (row.action = expected.action) "selective RoCE receiver action mismatch"
  require line (row.frontierAdvance = expected.frontierAdvance)
    "selective RoCE contiguous byte frontier advance mismatch"
  require line (row.feedbackPayload.isSome = row.action.sendsAck)
    "selective RoCE feedback_payload present iff ACK sent"
  require line (row.feedbackAck = expected.reply.map wireOfAck)
    "selective RoCE feedback ACK header mismatch"
  require line (row.after = viewOfReceiver row.mtuBytes row.totalBytes expected.state)
    "selective RoCE receiver after-state mismatch"
  pure expected.state

def checkReceiverRows (rows : List ReceiverRow) : Except String Unit := do
  checkKeyOrder (·.key) (·.srcLine) rows
  let mut states : Std.HashMap Nat (Nat × Nat × Nat × Nat × Nat × RoceSelective.ReceiverState) := ∅
  let mut lastPayload : Std.HashMap Nat Nat := ∅
  for row in rows do
    let state ←
      match states.get? row.flowId with
      | none => pure RoceSelective.initialReceiver
      | some (node, total, mtu, reorder, ackSz, st) =>
          require row.srcLine (node = row.nodeId && total = row.totalBytes && mtu = row.mtuBytes &&
            reorder = row.reorderPackets && ackSz = row.ackSizeBytes)
            "selective RoCE receiver config discontinuity"
          pure st
    let next ← checkReceiverStep state row
    states := states.insert row.flowId
      (row.nodeId, row.totalBytes, row.mtuBytes, row.reorderPackets, row.ackSizeBytes, next)
    if let some p := row.feedbackPayload then
      if let some prev := lastPayload.get? row.nodeId then
        require row.srcLine (prev < p) "selective RoCE receiver payloads out of allocation order"
      lastPayload := lastPayload.insert row.nodeId p

/-! ## Selective sender rows -/

structure SenderView where
  unaOrd : Nat
  sndUna : Nat
  highOrd : Nat
  bytesEmitted : Nat
  packetsEmitted : Nat
  ackedCount : Nat
  pendingRepairCount : Nat
  timerGeneration : Nat
  activeTimerGeneration : Nat
  rtoDeadlineNs : Option Nat
  retryCount : Nat
  exhausted : Bool
  creditQuanta : Nat
  pacer : Roce.Pacer
  nextTickNs : Option Nat
  status : Roce.Status
  gridAnchorNs : Nat
  deriving DecidableEq, Repr

def viewOfSender (c : RoceSelective.Config) (s : RoceSelective.SelectiveSenderState) : SenderView :=
  let mtu := c.sender.mtuBytes
  let total := c.sender.totalBytes
  { unaOrd := s.unaOrd
    sndUna := RoceSelective.frontierBytes mtu total s.unaOrd
    highOrd := s.highOrd
    bytesEmitted := RoceSelective.frontierBytes mtu total s.highOrd
    packetsEmitted := s.highOrd
    ackedCount := s.acked.length
    pendingRepairCount := s.pendingRepairs.length
    timerGeneration := s.timerGeneration
    activeTimerGeneration := match s.activeTimer with | some t => t.generation | none => 0
    rtoDeadlineNs := s.activeTimer.map (·.deadlineNs)
    retryCount := s.retryCount
    exhausted := s.exhausted
    creditQuanta := s.creditQuanta
    pacer := s.pacer
    nextTickNs := s.nextTickNs
    status := s.status
    gridAnchorNs := s.gridAnchorNs }

structure SenderRow where
  key : DaysExecutor.EventKey
  nodeId : Nat
  flowId : Nat
  kind : SenderKind
  classPaused : Bool
  windowBlocked : Bool
  dataClass : Nat
  config : RoceSelective.Config
  rateBps : Option Nat
  inputAck : Option AckWire
  inputNackPsn : Option Nat
  inputCeEcho : Option Bool
  emitted : Bool
  emission : Option Roce.Emission
  emittedPayload : Option Nat
  before : SenderView
  after : SenderView
  controllerDueNs : Nat
  srcLine : Nat
  deriving DecidableEq, Repr

def parseSenderView (p anchor : String) (idx : Std.HashMap String Nat) (fields : Array String) :
    Except String SenderView := do
  pure
    { unaOrd := ← parseU64 (← getField idx fields s!"{p}_una_ord")
      sndUna := ← parseU64 (← getField idx fields s!"{p}_snd_una")
      highOrd := ← parseU64 (← getField idx fields s!"{p}_high_ord")
      bytesEmitted := ← parseU64 (← getField idx fields s!"{p}_bytes_emitted")
      packetsEmitted := ← parseU64 (← getField idx fields s!"{p}_packets_emitted")
      ackedCount := ← parseU64 (← getField idx fields s!"{p}_acked_count")
      pendingRepairCount := ← parseU64 (← getField idx fields s!"{p}_pending_repair_count")
      timerGeneration := ← parseU64 (← getField idx fields s!"{p}_timer_generation")
      activeTimerGeneration := ← parseU64 (← getField idx fields s!"{p}_active_timer_generation")
      rtoDeadlineNs := ← parseOptU64 (← getField idx fields s!"{p}_rto_deadline_ns")
      retryCount := ← parseU64 (← getField idx fields s!"{p}_retry_count")
      exhausted := ← parseBit (← getField idx fields s!"{p}_exhausted")
      creditQuanta := ← parseU128 (← getField idx fields s!"{p}_credit_quanta")
      pacer := ← parsePacer (← getField idx fields s!"{p}_pacer")
      nextTickNs := ← parseOptU64 (← getField idx fields s!"{p}_next_tick_ns")
      status := ← parseStatus (← getField idx fields s!"{p}_status")
      gridAnchorNs := ← parseU64 (← getField idx fields anchor) }

def parseSenderRow (lineNo : Nat) (idx : Std.HashMap String Nat) (fields : Array String) :
    Except String SenderRow := withLine lineNo do
  let cack ← parseOptU64 (← getField idx fields "input_cack_psn")
  let sack ← parseOptU64 (← getField idx fields "input_sack_bitmap")
  let trig ← parseOptI32 (← getField idx fields "input_trigger_offset")
  let off ← parseOptU64 (← getField idx fields "input_sack_offset")
  let echo ← parseOpt parseBit (← getField idx fields "input_ce_echo")
  let inputAck ←
    match cack, sack, trig, off, echo with
    | none, none, none, none, _ => pure none
    | some c, some s, some t, some o, some e => pure (some ⟨c, s, t, o, e⟩)
    | _, _, _, _, _ => throw "selective input_ack fields must be all present or all blank"
  let emitted ← parseBit (← getField idx fields "emitted")
  let psn ← parseOptU64 (← getField idx fields "emitted_psn")
  let bytes ← parseOptU64 (← getField idx fields "emitted_bytes")
  let retx ← parseOpt parseBit (← getField idx fields "emitted_retransmission")
  let payload ← parseOptU64 (← getField idx fields "emitted_payload")
  let emission ←
    match emitted, psn, bytes, retx, payload with
    | true, some p, some b, some r, some _ => pure (some ⟨p, b, r⟩)
    | false, none, none, none, none => pure none
    | _, _, _, _, _ => throw "emitted_* fields must be present iff emitted = 1"
  pure
    { key := ← parseKey idx fields
      nodeId := ← parseU64 (← getField idx fields "node_id")
      flowId := ← parseU64 (← getField idx fields "flow_id")
      kind := ← parseSenderKind (← getField idx fields "kind")
      classPaused := ← parseBit (← getField idx fields "class_paused")
      windowBlocked := ← parseBit (← getField idx fields "window_blocked")
      dataClass := ← parseU64 (← getField idx fields "data_class")
      config :=
        { sender :=
            { mtuBytes := ← parseU64 (← getField idx fields "mtu_bytes")
              totalBytes := ← parseU64 (← getField idx fields "total_bytes")
              pacingIntervalNs := ← parseU64 (← getField idx fields "pacing_interval_ns")
              rtoNs := ← parseU64 (← getField idx fields "rto_ns")
              windowBytes := ← parseU64 (← getField idx fields "window_bytes")
              variableWindow := ← parseBit (← getField idx fields "variable_window")
              maximumRateBps := ← parseU64 (← getField idx fields "maximum_rate_bps")
              initialRateBps := ← parseU64 (← getField idx fields "initial_rate_bps")
              congestionControl := ← parseCongestionControl (← getField idx fields "congestion_control") }
          ackSizeBytes := RoceSelective.minAckSizeBytes
          reorderPackets := ← parseU64 (← getField idx fields "reorder_packets")
          retryLimit := ← parseU64 (← getField idx fields "retry_limit") }
      rateBps := ← parseOptU64 (← getField idx fields "rate_bps")
      inputAck := inputAck
      inputNackPsn := ← parseOptU64 (← getField idx fields "input_nack_psn")
      inputCeEcho := echo
      emitted := emitted
      emission := emission
      emittedPayload := payload
      before := ← parseSenderView "before" "first_pacing_time_ns" idx fields
      after := ← parseSenderView "after" "after_grid_anchor_ns" idx fields
      controllerDueNs := ← parseU64 (← getField idx fields "controller_due_ns")
      srcLine := lineNo }

def senderSchema : List String := [
  "time_ns", "event_phase", "event_origin_node", "event_origin_sequence", "node_id", "flow_id",
  "kind", "class_paused", "window_blocked", "data_class", "mtu_bytes", "total_bytes",
  "reorder_packets", "retry_limit", "pacing_interval_ns", "first_pacing_time_ns", "rto_ns",
  "window_bytes", "variable_window", "maximum_rate_bps", "initial_rate_bps", "rate_bps",
  "input_cack_psn", "input_sack_bitmap", "input_trigger_offset", "input_sack_offset",
  "input_nack_psn", "input_ce_echo", "emitted", "emitted_psn", "emitted_bytes",
  "emitted_retransmission", "emitted_payload", "before_una_ord", "before_snd_una",
  "before_high_ord", "before_bytes_emitted", "before_packets_emitted", "before_acked_count",
  "before_pending_repair_count", "before_timer_generation", "before_active_timer_generation",
  "before_rto_deadline_ns", "before_retry_count", "before_exhausted", "before_credit_quanta",
  "before_pacer", "before_next_tick_ns", "before_status", "after_una_ord", "after_snd_una",
  "after_high_ord", "after_bytes_emitted", "after_packets_emitted", "after_acked_count",
  "after_pending_repair_count", "after_timer_generation", "after_active_timer_generation",
  "after_rto_deadline_ns", "after_retry_count", "after_exhausted", "after_credit_quanta",
  "after_pacer", "after_next_tick_ns", "after_status", "congestion_control",
  "after_grid_anchor_ns", "controller_due_ns"]

def parseSenderCsv (content : String) (allowEmpty := false) : Except String (List SenderRow) :=
  parseCsvRows content senderSchema parseSenderRow allowEmpty

/-- Pure replay of one selective sender row against `RoceSelective`. -/
def replaySenderStep (row : SenderRow) (rate : Nat) (windowParkFloor : Option Nat)
    (state : RoceSelective.SelectiveSenderState) : Option RoceSelective.SelectiveSenderResult :=
  let withinStop := row.after.pacer != .stopped
  match row.kind with
  | .tick =>
      if row.classPaused then
        let parked := { state with pacer := .parked, nextTickNs := none }
        some
          { state := RoceSelective.settleSelective row.config rate parked
              (if state.exhausted then .stopped else .blocked)
            emission := none
            timerChange := ⟨none, none⟩
            stopQuery := none }
      else
        some (RoceSelective.onTick row.config rate row.key.timeNs row.controllerDueNs withinStop state)
  | .ack =>
      row.inputAck.bind fun w =>
        (decodeAckWire row.config.sender.mtuBytes row.config.sender.totalBytes
          row.config.reorderPackets w).bind fun ack =>
          RoceSelective.onAck row.config rate row.key.timeNs row.controllerDueNs ack
            withinStop windowParkFloor state
  | .nack =>
      row.inputNackPsn.bind fun psn =>
        let mtu := row.config.sender.mtuBytes
        if mtu = 0 || psn % mtu != 0 then none
        else
          let nack : RoceSelective.SelectiveNack :=
            { targetOrd := psn / mtu, targetPsn := psn, ceEcho := row.inputCeEcho.getD false }
          RoceSelective.onNack row.config rate row.key.timeNs row.controllerDueNs nack
            withinStop windowParkFloor state
  | .timeout =>
      some (RoceSelective.onTimeout row.config rate row.key.timeNs
        state.timerGeneration withinStop state)
  | .resume =>
      some (RoceSelective.onResume row.config rate row.key.timeNs withinStop state)

def replayFloor (row : SenderRow) (windowParkFloor : Option Nat)
    (afterState : RoceSelective.SelectiveSenderState) : Option Nat :=
  let closingParkFloor : Option Nat :=
    if row.kind = .tick && !row.classPaused && !row.windowBlocked &&
        row.emitted && afterState.pacer = .parked && RoceSelective.hasSendWork row.config afterState then
      some (row.key.timeNs + row.config.sender.pacingIntervalNs)
    else none
  if row.windowBlocked then some row.key.timeNs
  else if let some f := closingParkFloor then some f
  else if (row.kind = .ack || row.kind = .nack) && afterState.pacer = .parked &&
      !afterState.exhausted && !RoceSelective.isComplete row.config afterState then
    windowParkFloor
  else none

structure FlowState where
  config : RoceSelective.Config
  state : RoceSelective.SelectiveSenderState
  rateBps : Nat
  windowParkFloor : Option Nat

private def eventFlowKey (k : DaysExecutor.EventKey) (flowId : Nat) :
    Nat × Nat × Nat × Nat × Nat :=
  (k.timeNs, k.phase, k.originNode, k.originSeq, flowId)

def checkSenderRows (rows : List SenderRow) (dcqcn : List DcqcnEventLog.Row) :
    Except String Unit := do
  checkKeyOrder (·.key) (·.srcLine) rows
  let mut dcqcnByKey : Std.HashMap (Nat × Nat × Nat × Nat × Nat) DcqcnEventLog.Row := ∅
  for d in dcqcn do
    dcqcnByKey := dcqcnByKey.insert (eventFlowKey d.key d.flowId) d
  let mut flows : Std.HashMap (Nat × Nat) FlowState := ∅
  for row in rows do
    let at_ := requireAt "selective-sender" row.srcLine
    at_ (RoceSelective.validConfig row.config) "invalid selective RoCE sender config"
    let key := (row.nodeId, row.flowId)
    let current ←
      match flows.get? key with
      | none =>
          let gated := row.before.pacer = .parked && row.before.gridAnchorNs = 0
          let init := RoceSelective.initialSender row.config row.before.gridAnchorNs gated
          at_ (row.before = viewOfSender row.config init)
            "selective RoCE sender first state is not initial"
          pure { config := row.config, state := init, rateBps := row.config.sender.initialRateBps,
                 windowParkFloor := none }
      | some f =>
          at_ (f.config = row.config) "selective RoCE sender config discontinuity"
          at_ (row.before = viewOfSender row.config f.state)
            "selective RoCE sender state discontinuity"
          pure f
    let rate :=
      match dcqcnByKey.get? (eventFlowKey row.key row.flowId) with
      | some (d : DcqcnEventLog.Row) => d.after.currentRateBps
      | none => row.rateBps.getD current.rateBps
    let some res := replaySenderStep row rate current.windowParkFloor current.state
      | throw s!"selective-sender: line {row.srcLine}: illegal selective ACK/NACK input"
    at_ (row.emission = res.emission) "selective RoCE sender emission mismatch"
    at_ (row.after = viewOfSender row.config res.state) "selective RoCE sender after-state mismatch"
    let nextFloor := replayFloor row current.windowParkFloor res.state
    flows := flows.insert key
      { config := row.config, state := res.state, rateBps := rate, windowParkFloor := nextFloor }

def checkSelectiveTrace (sender : List SenderRow) (receiver : List ReceiverRow)
    (dcqcn : List DcqcnEventLog.Row) : Except String Unit := do
  inRole "selective-receiver" (checkReceiverRows receiver)
  unless dcqcn.isEmpty do
    inRole "dcqcn" (DcqcnEventLog.checkRows dcqcn)
  checkSenderRows sender dcqcn

end LeanGuard.Days.RoceSelectiveEventLog
