import DaysExecutor.Event
import LeanGuard.Days.DcqcnEventLog
import LeanGuard.Days.RoceEventLog
import LeanGuard.Days.RoceSelective.Semantics
import LeanGuard.Shared.Check
import LeanGuard.Shared.Csv

namespace LeanGuard.Days.RoceSelectiveEventLog

open LeanGuard.Shared
open LeanGuard.Days
open LeanGuard.Days.RoceEventLog (parseBit parseU64 parseOptU64 parseKey withLine
  checkKeyOrder requireAt inRole SenderKind parseSenderKind parsePacer parseCongestionControl
  parseStatus StopBounds checkStop stopFor)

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
  lastFrameNs : Nat
  pacer : Turn.Pacer
  status : Turn.Status
  deriving DecidableEq, Repr

/-- What the log shows of a sender. The status does not depend on `rateBps`: of a sender that is not at its end it says
only what its pacer does. -/
def viewOfSender (c : RoceSelective.Config) (rateBps : Nat) (s : RoceSelective.SelectiveSenderState) : SenderView :=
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
    lastFrameNs := s.lastFrameNs
    pacer := s.pacer
    status := RoceSelective.status c rateBps s }

structure SenderRow where
  key : DaysExecutor.EventKey
  nodeId : Nat
  flowId : Nat
  kind : SenderKind
  dataClass : Nat
  config : RoceSelective.Config
  /-- The rate after the transition. -/
  rateBps : Nat
  inputAck : Option AckWire
  inputNackPsn : Option Nat
  inputCeEcho : Option Bool
  emission : Option Roce.Emission
  emittedPayload : Option Nat
  /-- When the frame has left the card. -/
  endNs : Option Nat
  before : SenderView
  after : SenderView
  srcLine : Nat
  deriving DecidableEq, Repr

def parseSenderView (p : String) (idx : Std.HashMap String Nat) (fields : Array String) :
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
      lastFrameNs := ← parseU64 (← getField idx fields s!"{p}_last_frame_ns")
      pacer := ← parsePacer (← getField idx fields s!"{p}_pacer")
        (← parseOptU64 (← getField idx fields s!"{p}_next_tick_ns"))
      status := ← parseStatus (← getField idx fields s!"{p}_status") }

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
  let endNs ← parseOptU64 (← getField idx fields "end_ns")
  let emission ←
    match emitted, psn, bytes, retx, payload, endNs with
    | true, some p, some b, some r, some _, some _ => pure (some ⟨p, b, r⟩)
    | false, none, none, none, none, none => pure none
    | _, _, _, _, _, _ => throw "emitted_* fields and end_ns must be present iff emitted = 1"
  pure
    { key := ← parseKey idx fields
      nodeId := ← parseU64 (← getField idx fields "node_id")
      flowId := ← parseU64 (← getField idx fields "flow_id")
      kind := ← parseSenderKind (← getField idx fields "kind")
      dataClass := ← parseU64 (← getField idx fields "data_class")
      config :=
        { sender :=
            { mtuBytes := ← parseU64 (← getField idx fields "mtu_bytes")
              totalBytes := ← parseU64 (← getField idx fields "total_bytes")
              rtoNs := ← parseU64 (← getField idx fields "rto_ns")
              windowBytes := ← parseU64 (← getField idx fields "window_bytes")
              variableWindow := ← parseBit (← getField idx fields "variable_window")
              maximumRateBps := ← parseU64 (← getField idx fields "maximum_rate_bps")
              initialRateBps := ← parseU64 (← getField idx fields "initial_rate_bps")
              congestionControl := ← parseCongestionControl (← getField idx fields "congestion_control") }
          ackSizeBytes := RoceSelective.minAckSizeBytes
          reorderPackets := ← parseU64 (← getField idx fields "reorder_packets")
          retryLimit := ← parseU64 (← getField idx fields "retry_limit") }
      rateBps := ← parseU64 (← getField idx fields "rate_bps")
      inputAck := inputAck
      inputNackPsn := ← parseOptU64 (← getField idx fields "input_nack_psn")
      inputCeEcho := echo
      emission := emission
      emittedPayload := payload
      endNs := endNs
      before := ← parseSenderView "before" idx fields
      after := ← parseSenderView "after" idx fields
      srcLine := lineNo }

def senderSchema : List String := [
  "time_ns", "event_phase", "event_origin_node", "event_origin_sequence", "node_id", "flow_id",
  "kind", "data_class", "mtu_bytes", "total_bytes", "reorder_packets", "retry_limit",
  "before_last_frame_ns", "rto_ns", "window_bytes", "variable_window", "maximum_rate_bps",
  "initial_rate_bps", "rate_bps", "input_cack_psn", "input_sack_bitmap", "input_trigger_offset",
  "input_sack_offset", "input_nack_psn", "input_ce_echo", "emitted", "emitted_psn",
  "emitted_bytes", "emitted_retransmission", "emitted_payload", "end_ns", "before_una_ord",
  "before_snd_una", "before_high_ord", "before_bytes_emitted", "before_packets_emitted",
  "before_acked_count", "before_pending_repair_count", "before_timer_generation",
  "before_active_timer_generation", "before_rto_deadline_ns", "before_retry_count",
  "before_exhausted", "before_pacer", "before_next_tick_ns", "before_status", "after_una_ord",
  "after_snd_una", "after_high_ord", "after_bytes_emitted", "after_packets_emitted",
  "after_acked_count", "after_pending_repair_count", "after_timer_generation",
  "after_active_timer_generation", "after_rto_deadline_ns", "after_retry_count",
  "after_exhausted", "after_pacer", "after_next_tick_ns", "after_status", "congestion_control",
  "after_last_frame_ns"]

def parseSenderCsv (content : String) (allowEmpty := false) : Except String (List SenderRow) :=
  parseCsvRows content senderSchema parseSenderRow allowEmpty

/-- The trace stores times in 64 bits. The protocol uses natural numbers.
A later deadline stays armed at the end of the clock so that an ACK can still
cancel it. A cancelled deadline already came from the previous trace state. -/
def onClock (step : RoceSelective.SelectiveSenderState × RoceSelective.TimerChange) :
    RoceSelective.SelectiveSenderState × RoceSelective.TimerChange :=
  let time := fun d : Nat => min d (2 ^ 64 - 1)
  ({ step.1 with activeTimer := step.1.activeTimer.map fun t => { t with deadlineNs := time t.deadlineNs } },
   { step.2 with armedDeadlineNs := step.2.armedDeadlineNs.map time })

/-- The step of the specification for a selective sender row. `rate` is the rate after the controller's
step. An illegal reply has none, and so has a row that lacks its input or its end. -/
def replaySenderStep (row : SenderRow) (rate stop : Nat) (state : RoceSelective.SelectiveSenderState) :
    Option (RoceSelective.SelectiveSenderState × Option Roce.Emission) :=
  let now := row.key.timeNs
  match row.kind with
  | .tick => some (RoceSelective.onTick row.config rate now stop state, none)
  | .frame =>
      row.endNs.bind fun end_ =>
        (RoceSelective.onFrame row.config rate now end_ stop state).map fun (after, emission, _) =>
          (after, some emission)
  | .ack =>
      row.inputAck.bind fun w =>
        (decodeAckWire row.config.sender.mtuBytes row.config.sender.totalBytes
          row.config.reorderPackets w).bind fun ack =>
          (RoceSelective.onAck row.config rate now stop ack state).map fun (after, _) => (after, none)
  | .nack =>
      row.inputNackPsn.bind fun psn =>
        let mtu := row.config.sender.mtuBytes
        if mtu = 0 || psn % mtu != 0 then none
        else
          let nack : RoceSelective.SelectiveNack :=
            { targetOrd := psn / mtu, targetPsn := psn, ceEcho := row.inputCeEcho.getD false }
          (RoceSelective.onNack row.config rate now stop nack state).map fun step => ((onClock step).1, none)
  | .timeout =>
      some ((onClock (RoceSelective.onTimeout row.config rate now stop state.timerGeneration state)).1, none)

/-- The event that a row of this kind comes from, and what it needs of the sender. -/
def checkSenderShape (row : SenderRow) (state : RoceSelective.SelectiveSenderState) : Except String Unit := do
  let at_ := requireAt "selective-sender" row.srcLine
  match row.kind with
  | .tick =>
      at_ (row.key.phase = 1 && state.pacer = .armed row.key.timeNs)
        "selective RoCE tick of a pacer not armed for this time"
  | .frame =>
      at_ (row.key.phase = 2 && state.pacer = .waiting)
        "selective RoCE frame of a sender that does not wait for the card"
      at_ (row.endNs.any (row.key.timeNs < ·)) "selective RoCE frame ends no later than it starts"
  | .ack | .nack => at_ (row.key.phase = 0) "selective RoCE reply must have phase 0"
  | .timeout =>
      at_ (row.key.phase = 1 &&
          RoceSelective.liveTimeout state row.key.timeNs state.timerGeneration)
        "selective RoCE timeout fires without an armed deadline at this time"

structure FlowState where
  config : RoceSelective.Config
  state : RoceSelective.SelectiveSenderState
  rateBps : Nat

structure SenderTrack where
  flows : Std.HashMap (Nat × Nat) FlowState := ∅
  stop : StopBounds := {}

/-- What the checker knows of a sender before its row. The first row of a sender is its first tick. -/
def knownFlow (row : SenderRow) (prior : Option FlowState) : FlowState :=
  prior.getD
    { config := row.config
      state := RoceSelective.initialSender row.key.timeNs false
      rateBps := row.config.sender.initialRateBps }

/-- Check a sender row against the state in which the row before it left the sender. `controllerRow` is the row of the
DCQCN controller at the same event. -/
def checkSenderItem (track : SenderTrack) (row : SenderRow) (controllerRow : Option DcqcnEventLog.Row) :
    Except String SenderTrack := do
  let at_ := requireAt "selective-sender" row.srcLine
  let current := knownFlow row (track.flows.get? (row.nodeId, row.flowId))
  at_ (RoceSelective.validConfig row.config) "invalid selective RoCE sender config"
  at_ (current.config = row.config) "selective RoCE sender config discontinuity"
  at_ (row.before = viewOfSender row.config current.rateBps current.state)
    "selective RoCE sender before-state is not where the sender stood"
  checkSenderShape row current.state
  let rate := (controllerRow.map (·.after.currentRateBps)).getD current.rateBps
  at_ (row.rateBps = rate) "selective RoCE rate differs from the DCQCN controller's current rate"
  match replaySenderStep row rate (stopFor none row.after.pacer) current.state with
  | none => throw s!"selective-sender: line {row.srcLine}: illegal selective ACK/NACK input"
  | some (state, emission) => do
      at_ (row.emission = emission) "selective RoCE sender emission mismatch"
      at_ (row.after = viewOfSender row.config rate state) "selective RoCE sender after-state mismatch"
      let stop ← checkStop none row.srcLine row.after.pacer track.stop
      pure
        { flows := track.flows.insert (row.nodeId, row.flowId) { config := row.config, state := state, rateBps := rate }
          stop := stop }

private def eventFlowKey (k : DaysExecutor.EventKey) (flowId : Nat) :
    Nat × Nat × Nat × Nat × Nat :=
  (k.timeNs, k.phase, k.originNode, k.originSeq, flowId)

def checkSenderRows (rows : List SenderRow) (dcqcn : List DcqcnEventLog.Row) :
    Except String Unit := do
  checkKeyOrder (·.key) (·.srcLine) rows
  let mut dcqcnByKey : Std.HashMap (Nat × Nat × Nat × Nat × Nat) DcqcnEventLog.Row := ∅
  for d in dcqcn do
    dcqcnByKey := dcqcnByKey.insert (eventFlowKey d.key d.flowId) d
  let mut track : SenderTrack := {}
  for row in rows do
    track ← checkSenderItem track row (dcqcnByKey.get? (eventFlowKey row.key row.flowId))
  track.stop.check

def checkSelectiveTrace (sender : List SenderRow) (receiver : List ReceiverRow)
    (dcqcn : List DcqcnEventLog.Row) : Except String Unit := do
  inRole "selective-receiver" (checkReceiverRows receiver)
  unless dcqcn.isEmpty do
    inRole "dcqcn" (DcqcnEventLog.checkRows dcqcn)
  checkSenderRows sender dcqcn

end LeanGuard.Days.RoceSelectiveEventLog
