import DaysExecutor.Event
import LeanGuard.Days.DcqcnEventLog
import LeanGuard.Days.MechanismEventLog
import LeanGuard.Days.Roce.Semantics
import LeanGuard.Shared.Check
import LeanGuard.Shared.Csv

namespace LeanGuard.Days.RoceEventLog

open LeanGuard.Shared
open LeanGuard.Days

/-! # Event-log checkers for RoCE queue pairs

`roce_receiver_transitions_csv` records each data arrival at a queue pair's receiver.
`roce_sender_transitions_csv` records each pacing tick, ACK, NACK, timeout or PFC restart
at its sender. The logs must agree on the CE mark echoed by each ACK or NACK.

Every check is linear in the number of rows: per-flow state lives in hash maps keyed by
`(node_id, flow_id)` or `flow_id`, never in a list searched per row.
-/

def parseBit (value : String) : Except String Bool :=
  match value with
  | "0" => pure false
  | "1" => pure true
  | other => throw s!"invalid bit: '{other}'"

def parseBounded (kind : String) (maximum : Nat) (value : String) : Except String Nat := do
  let parsed ← parseNat value
  if parsed ≤ maximum then
    pure parsed
  else
    throw s!"value exceeds {kind}: '{value}'"

def parseU64 (value : String) : Except String Nat :=
  parseBounded "u64" Roce.maxU64 value

def parseU128 (value : String) : Except String Nat :=
  parseBounded "u128" Roce.maxU128 value

def parseOptU64 (value : String) : Except String (Option Nat) :=
  parseOpt parseU64 value

def parseKey (idx : Std.HashMap String Nat) (fields : Array String) :
    Except String DaysExecutor.EventKey := do
  pure
    { timeNs := ← parseU64 (← getField idx fields "time_ns")
      phase := ← parseU64 (← getField idx fields "event_phase")
      originNode := ← parseU64 (← getField idx fields "event_origin_node")
      originSeq := ← parseU64 (← getField idx fields "event_origin_sequence") }

def withLine {α : Type} (lineNo : Nat) (result : Except String α) : Except String α :=
  match result with
  | .ok value => pure value
  | .error error => throw s!"line {lineNo}: {error}"

/-! ## Receiver rows -/

def parseAction : String → Except String Roce.Action
  | "ack" => pure .ack
  | "duplicate_ack" => pure .duplicateAck
  | "nack" => pure .nack
  | "nack_suppressed" => pure .nackSuppressed
  | "none" => pure .none
  | other => throw s!"invalid RoCE receiver action: '{other}'"

structure ReceiverRow where
  key : DaysExecutor.EventKey
  nodeId : Nat
  flowId : Nat
  config : Roce.ReceiverConfig
  packet : Roce.DataArrival
  packetSentTimeNs : Nat
  packetRetransmission : Bool
  action : Roce.Action
  feedbackAcknowledgment : Option Nat
  feedbackPayload : Option Nat
  feedbackCeEcho : Option Bool
  before : Roce.ReceiverState
  after : Roce.ReceiverState
  srcLine : Nat
  deriving DecidableEq, Repr

def parseReceiverState (fieldPrefix : String) (idx : Std.HashMap String Nat)
    (fields : Array String) : Except String Roce.ReceiverState := do
  let nackPsn ← parseOptU64 (← getField idx fields s!"{fieldPrefix}_last_nack_psn")
  let nackTime ← parseOptU64 (← getField idx fields s!"{fieldPrefix}_last_nack_time_ns")
  let lastNack ←
    match nackPsn, nackTime with
    | none, none => pure none
    | some psn, some time => pure (some { expectedPsn := psn, timeNs := time })
    | _, _ => throw s!"{fieldPrefix}_last_nack_psn and {fieldPrefix}_last_nack_time_ns must be both present or both blank"
  pure
    { expectedPsn := ← parseU64 (← getField idx fields s!"{fieldPrefix}_expected_psn")
      packetsSinceAck := ← parseU64 (← getField idx fields s!"{fieldPrefix}_packets_since_ack")
      lastNack := lastNack }

def parseReceiverRow (lineNo : Nat) (idx : Std.HashMap String Nat) (fields : Array String) :
    Except String ReceiverRow := withLine lineNo do
  pure
    { key := ← parseKey idx fields
      nodeId := ← parseU64 (← getField idx fields "node_id")
      flowId := ← parseU64 (← getField idx fields "flow_id")
      config :=
        { totalBytes := ← parseU64 (← getField idx fields "total_bytes")
          ackEveryPackets := ← parseU64 (← getField idx fields "ack_every_packets")
          nackIntervalNs := ← parseU64 (← getField idx fields "nack_interval_ns")
          duplicateAck := ← parseBit (← getField idx fields "duplicate_ack")
          ackSizeBytes := ← parseU64 (← getField idx fields "ack_size_bytes") }
      packet :=
        { psn := ← parseU64 (← getField idx fields "packet_psn")
          bytes := ← parseU64 (← getField idx fields "packet_bytes")
          ce := ← parseBit (← getField idx fields "packet_ce") }
      packetSentTimeNs := ← parseU64 (← getField idx fields "packet_sent_time_ns")
      packetRetransmission := ← parseBit (← getField idx fields "packet_retransmission")
      action := ← parseAction (← getField idx fields "action")
      feedbackAcknowledgment := ← parseOptU64 (← getField idx fields "feedback_acknowledgment")
      feedbackPayload := ← parseOptU64 (← getField idx fields "feedback_payload")
      feedbackCeEcho := ← parseOpt parseBit (← getField idx fields "feedback_ce_echo")
      before := ← parseReceiverState "before" idx fields
      after := ← parseReceiverState "after" idx fields
      srcLine := lineNo }

def parseReceiverCsv (content : String) (allowEmpty := false) : Except String (List ReceiverRow) :=
  parseCsvRows content
    ["time_ns", "event_phase", "event_origin_node", "event_origin_sequence", "node_id",
     "flow_id", "total_bytes", "ack_every_packets", "nack_interval_ns", "duplicate_ack",
     "ack_size_bytes", "packet_psn", "packet_bytes", "packet_sent_time_ns",
     "packet_retransmission", "packet_ce", "action", "feedback_acknowledgment",
     "feedback_payload", "feedback_ce_echo", "before_expected_psn",
     "before_packets_since_ack", "before_last_nack_psn", "before_last_nack_time_ns",
     "after_expected_psn", "after_packets_since_ack", "after_last_nack_psn",
     "after_last_nack_time_ns"]
    parseReceiverRow allowEmpty

def checkKeyOrder {α : Type} (key : α → DaysExecutor.EventKey) (line : α → Nat) :
    List α → Except String Unit
  | [] | [_] => pure ()
  | first :: second :: rest => do
      require (line second) (key first < key second) "duplicate or backward canonical event key"
      checkKeyOrder key line (second :: rest)

/-- Recompute the receiver action, feedback and next state for one data arrival. -/
def checkReceiverRow (row : ReceiverRow) : Except String Unit := do
  let line := row.srcLine
  require line (Roce.validReceiverConfig row.config) "invalid RoCE receiver configuration"
  require line (Roce.validReceiverState row.config row.before) "invalid RoCE receiver before-state"
  require line (Roce.validReceiverState row.config row.after) "invalid RoCE receiver after-state"
  require line (row.key.phase = 0) "RoCE data arrival must have phase 0"
  require line (row.packet.bytes > 0) "RoCE data packet has no bytes"
  require line (row.packet.bytes < 2 ^ 32) "RoCE data packet exceeds the ACK/NACK echo width"
  require line (row.packet.psn + row.packet.bytes ≤ row.config.totalBytes)
    "RoCE data packet extends beyond the queue pair's total bytes"
  require line (row.packetSentTimeNs < row.key.timeNs) "RoCE data packet arrives before it was sent"
  let expected := Roce.onData row.config row.before row.key.timeNs row.packet
  require line (row.action = expected.action) "RoCE receiver action mismatch"
  require line (row.feedbackAcknowledgment = expected.feedbackAcknowledgment)
    "RoCE feedback acknowledgment mismatch"
  require line (row.feedbackPayload.isSome = row.action.sendsFeedback)
    "RoCE feedback payload present iff an ACK or NACK was sent"
  require line (row.feedbackCeEcho = expected.feedbackCeEcho)
    "RoCE feedback CE echo is not the arriving packet's CE mark (or is present without feedback)"
  require line (row.after = expected.state) "RoCE receiver after-state mismatch"

/--
One pass in event order: per-receiver continuity (each row starts where the receiver's previous row ended, the first one
from the initial state, under one configuration) and the target's payload order: payload
sequences are allocated in event order, so every payload a receiver host allocates exceeds the
previous one. Each row is then checked against the semantics.
-/
def checkReceiverSequence (rows : List ReceiverRow) : Except String Unit := do
  let mut last : Std.HashMap Nat ReceiverRow := ∅
  let mut lastPayload : Std.HashMap Nat Nat := ∅
  for row in rows do
    match last.get? row.flowId with
    | none =>
        require row.srcLine (row.before = Roce.initialReceiver)
          s!"RoCE receiver first state is not initial (node_id={row.nodeId}, flow_id={row.flowId})"
    | some prior =>
        require row.srcLine (prior.nodeId = row.nodeId) "RoCE receiver changed hosts"
        require row.srcLine (prior.config = row.config)
          s!"RoCE receiver config discontinuity (node_id={row.nodeId}, flow_id={row.flowId})"
        require row.srcLine (prior.after = row.before)
          s!"RoCE receiver state discontinuity (node_id={row.nodeId}, flow_id={row.flowId})"
    checkReceiverRow row
    last := last.insert row.flowId row
    if let some payload := row.feedbackPayload then
      match lastPayload.get? row.nodeId with
      | some previous =>
          require row.srcLine (previous < payload)
            s!"RoCE receiver payloads out of allocation order (node_id={row.nodeId})"
      | none => pure ()
      lastPayload := lastPayload.insert row.nodeId payload

def checkReceiverRows (rows : List ReceiverRow) : Except String Unit := do
  checkKeyOrder (·.key) (·.srcLine) rows
  checkReceiverSequence rows

/-! ## Sender rows, joined with the DCQCN controller log -/

/-- Raises an error that names the log and the line it refers to. -/
def requireAt (role : String) (lineNo : Nat) (cond : Bool) (msg : String) : Except String Unit :=
  if cond then pure () else throw s!"{role}: line {lineNo}: {msg}"

def inRole {α : Type} (role : String) (result : Except String α) : Except String α :=
  match result with
  | .ok value => pure value
  | .error error => throw s!"{role}: {error}"

inductive SenderKind
  | tick
  | ack
  | nack
  | timeout
  /-- A PFC RESUME restarted a pacer parked by a paused tick. -/
  | resume
  deriving DecidableEq, Repr

def parseSenderKind : String → Except String SenderKind
  | "tick" => pure .tick
  | "ack" => pure .ack
  | "nack" => pure .nack
  | "timeout" => pure .timeout
  | "resume" => pure .resume
  | other => throw s!"invalid RoCE sender kind: '{other}'"

def parsePacer : String → Except String Roce.Pacer
  | "armed" => pure .armed
  | "parked" => pure .parked
  | "stopped" => pure .stopped
  | other => throw s!"invalid RoCE pacer state: '{other}'"

def parseCongestionControl : String → Except String Roce.CongestionControl
  | "dcqcn" => pure .dcqcn
  | "none" => pure .none
  | other => throw s!"invalid RoCE congestion_control: '{other}'"

def parseStatus : String → Except String Roce.Status
  | "scheduled" => pure .scheduled
  | "blocked" => pure .blocked
  | "finished" => pure .finished
  | "stopped" => pure .stopped
  | other => throw s!"invalid generator status: '{other}'"

structure SenderRow where
  key : DaysExecutor.EventKey
  nodeId : Nat
  flowId : Nat
  kind : SenderKind
  /-- The tick found the pair's data class paused on its host's egress. -/
  classPaused : Bool
  /-- The tick found the pair's window closed after checking for a pause. -/
  windowBlocked : Bool
  /-- The pair's data priority (`0..=7`). -/
  dataClass : Nat
  config : Roce.SenderConfig
  rateBps : Option Nat
  inputAcknowledgment : Option Nat
  /-- The CE mark echoed by an ACK or NACK. Other rows carry `none`. -/
  inputCeEcho : Option Bool
  emitted : Bool
  emission : Option Roce.Emission
  emittedPayload : Option Nat
  before : Roce.SenderState
  after : Roce.SenderState
  /-- Earliest potential rate change after applying due updates and feedback.
  The value is `maxU64` when no rate change is armed. -/
  controllerDueNs : Nat
  srcLine : Nat
  deriving DecidableEq, Repr

/-- Parse one side of the sender transition. The grid anchor column is
`first_pacing_time_ns` before the transition and `after_grid_anchor_ns` after it. -/
def parseSenderState (fieldPrefix anchorColumn : String) (idx : Std.HashMap String Nat)
    (fields : Array String) : Except String Roce.SenderState := do
  pure
    { nextPsn := ← parseU64 (← getField idx fields s!"{fieldPrefix}_next_psn")
      sndUna := ← parseU64 (← getField idx fields s!"{fieldPrefix}_snd_una")
      bytesEmitted := ← parseU64 (← getField idx fields s!"{fieldPrefix}_bytes_emitted")
      packetsEmitted := ← parseU64 (← getField idx fields s!"{fieldPrefix}_packets_emitted")
      creditQuanta := ← parseU128 (← getField idx fields s!"{fieldPrefix}_credit_quanta")
      rtoDeadlineNs := ← parseOptU64 (← getField idx fields s!"{fieldPrefix}_rto_deadline_ns")
      pacer := ← parsePacer (← getField idx fields s!"{fieldPrefix}_pacer")
      nextTickNs := ← parseOptU64 (← getField idx fields s!"{fieldPrefix}_next_tick_ns")
      status := ← parseStatus (← getField idx fields s!"{fieldPrefix}_status")
      gridAnchorNs := ← parseU64 (← getField idx fields anchorColumn) }

def parseSenderRow (lineNo : Nat) (idx : Std.HashMap String Nat) (fields : Array String) :
    Except String SenderRow := withLine lineNo do
  -- The schema requires the pause, window and rate columns even when their features
  -- are disabled.
  let classPaused ← parseBit (← getField idx fields "class_paused")
  let windowBlocked ← parseBit (← getField idx fields "window_blocked")
  let windowBytes ← parseU64 (← getField idx fields "window_bytes")
  let variableWindow ← parseBit (← getField idx fields "variable_window")
  let maximumRateBps ← parseU64 (← getField idx fields "maximum_rate_bps")
  let initialRateBps ← parseU64 (← getField idx fields "initial_rate_bps")
  let congestionControl ← parseCongestionControl (← getField idx fields "congestion_control")
  let dataClass ← do
    let value ← parseNat (← getField idx fields "data_class")
    if value ≤ 7 then pure value else throw s!"data_class exceeds 7: '{value}'"
  let emitted ← parseBit (← getField idx fields "emitted")
  let psn ← parseOptU64 (← getField idx fields "emitted_psn")
  let bytes ← parseOptU64 (← getField idx fields "emitted_bytes")
  let retransmission ← parseOpt parseBit (← getField idx fields "emitted_retransmission")
  let payload ← parseOptU64 (← getField idx fields "emitted_payload")
  let emission ←
    match emitted, psn, bytes, retransmission, payload with
    | true, some psn, some bytes, some retransmission, some _ =>
        pure (some { psn := psn, bytes := bytes, retransmission := retransmission })
    | false, none, none, none, none => pure none
    | _, _, _, _, _ => throw "emitted_* fields must be present iff emitted = 1"
  pure
    { key := ← parseKey idx fields
      nodeId := ← parseU64 (← getField idx fields "node_id")
      flowId := ← parseU64 (← getField idx fields "flow_id")
      kind := ← parseSenderKind (← getField idx fields "kind")
      classPaused := classPaused
      windowBlocked := windowBlocked
      dataClass := dataClass
      config :=
        { mtuBytes := ← parseU64 (← getField idx fields "mtu_bytes")
          totalBytes := ← parseU64 (← getField idx fields "total_bytes")
          pacingIntervalNs := ← parseU64 (← getField idx fields "pacing_interval_ns")
          rtoNs := ← parseU64 (← getField idx fields "rto_ns")
          windowBytes := windowBytes
          variableWindow := variableWindow
          maximumRateBps := maximumRateBps
          initialRateBps := initialRateBps
          congestionControl := congestionControl }
      rateBps := ← parseOptU64 (← getField idx fields "rate_bps")
      inputAcknowledgment := ← parseOptU64 (← getField idx fields "input_acknowledgment")
      inputCeEcho := ← parseOpt parseBit (← getField idx fields "input_ce_echo")
      emitted := emitted
      emission := emission
      emittedPayload := payload
      before := ← parseSenderState "before" "first_pacing_time_ns" idx fields
      after := ← parseSenderState "after" "after_grid_anchor_ns" idx fields
      controllerDueNs := ← parseU64 (← getField idx fields "controller_due_ns")
      srcLine := lineNo }

/-- Columns written by `roce_sender_transitions_csv`. Columns 46–48 identify congestion
control, the grid anchor after the transition and the next possible controller rate change. -/
def senderSchema : List String := [
    "time_ns",
    "event_phase",
    "event_origin_node",
    "event_origin_sequence",
    "node_id",
    "flow_id",
    "kind",
    "class_paused",
    "window_blocked",
    "data_class",
    "mtu_bytes",
    "total_bytes",
    "pacing_interval_ns",
    "first_pacing_time_ns",
    "rto_ns",
    "window_bytes",
    "variable_window",
    "maximum_rate_bps",
    "initial_rate_bps",
    "rate_bps",
    "input_acknowledgment",
    "input_ce_echo",
    "emitted",
    "emitted_psn",
    "emitted_bytes",
    "emitted_retransmission",
    "emitted_payload",
    "before_next_psn",
    "before_snd_una",
    "before_bytes_emitted",
    "before_packets_emitted",
    "before_credit_quanta",
    "before_rto_deadline_ns",
    "before_pacer",
    "before_next_tick_ns",
    "before_status",
    "after_next_psn",
    "after_snd_una",
    "after_bytes_emitted",
    "after_packets_emitted",
    "after_credit_quanta",
    "after_rto_deadline_ns",
    "after_pacer",
    "after_next_tick_ns",
    "after_status",
    "congestion_control",
    "after_grid_anchor_ns",
    "controller_due_ns"]

/-- Require every column of `senderSchema` and name any missing columns. -/
def parseSenderCsv (content : String) (allowEmpty := false) : Except String (List SenderRow) :=
  parseCsvRows content senderSchema parseSenderRow allowEmpty
    (missingMessage := "sender log lacks required column(s)")

/-- Merge sender and DCQCN rows by event key and flow, then add host PFC records.
A queue pair's controller has no events of its own. Keep unmatched DCQCN rows so the
checker can reject any controller transition without a corresponding sender transition. -/
inductive SenderItem
  | sender (row : SenderRow) (controller : Option DcqcnEventLog.Row)
  | dcqcn (row : DcqcnEventLog.Row)
  /-- A PAUSE or RESUME at a queue pair's host. -/
  | pfc (row : MechanismEventLog.PfcLog.Row)

def SenderItem.key : SenderItem → DaysExecutor.EventKey
  | .sender row _ => row.key
  | .dcqcn row => row.key
  | .pfc row => row.key

/-- Merges the host PFC records into the key-ordered sender items (linear). On an equal key the
PFC record comes first: a RESUME's `resume` rows carry the RESUME's own key. -/
def mergePfc : List MechanismEventLog.PfcLog.Row → List SenderItem → List SenderItem →
    List SenderItem
  | [], [], acc => acc.reverse
  | p :: ps, [], acc => mergePfc ps [] (.pfc p :: acc)
  | [], i :: is, acc => mergePfc [] is (i :: acc)
  | p :: ps, i :: is, acc =>
      if p.key ≤ i.key then mergePfc ps (i :: is) (.pfc p :: acc)
      else mergePfc (p :: ps) is (i :: acc)
termination_by ps is => ps.length + is.length

/-- `(event key, flow)` order: the sender log's order (its rows sharing a key are `resume` rows in
`flow_id` order) and the DCQCN log's. -/
def keyFlowLt (left : DaysExecutor.EventKey × Nat) (right : DaysExecutor.EventKey × Nat) : Bool :=
  left.1 < right.1 || (left.1 = right.1 && left.2 < right.2)

/-- Merges the two `(event key, flow)`-ordered logs, pairing the rows of one pair at one key
(linear). -/
def mergeLogs : List SenderRow → List DcqcnEventLog.Row → List SenderItem → List SenderItem
  | [], [], acc => acc.reverse
  | s :: ss, [], acc => mergeLogs ss [] (.sender s none :: acc)
  | [], d :: ds, acc => mergeLogs [] ds (.dcqcn d :: acc)
  | s :: ss, d :: ds, acc =>
      if keyFlowLt (d.key, d.flowId) (s.key, s.flowId) then mergeLogs (s :: ss) ds (.dcqcn d :: acc)
      else if keyFlowLt (s.key, s.flowId) (d.key, d.flowId) then
        mergeLogs ss (d :: ds) (.sender s none :: acc)
      else mergeLogs ss ds (.sender s (some d) :: acc)
termination_by ss ds => ss.length + ds.length

/-- What the sender checker tracks per queue pair `(node_id, flow_id)`. -/
structure FlowTrack where
  config : Roce.SenderConfig
  /-- The state after the pair's last transition. -/
  state : Roce.SenderState
  /-- The current rate. It remains unknown while the only ticks were paused and no
  DCQCN row has revealed the rate. -/
  rateBps : Option Nat
  /-- Armed statuses constrain an unknown rate to `[rateLow, rateHigh)`.
  An absent upper bound leaves the interval open above. -/
  rateLow : Nat
  rateHigh : Option Nat
  /-- The pair's controller after its last DCQCN row; `none` before its first one, while the
  controller is pristine: unarmed, so nothing is due and its rate is the configured initial rate. -/
  controller : Option Dcqcn.State
  /-- A paused tick parked the pacer and it has not restarted since. A host RESUME
  can restart it if packets remain. -/
  pauseParked : Bool
  /-- The data class stays constant for the life of the pair. -/
  dataClass : Nat
  /-- Earliest restart time while the window keeps the pacer parked. A window-blocked tick
  sets the floor to `time_ns`. A send that closes the window with packets remaining
  sets it to `time_ns + pacing_interval_ns`. -/
  windowParkFloor : Option Nat

/--
Each armed pacing tick or retransmission timeout contributes a pending `(time, rank, name)`.
The controller owns no separate events. A full run executes all live events through
`stop_time_ns` in `EventKey` order, so a later row cannot skip a pending event.
-/
def pendingEvents (flow : FlowTrack) : List (Nat × Nat × String) :=
  let tick :=
    if flow.state.pacer = .armed then flow.state.nextTickNs.map (fun t => (t, 0, "RoCE pacing tick"))
    else none
  let timeout := flow.state.rtoDeadlineNs.map (fun t => (t, 1, "RoCE timeout"))
  [tick, timeout].filterMap id

/--
A row may occur no later than the pair's earliest pending event. An arrival (phase 0)
precedes a timer at the same instant. Two timers on one host can also share an instant.
Their order depends on origin sequences that the pending state does not record.
-/
def checkPending (role : String) (lineNo : Nat) (source : Nat × Nat) (flow : FlowTrack)
    (timeNs : Nat) : Except String Unit := do
  for (pendingNs, _, name) in pendingEvents flow do
    requireAt role lineNo (timeNs ≤ pendingNs)
      s!"pending {name} at {pendingNs} did not fire before this row (node_id={source.1}, flow_id={source.2})"

/-- The stop-time decisions the log implies, when the stop time is not given. -/
structure StopBounds where
  latestWithin : Option (Nat × Nat) := none
  earliestBeyond : Option (Nat × Nat) := none

/-- Pairs still awaiting a `resume` row at the key of the host RESUME that restarts them. -/
structure ResumeExpectation where
  key : DaysExecutor.EventKey
  node : Nat
  dataClass : Nat
  pfcLine : Nat
  remaining : Std.HashSet Nat

structure SenderTrack where
  flows : Std.HashMap (Nat × Nat) FlowTrack := ∅
  lastPayload : Std.HashMap Nat Nat := ∅
  stop : StopBounds := {}
  /-- Whether the host controller set for `(node, controlled_link, priority)` is nonempty. -/
  hostAsserted : Std.HashMap (Nat × Nat × Nat) Bool := ∅
  /-- Number of controlled links asserting a pause for each `(node, priority)`. -/
  hostPausedLinks : Std.HashMap (Nat × Nat) Nat := ∅
  /-- Flows parked by a paused tick, grouped by `(node, data class)`. -/
  pauseParkedIndex : Std.HashMap (Nat × Nat) (Std.HashSet Nat) := ∅
  expectation : Option ResumeExpectation := none

/-- The row-local shape rules of a sender row: phase, which optional fields are present, and the
validity of its configuration and states. -/
def checkSenderShape (row : SenderRow) : Except String Unit := do
  let at_ := requireAt "sender" row.srcLine
  at_ (Roce.validSenderConfig row.config) "invalid RoCE sender configuration"
  at_ (Roce.validSenderState row.config row.before) "invalid RoCE sender before-state"
  at_ (Roce.validSenderState row.config row.after) "invalid RoCE sender after-state"
  at_ (!row.classPaused || row.kind = .tick) "RoCE class_paused set on a non-tick row"
  at_ (!row.windowBlocked || (row.kind = .tick && !row.classPaused))
    "RoCE window_blocked set on a non-tick row or with class_paused"
  at_ (row.inputCeEcho.isSome = (row.kind = .ack || row.kind = .nack))
    "RoCE input_ce_echo present iff the row is an ACK or NACK"
  match row.kind with
  | .tick =>
      at_ (row.key.phase = 1) "RoCE pacing tick must have phase 1"
      at_ row.inputAcknowledgment.isNone "RoCE tick row carries an acknowledgment"
      if row.classPaused then
        at_ (row.rateBps.isNone && !row.emitted) "RoCE paused tick credits or emits"
      else if row.windowBlocked then
        at_ (row.rateBps.isNone && !row.emitted) "RoCE window-blocked tick credits or emits"
      else
        at_ (row.rateBps.isSome = (row.before.nextPsn < row.config.totalBytes))
          "RoCE tick rate present iff the tick credits"
      at_ (row.before.pacer = .armed && row.before.nextTickNs = some row.key.timeNs)
        "RoCE tick of a pacer not armed for this time"
  | .ack | .nack =>
      at_ (row.key.phase = 0) "RoCE ACK or NACK arrival must have phase 0"
      at_ row.inputAcknowledgment.isSome "RoCE ACK or NACK row has no acknowledgment"
      at_ (row.rateBps.isNone && !row.emitted) "RoCE ACK or NACK row credits or emits"
      at_ (row.inputAcknowledgment.all (· ≤ row.before.bytesEmitted))
        "RoCE acknowledgment above the sender's high-water mark"
  | .resume =>
      at_ (row.key.phase = 0) "RoCE resume must have phase 0"
      at_ (row.rateBps.isNone && row.inputAcknowledgment.isNone && !row.emitted)
        "RoCE resume row credits, emits or carries an acknowledgment"
  | .timeout =>
      at_ (row.key.phase = 1) "RoCE timeout must have phase 1"
      at_ (row.rateBps.isNone && row.inputAcknowledgment.isNone && !row.emitted)
        "RoCE timeout row credits, emits or carries an acknowledgment"
      at_ (row.before.rtoDeadlineNs = some row.key.timeNs)
        "RoCE timeout fires without an armed deadline at this time"

/-- Records or checks the one stop-time comparison a transition made. -/
def checkStop (stopTimeNs : Option Nat) (row : SenderRow) (query : Option Nat) (withinStop : Bool)
    (bounds : StopBounds) : Except String StopBounds := do
  match query with
  | none => pure bounds
  | some tick =>
      match stopTimeNs with
      | some stop =>
          requireAt "sender" row.srcLine (withinStop = decide (tick ≤ stop))
            s!"RoCE pacer stop decision contradicts stop_time_ns={stop} (tick {tick})"
          pure bounds
      | none =>
          if withinStop then
            pure { bounds with
              latestWithin :=
                match bounds.latestWithin with
                | some (latest, line) => if tick > latest then some (tick, row.srcLine) else some (latest, line)
                | none => some (tick, row.srcLine) }
          else
            pure { bounds with
              earliestBeyond :=
                match bounds.earliestBeyond with
                | some (earliest, line) => if tick < earliest then some (tick, row.srcLine) else some (earliest, line)
                | none => some (tick, row.srcLine) }

/--
Narrow the possible rates using an armed status. A `scheduled` rate must reach the
threshold and a `blocked` rate must stay below it. Reject an empty interval.
-/
def boundRate (lineNo : Nat) (source : Nat × Nat) (threshold : Nat) (status : Roce.Status)
    (low : Nat) (high : Option Nat) : Except String (Nat × Option Nat) := do
  let (low, high) ←
    match status with
    | .scheduled => pure (max low threshold, high)
    | .blocked => pure (low, some (match high with | some h => min h threshold | none => threshold))
    | _ => throw s!"sender: line {lineNo}: invalid RoCE sender after-state"
  requireAt "sender" lineNo (high.all (low < ·))
    s!"RoCE statuses predicted before the rate was known fit no controller rate (node_id={source.1}, flow_id={source.2})"
  pure (low, high)

/-- The rate revealed by the first crediting tick or DCQCN row must satisfy every bound
implied by the pair's earlier statuses. -/
def revealRate (role : String) (lineNo : Nat) (source : Nat × Nat) (rate low : Nat)
    (high : Option Nat) : Except String Unit :=
  requireAt role lineNo (low ≤ rate && high.all (rate < ·))
    s!"RoCE status predicted before the rate was known contradicts the controller rate {rate} (node_id={source.1}, flow_id={source.2})"

/--
Check the controller transition at this sender row, starting from the previous DCQCN
state or an unarmed controller. A DCQCN pair must have a row at the same key exactly
when one or more of the following conditions hold.

* An ACK or NACK echoes CE and leaves the pair incomplete. This requires a `feedback` row.
* An ACK completes the pair. An `advance` row freezes the controller.
* A rate change is due strictly before `time_ns + event_phase`, the arrival time for phase 0
  or one nanosecond after the timer time for phase 1. This requires an `advance` row unless
  the transition already requires a `feedback` row. The DCQCN checker recomputes the updates.

A frozen controller emits no further rows. Return the updated rate (`none` while unknown)
and controller state.
-/
def checkControllerJoin (row : SenderRow) (controllerRow : Option DcqcnEventLog.Row)
    (controller : Option Dcqcn.State) (knownRate : Option Nat) (rateLow : Nat)
    (rateHigh : Option Nat) : Except String (Option Nat × Option Dcqcn.State) := do
  let at_ := requireAt "sender" row.srcLine
  let source := (row.nodeId, row.flowId)
  let total := row.config.totalBytes
  let bound := row.key.timeNs + row.key.phase
  let completeBefore := row.before.sndUna ≥ total
  let due := !completeBefore &&
    controller.any (fun c => min (Dcqcn.increaseDue c) (Dcqcn.decreaseDue c) < bound)
  let feedback := (row.kind = .ack || row.kind = .nack) && row.inputCeEcho = some true &&
    row.after.sndUna < total
  let froze := !completeBefore && row.after.sndUna ≥ total
  -- A fixed-rate pair never writes DCQCN rows, even for a CE echo or completion.
  -- `checkSenderItem` checks each known rate against the configured initial rate.
  if row.config.congestionControl = .none then
    if let some d := controllerRow then
      throw s!"dcqcn: line {d.srcLine}: DCQCN row of a queue pair without congestion control (node_id={d.nodeId}, flow_id={d.flowId})"
    return (knownRate, controller)
  match controllerRow with
  | none =>
      at_ (!feedback)
        s!"RoCE ACK or NACK echoes CE on an incomplete queue pair but has no DCQCN feedback row (node_id={row.nodeId}, flow_id={row.flowId})"
      at_ (!froze)
        s!"RoCE ACK completes the queue pair but has no DCQCN row freezing its controller (node_id={row.nodeId}, flow_id={row.flowId})"
      at_ (!due)
        s!"RoCE transition has no DCQCN row although a controller rate instant is due before {bound} (node_id={row.nodeId}, flow_id={row.flowId})"
      pure (knownRate, controller)
  | some d =>
      let atD := requireAt "dcqcn" d.srcLine
      atD (d.nodeId = row.nodeId)
        s!"DCQCN row of flow {d.flowId} at another node's RoCE sender row (node_id={d.nodeId})"
      atD (feedback || froze || due)
        s!"DCQCN row at a RoCE transition that brings no ECN echo, completion or due rate instant (node_id={d.nodeId}, flow_id={d.flowId})"
      atD (d.kind = (if feedback then .feedback else .advance))
        s!"DCQCN row kind is not its RoCE transition's: feedback for an echoing ACK or NACK, advance otherwise (node_id={d.nodeId}, flow_id={d.flowId})"
      atD (d.frozen = froze)
        s!"DCQCN freeze is not the RoCE transition that completes the queue pair (node_id={d.nodeId}, flow_id={d.flowId})"
      atD (d.config.maximumRateBps = row.config.maximumRateBps)
        s!"DCQCN maximum rate differs from the queue pair's maximum_rate_bps (node_id={d.nodeId}, flow_id={d.flowId})"
      atD (d.config.initialRateBps = row.config.initialRateBps)
        s!"DCQCN initial rate differs from the queue pair's initial_rate_bps (node_id={d.nodeId}, flow_id={d.flowId})"
      if let some c := controller then
        atD (d.before = c)
          s!"DCQCN row does not continue the queue pair's controller (node_id={d.nodeId}, flow_id={d.flowId})"
      match knownRate with
      | some rate =>
          atD (d.before.currentRateBps = rate)
            "DCQCN rate differs from the queue pair's tracked controller rate"
      | none =>
          -- The first DCQCN row reveals the rate before this transition.
          revealRate "dcqcn" d.srcLine source d.before.currentRateBps rateLow rateHigh
      pure (some d.after.currentRateBps, some d.after)

/-- Sender replay after the controller join. The stop check separately
validates the choice of branch whenever a tick is requested. -/
def replaySender (row : SenderRow) (rate : Nat) (windowParkFloor : Option Nat) :
    Roce.SenderResult :=
  let withinStop := row.after.pacer != .stopped
  match row.kind, row.inputAcknowledgment with
  | .tick, _ =>
      if row.classPaused then Roce.onPausedTick row.config rate row.before
      else if row.windowBlocked then Roce.onWindowBlockedTick row.config rate row.before
      else Roce.onTick row.config rate rate row.key.timeNs row.controllerDueNs withinStop row.before
  | .ack, some value =>
      Roce.onFeedback row.config rate row.key.timeNs value row.controllerDueNs false
        row.inputCeEcho withinStop windowParkFloor row.before
  | .nack, some value =>
      Roce.onFeedback row.config rate row.key.timeNs value row.controllerDueNs true
        row.inputCeEcho withinStop windowParkFloor row.before
  | .timeout, _ => Roce.onTimeout row.config rate row.key.timeNs withinStop row.before
  | .resume, _ => Roce.onResume row.config rate row.key.timeNs withinStop row.before
  | _, none => { state := row.before, emission := none, stopQuery := none }

/-- The floor carried into the next sender transition. -/
def replayFloor (row : SenderRow) (windowParkFloor : Option Nat) : Option Nat :=
  -- A window-blocked tick sets the floor to `time_ns`. A send that closes the window
  -- with packets left sets it to `time_ns + pacing_interval_ns`. ACKs and NACKs
  -- preserve the floor while the pair remains parked and incomplete. All other
  -- transitions clear it.
  let closingParkFloor : Option Nat :=
    if row.kind = .tick && !row.classPaused && !row.windowBlocked &&
        row.emitted && row.after.pacer = .parked && row.after.nextPsn < row.config.totalBytes then
      some (row.key.timeNs + row.config.pacingIntervalNs)
    else
      none
  let nowWindowParkFloor : Option Nat :=
    if row.windowBlocked then some row.key.timeNs
    else if let some f := closingParkFloor then some f
    else if (row.kind = .ack || row.kind = .nack) && row.after.pacer = .parked &&
        row.after.sndUna < row.config.totalBytes then
      windowParkFloor
    else
      none
  nowWindowParkFloor

/-- Check a sender transition against the tracked state, controller and pacing rate,
then update the per-pair state and shared bounds. -/
def checkSenderItem (stopTimeNs : Option Nat) (track : SenderTrack) (row : SenderRow)
    (controllerRow : Option DcqcnEventLog.Row) : Except String SenderTrack := do
  let at_ := requireAt "sender" row.srcLine
  let source := (row.nodeId, row.flowId)
  let prior := track.flows.get? source
  -- Continuity: the first row starts from the initial state, later rows where the pair stood.
  let (knownRate, rateLow, rateHigh) ←
    match prior with
    | none => do
        match row.rateBps with
        | some rate =>
            at_ (row.kind = .tick &&
                row.before = Roce.initialSender row.config row.before.gridAnchorNs rate)
              s!"RoCE sender first state is not initial (node_id={row.nodeId}, flow_id={row.flowId})"
            pure (some rate, 0, none)
        | none =>
            -- A paused first tick earns no credit and records no rate. Compare all other
            -- fields with the initial state and use the armed status to bound the rate.
            if row.kind = .tick && row.classPaused then
              let initial := Roce.initialSender row.config row.before.gridAnchorNs 0
              at_ ({ initial with status := row.before.status } = row.before)
                s!"RoCE sender first state is not initial (node_id={row.nodeId}, flow_id={row.flowId})"
              match Roce.statusThreshold row.config initial with
              | some threshold => do
                  let (low, high) ← boundRate row.srcLine source threshold row.before.status 0 none
                  pure (none, low, high)
              | none => do
                  at_ (row.before = initial)
                    s!"RoCE sender first state is not initial (node_id={row.nodeId}, flow_id={row.flowId})"
                  pure (none, 0, none)
            else
              throw s!"sender: line {row.srcLine}: RoCE queue pair's first row is neither a crediting tick nor a class-paused tick (node_id={row.nodeId}, flow_id={row.flowId})"
    | some flow => do
        at_ (flow.config = row.config)
          s!"RoCE sender config discontinuity (node_id={row.nodeId}, flow_id={row.flowId})"
        at_ (flow.dataClass = row.dataClass)
          s!"RoCE data_class discontinuity (node_id={row.nodeId}, flow_id={row.flowId})"
        at_ (flow.state = row.before)
          s!"RoCE sender state discontinuity (node_id={row.nodeId}, flow_id={row.flowId})"
        pure (flow.rateBps, flow.rateLow, flow.rateHigh)
  checkSenderShape row
  -- No pending event may have a time strictly earlier than this row.
  match prior with
  | some flow => checkPending "sender" row.srcLine source flow row.key.timeNs
  | none =>
      checkPending "sender" row.srcLine source
        { config := row.config, state := row.before, rateBps := knownRate, rateLow := rateLow,
          rateHigh := rateHigh, controller := none, pauseParked := false,
          dataClass := row.dataClass, windowParkFloor := none }
        row.key.timeNs
  let pauseParked := prior.map (·.pauseParked) |>.getD false
  if row.kind = .resume then
    at_ pauseParked
      s!"RoCE resume of a queue pair not parked by a pause (node_id={row.nodeId}, flow_id={row.flowId})"
  -- The controller's transition at this row comes first: the row reads the rate it leaves.
  let (knownRate, controller) ←
    checkControllerJoin row controllerRow (prior.bind (·.controller)) knownRate rateLow rateHigh
  -- Column 48 records the earliest increase or decrease due after applying this
  -- transition's updates and feedback, or `maxU64` when none is armed.
  let expectedDue :=
    match controller with
    | none => Roce.maxU64
    | some c => min (Dcqcn.increaseDue c) (Dcqcn.decreaseDue c)
  at_ (row.controllerDueNs = expectedDue)
    s!"RoCE controller_due_ns ({row.controllerDueNs}) differs from the controller's due instant ({expectedDue})"
  -- The first crediting tick must satisfy any bounds set before the rate was known.
  let knownRate ←
    match knownRate, row.rateBps with
    | none, some revealed => do
        revealRate "sender" row.srcLine source revealed rateLow rateHigh
        pure (some revealed)
    | known, _ => pure known
  let rate := knownRate.getD 0
  -- Until the first DCQCN row, a known rate must equal the configured initial rate.
  -- For fixed-rate pairs this holds throughout the run.
  if controller.isNone then
    at_ (knownRate.all (· = row.config.initialRateBps))
      s!"RoCE rate of a pair whose controller is pristine is not its initial_rate_bps (node_id={row.nodeId}, flow_id={row.flowId})"
  -- A tick credits at the controller's rate as of the tick: `materialize(controller, time + 1)`.
  at_ (row.rateBps.all (· = rate)) "RoCE tick rate differs from the DCQCN controller's current rate"
  -- On an unpaused tick with data left to send, the window at the tick's current
  -- rate determines whether the sender is window-blocked.
  if row.kind = .tick && !row.classPaused && row.before.nextPsn < row.config.totalBytes then
    let closed := knownRate.isSome && Roce.windowBound row.config rate row.before
    if row.windowBlocked then
      at_ closed "RoCE window-blocked tick finds the window open"
    else
      at_ (!closed) "RoCE tick credits inside a closed window"
  else
    at_ (!row.windowBlocked) "RoCE window-blocked tick with nothing to send"
  let withinStop := row.after.pacer != .stopped
  let windowParkFloor := prior.bind (·.windowParkFloor)
  let expected := replaySender row rate windowParkFloor
  -- The executor's fixed-width arithmetic: anything beyond it is an execution error, not a row.
  at_ (row.before.creditQuanta + Roce.tickCredit row.config (row.rateBps.getD 0) ≤ Roce.maxU128)
    "RoCE pacing credit exceeds u128"
  at_ (expected.stopQuery.all (· ≤ Roce.maxU64) &&
      row.key.timeNs + row.config.rtoNs ≤ Roce.maxU64)
    "RoCE timer exceeds u64"
  at_ (row.kind != .resume || expected.stopQuery.isSome) "RoCE resume of a pacer that cannot restart"
  at_ (row.emission = expected.emission) "RoCE emission mismatch"
  -- While the rate is unknown, credit must be zero. A rate-dependent armed status
  -- narrows the interval of possible rates. Compare every other field exactly,
  -- including the status whenever it is independent of the rate.
  let (rateLow, rateHigh) ←
    match knownRate, Roce.statusThreshold row.config expected.state with
    | none, some threshold => do
        at_ (expected.state.creditQuanta = 0) "RoCE credit while the rate is unknown"
        at_ ({ expected.state with status := row.after.status } = row.after)
          "RoCE sender after-state mismatch"
        boundRate row.srcLine source threshold row.after.status rateLow rateHigh
    | _, _ => do
        at_ (row.after = expected.state) "RoCE sender after-state mismatch"
        pure (rateLow, rateHigh)
  let stop ← checkStop stopTimeNs row expected.stopQuery withinStop track.stop
  -- Payloads are allocated in event order on each node.
  let lastPayload ←
    match row.emittedPayload with
    | none => pure track.lastPayload
    | some payload => do
        match track.lastPayload.get? row.nodeId with
        | some previous =>
            at_ (previous < payload)
              s!"RoCE sender payloads out of allocation order (node_id={row.nodeId})"
        | none => pure ()
        pure (track.lastPayload.insert row.nodeId payload)
  let nowPauseParked := row.classPaused || (pauseParked && row.after.pacer = .parked)
  let nowWindowParkFloor := replayFloor row windowParkFloor
  let pauseParkedIndex :=
    if nowPauseParked == pauseParked then track.pauseParkedIndex
    else
      let slot := (row.nodeId, row.dataClass)
      let flows := track.pauseParkedIndex.getD slot ∅
      track.pauseParkedIndex.insert slot
        (if nowPauseParked then flows.insert row.flowId else flows.erase row.flowId)
  pure
    { track with
      pauseParkedIndex := pauseParkedIndex
      flows := track.flows.insert source
        { config := row.config, state := row.after, rateBps := knownRate, rateLow := rateLow,
          rateHigh := rateHigh, controller := controller
          -- Set by a paused tick; cleared by any restart (the pacer leaves `parked`).
          pauseParked := nowPauseParked
          dataClass := row.dataClass
          windowParkFloor := nowWindowParkFloor }
      lastPayload := lastPayload
      stop := stop }

/-- `(time, node, flow, rank)` lexicographic order, to name the earliest unfired event whatever the
hash map's iteration order. -/
def earlierPending (a b : Nat × Nat × Nat × Nat × String) : Bool :=
  a.1 < b.1 || (a.1 = b.1 && (a.2.1 < b.2.1 || (a.2.1 = b.2.1 &&
    (a.2.2.1 < b.2.2.1 || (a.2.2.1 = b.2.2.1 && a.2.2.2.1 < b.2.2.2.1)))))

/--
At the end of the log, no pair may hold a pending event at or before the stop time: the run would
have executed it. Without a given stop time, the bound is the latest time the log shows to be at or
before the stop (any logged event, any armed tick).
-/
def checkPendingAtEnd (stopTimeNs horizonNs : Option Nat) (latestEvent : Nat)
    (track : SenderTrack) : Except String Unit := do
  if let some (beyond, line) := track.stop.earliestBeyond then
    requireAt "sender" line (latestEvent < beyond)
      s!"stopped tick at {beyond} conflicts with event at {latestEvent}"
  let latestArmed := (track.stop.latestWithin.map (·.1)).getD 0
  let runBound := stopTimeNs.getD (max latestEvent latestArmed)
  -- A prefix (`--horizon-ns`) holds exactly the events before the horizon, so only events before
  -- it must have fired.
  let horizonBinds := horizonNs.any (fun horizon => horizon - 1 < runBound)
  let bound := if horizonBinds then (horizonNs.getD 1) - 1 else runBound
  let mut earliest : Option (Nat × Nat × Nat × Nat × String) := none
  for (source, flow) in track.flows.toList do
    unless Roce.validNoccInterval flow.config do
      throw s!"sender: NoCC RoCE pacing_interval_ns differs from ceil(8 * MTU * 10^9 / rate) (node_id={source.1}, flow_id={source.2})"
    for (pendingNs, rank, name) in pendingEvents flow do
      if pendingNs ≤ bound then
        let candidate := (pendingNs, source.1, source.2, rank, name)
        earliest :=
          match earliest with
          | some current => if earlierPending candidate current then some candidate else some current
          | none => some candidate
  match earliest with
  | none => pure ()
  | some (pendingNs, node, flow, _, name) =>
      if horizonBinds then
        throw s!"sender: pending {name} at {pendingNs} never fired before horizon_ns={horizonNs.getD 0} (node_id={node}, flow_id={flow})"
      match stopTimeNs with
      | some stop =>
          throw s!"sender: pending {name} at {pendingNs} never fired by stop_time_ns={stop} (node_id={node}, flow_id={flow})"
      | none =>
          throw s!"sender: pending {name} at {pendingNs} never fired although the log implies stop_time_ns >= {bound} (node_id={node}, flow_id={flow})"

/-- The smallest flow id of a set, independent of the set's iteration order. -/
def minFlow (flows : Std.HashSet Nat) : Option Nat :=
  flows.fold (fun least flow => some (match least with | some l => min l flow | none => flow)) none

/-- Require all expected `resume` rows before advancing past a RESUME's key or ending
the log. -/
def settleExpectation (track : SenderTrack) (key : Option DaysExecutor.EventKey) :
    Except String SenderTrack := do
  match track.expectation with
  | none => pure track
  | some expected =>
      if key = some expected.key then pure track
      else
        match minFlow expected.remaining with
        | some flow =>
            throw s!"pfc: line {expected.pfcLine}: host RESUME of data_class {expected.dataClass} at node {expected.node} did not restart pause-parked queue pair (flow_id={flow})"
        | none => pure { track with expectation := none }

/--
The host's class `p` is paused while any controlled link has a nonempty controller set
for that class. When the last link releases the pause, expect a `resume` row at that
event key for every restartable pair parked by a paused tick on that host and class.
`restart_roce_pacer` requires a parked pacer, `next_psn < total` and `snd_una < total`.
-/
def checkPfcItem (track : SenderTrack) (row : MechanismEventLog.PfcLog.Row) :
    Except String SenderTrack := do
  let track ← settleExpectation track (some row.key)
  let slot := (row.nodeId, row.priority)
  let link := (row.nodeId, row.controlledLink, row.priority)
  let pausedBefore := track.hostPausedLinks.getD slot 0
  let assertedBefore := track.hostAsserted.getD link false
  let assertedAfter := !row.afterControllers.isEmpty
  let pausedAfter :=
    if assertedBefore == assertedAfter then pausedBefore
    else if assertedAfter then pausedBefore + 1
    else pausedBefore - 1
  let track :=
    { track with
      hostAsserted := track.hostAsserted.insert link assertedAfter
      hostPausedLinks := track.hostPausedLinks.insert slot pausedAfter }
  if pausedBefore > 0 && pausedAfter = 0 then
    let parked := track.pauseParkedIndex.getD slot ∅
    let restartable := parked.fold (fun acc flow =>
      match track.flows.get? (row.nodeId, flow) with
      | some pair =>
          if pair.state.pacer = .parked && pair.state.nextPsn < pair.config.totalBytes &&
              pair.state.sndUna < pair.config.totalBytes then acc.insert flow else acc
      | none => acc) (∅ : Std.HashSet Nat)
    pure { track with
      expectation := some
        { key := row.key, node := row.nodeId, dataClass := row.priority, pfcLine := row.srcLine,
          remaining := restartable } }
  else
    pure track

/-- Check tick pause flags and pacer restarts against host PFC state at the sender's key. -/
def checkWarrant (track : SenderTrack) (row : SenderRow) : Except String SenderTrack := do
  let at_ := requireAt "sender" row.srcLine
  let dataClass := row.dataClass
  let paused := track.hostPausedLinks.getD (row.nodeId, dataClass) 0 > 0
  match row.kind with
  | .tick =>
      if row.classPaused then
        at_ paused s!"RoCE paused tick while data_class {dataClass} is not paused at node {row.nodeId}"
      else
        at_ (!paused) s!"RoCE unpaused tick while data_class {dataClass} is paused at node {row.nodeId}"
      pure track
  | .resume =>
      match track.expectation with
      | some expected =>
          at_ (expected.key = row.key && expected.node = row.nodeId &&
              expected.dataClass = dataClass)
            s!"RoCE resume row without a host RESUME of data_class {dataClass} at node {row.nodeId} at this event key"
          at_ (expected.remaining.contains row.flowId)
            s!"RoCE resume row of a queue pair the RESUME did not find pause-parked (flow_id={row.flowId})"
          pure { track with
            expectation := some { expected with remaining := expected.remaining.erase row.flowId } }
      | none =>
          throw s!"sender: line {row.srcLine}: RoCE resume row without a host RESUME of data_class {dataClass} at node {row.nodeId} at this event key"
  | _ => pure track

/--
Sender event keys increase strictly except for the `resume` rows of one RESUME.
Those rows share its key and must have the same node and strictly increasing `flow_id`.
-/
def checkSenderKeyOrder : List SenderRow → Except String Unit
  | [] | [_] => pure ()
  | first :: second :: rest => do
      if first.key = second.key && (first.kind = .resume || second.kind = .resume) then
        requireAt "sender" second.srcLine
          (first.kind = .resume && second.kind = .resume && first.nodeId = second.nodeId &&
            first.flowId < second.flowId)
          "RoCE resume rows sharing an event key must be of one node in strictly increasing flow_id order"
      else
        requireAt "sender" second.srcLine (first.key < second.key)
          "duplicate or backward canonical event key"
      checkSenderKeyOrder (second :: rest)

/--
Join sender rows with validated DCQCN and host PFC records from the same run.
When the image's `stopTimeNs` is unknown, one stop time must separate every armed tick
from every stopped one.
-/
def checkSenderRows (stopTimeNs horizonNs : Option Nat) (rows : List SenderRow)
    (dcqcn : List DcqcnEventLog.Row) (pfc : Option (List MechanismEventLog.PfcLog.Row))
    (latestReceiver := 0) :
    Except String Unit := do
  checkSenderKeyOrder rows
  -- Check pauses and resumes by `data_class` against the required PFC log.
  -- A run without PFC supplies just the header.
  if pfc.isNone then
    throw "sender: pass the PFC log with --pfc to check data_class pauses and resumes"
  let pfcRows ← match pfc with
    | none => pure []
    | some pfcRows => do
        inRole "pfc" (MechanismEventLog.PfcLog.checkRows pfcRows)
        inRole "pfc" (MechanismEventLog.PfcLog.canonicalize pfcRows)
  let mut owners : Std.HashMap Nat Nat := ∅
  for row in rows do
    requireAt "sender" row.srcLine (owners.getD row.flowId row.nodeId = row.nodeId)
      "RoCE sender changed hosts"
    owners := owners.insert row.flowId row.nodeId
  let pairRows := dcqcn.filter (fun d => owners.contains d.flowId)
  -- A run executes no event after its stop time.
  if let some stop := stopTimeNs then
    for row in rows do
      requireAt "sender" row.srcLine (row.key.timeNs ≤ stop) s!"event after stop_time_ns={stop}"
    for d in dcqcn do
      requireAt "dcqcn" d.srcLine (d.key.timeNs ≤ stop) s!"event after stop_time_ns={stop}"
    for p in pfcRows do
      requireAt "pfc" p.srcLine (p.key.timeNs ≤ stop) s!"event after stop_time_ns={stop}"
  -- A prefix holds no event at or after its horizon.
  if let some horizon := horizonNs then
    for row in rows do
      requireAt "sender" row.srcLine (row.key.timeNs < horizon) s!"event at or after horizon_ns={horizon}"
    for d in dcqcn do
      requireAt "dcqcn" d.srcLine (d.key.timeNs < horizon) s!"event at or after horizon_ns={horizon}"
    for p in pfc.getD [] do
      requireAt "pfc" p.srcLine (p.key.timeNs < horizon) s!"event at or after horizon_ns={horizon}"
  let hosts := owners.fold (fun acc _ node => acc.insert node) (∅ : Std.HashSet Nat)
  let hostControl := pfcRows.filter (fun p => p.kind = .control && hosts.contains p.nodeId)
  let mut track : SenderTrack := {}
  for item in mergePfc hostControl (mergeLogs rows pairRows []) [] do
    match item with
    | .sender row controller =>
        -- A resume row is checked against the expectation of its own key before anything else
        -- settles it; any other row first settles the expectation of an earlier RESUME.
        if row.kind != .resume then track ← settleExpectation track (some row.key)
        track ← checkSenderItem stopTimeNs track row controller
        track ← checkWarrant track row
    | .dcqcn d =>
        throw s!"dcqcn: line {d.srcLine}: DCQCN row of a queue pair at no sender row of the pair at its event key (node_id={d.nodeId}, flow_id={d.flowId})"
    | .pfc p => track ← checkPfcItem track p
  track ← settleExpectation track none
  match track.stop.latestWithin, track.stop.earliestBeyond with
  | some (within, withinLine), some (beyond, beyondLine) =>
      if within < beyond then pure ()
      else throw s!"sender: no single stop time fits the pacer decisions: tick {within} (line {withinLine}) is armed and tick {beyond} (line {beyondLine}) is stopped"
  | _, _ => pure ()
  let latest := rows.foldl (fun n r => max n r.key.timeNs) latestReceiver
  let latest := dcqcn.foldl (fun n d => max n d.key.timeNs) latest
  checkPendingAtEnd stopTimeNs horizonNs (pfcRows.foldl (fun n p => max n p.key.timeNs) latest) track

/-! ## Cross-role invariants (both logs of one run) -/

/-- A routed packet needs positive serialization time. At a tie the consuming side goes
first, so no event key at the same instant can supply its packet. -/
def mergeByTime {α β : Type} (ta : α → Nat) (tb : β → Nat) :
    List α → List β → List (α ⊕ β) → List (α ⊕ β)
  | [], [], acc => acc.reverse
  | a :: as, [], acc => mergeByTime ta tb as [] (.inl a :: acc)
  | [], b :: bs, acc => mergeByTime ta tb [] bs (.inr b :: acc)
  | a :: as, b :: bs, acc =>
      if ta a < tb b then mergeByTime ta tb as (b :: bs) (.inl a :: acc)
      else mergeByTime ta tb (a :: as) bs (.inr b :: acc)
termination_by as bs => as.length + bs.length

/-- Consumes one unit of `key` from a multiset of sent packets. -/
def consume {κ : Type} [BEq κ] [Hashable κ] (sent : Std.HashMap κ Nat) (key : κ) :
    Option (Std.HashMap κ Nat) :=
  match sent.get? key with
  | some (count + 1) => some (sent.insert key count)
  | _ => none

/--
Joining the logs by hash key checks the following invariants in linear time.

* Each data arrival matches a packet emitted at `packet_sent_time_ns` with the same PSN,
  size and retransmission bit. No emission arrives twice.
* Each ACK or NACK the sender applies consumes one earlier receiver response with the same
  kind, value and ECN echo. Thus `snd_una` advances only to a receiver frontier and the
  controller reacts only to CE marks the receiver saw.
* The endpoints agree on total bytes. A receiver may drop duplicates silently only when
  the sender's timeout is off.
-/
def checkCrossRole (sender : List SenderRow) (receiver : List ReceiverRow) :
    Except String Unit := do
  -- Configuration agreement per flow.
  let mut senderConfig : Std.HashMap Nat Roce.SenderConfig := ∅
  for row in sender do senderConfig := senderConfig.insert row.flowId row.config
  let mut emissions : Std.HashMap (Nat × Nat) Roce.Emission := ∅
  for row in sender do
    if let some emission := row.emission then
      emissions := emissions.insert (row.flowId, row.key.timeNs) emission
  let mut delivered : Std.HashSet (Nat × Nat) := ∅
  for row in receiver do
    let at_ := requireAt "receiver" row.srcLine
    match senderConfig.get? row.flowId with
    | none => throw s!"receiver: line {row.srcLine}: RoCE receiver of a flow with no sender rows (flow_id={row.flowId})"
    | some config =>
        at_ (row.config.totalBytes = config.totalBytes)
          s!"RoCE receiver total_bytes differs from the sender's (flow_id={row.flowId})"
        at_ (row.config.duplicateAck || config.rtoNs = 0)
          s!"RoCE receiver drops duplicates silently while the sender's timeout is on (flow_id={row.flowId})"
    let sent := (row.flowId, row.packetSentTimeNs)
    match emissions.get? sent with
    | none =>
        throw s!"receiver: line {row.srcLine}: RoCE data arrival matches no sender emission (flow_id={row.flowId}, sent_time_ns={row.packetSentTimeNs})"
    | some emission =>
        at_ (emission.psn = row.packet.psn && emission.bytes = row.packet.bytes &&
            emission.retransmission = row.packetRetransmission)
          s!"RoCE data arrival differs from the sender's emission (flow_id={row.flowId}, sent_time_ns={row.packetSentTimeNs})"
        at_ (!delivered.contains sent)
          s!"RoCE emission delivered twice (flow_id={row.flowId}, sent_time_ns={row.packetSentTimeNs})"
    delivered := delivered.insert sent
  -- Feedback: (flow, is NACK, value, ECN echo) sent by receivers before the sender consumes it.
  let feedback := sender.filter (fun row => row.kind = .ack || row.kind = .nack)
  let mut acks : Std.HashMap (Nat × Bool × Nat × Bool) Nat := ∅
  for item in mergeByTime (·.key.timeNs) (·.key.timeNs) receiver feedback [] do
    match item with
    | .inl row =>
        if let some value := row.feedbackAcknowledgment then
          let key := (row.flowId, decide (row.action = .nack), value, row.feedbackCeEcho.getD false)
          acks := acks.insert key (acks.getD key 0 + 1)
    | .inr row =>
        let value := row.inputAcknowledgment.getD 0
        let nack := decide (row.kind = .nack)
        let echo := row.inputCeEcho.getD false
        match consume acks (row.flowId, nack, value, echo) with
        | some rest => acks := rest
        | none =>
            throw s!"sender: line {row.srcLine}: RoCE {if nack then "NACK" else "ACK"} carries a value and ECN echo no receiver sent before it (flow_id={row.flowId}, acknowledgment={value}, ce_echo={if echo then 1 else 0})"

/-- Check both endpoints against the validated controller rows and each other.
The sender check binds each controller transition to its trigger via `checkControllerJoin`. -/
def checkTrace (stopTimeNs horizonNs : Option Nat) (sender : List SenderRow)
    (receiver : List ReceiverRow) (dcqcn : List DcqcnEventLog.Row)
    (pfc : Option (List MechanismEventLog.PfcLog.Row)) : Except String Unit := do
  inRole "receiver" (checkReceiverRows receiver)
  if let some stop := stopTimeNs then
    for row in receiver do
      requireAt "receiver" row.srcLine (row.key.timeNs ≤ stop) s!"event after stop_time_ns={stop}"
  if let some horizon := horizonNs then
    for row in receiver do
      requireAt "receiver" row.srcLine (row.key.timeNs < horizon) s!"event at or after horizon_ns={horizon}"
  checkSenderRows stopTimeNs horizonNs sender dcqcn pfc (receiver.getLast?.map (·.key.timeNs) |>.getD 0)
  checkCrossRole sender receiver

end LeanGuard.Days.RoceEventLog
