import DaysExecutor.Event
import LeanGuard.Days.DcqcnEventLog
import LeanGuard.Days.Roce.Semantics
import LeanGuard.Shared.Check
import LeanGuard.Shared.Csv

namespace LeanGuard.Days.RoceEventLog

open LeanGuard.Shared
open LeanGuard.Days

/-! # Event-log checkers for RoCE queue pairs

`roce_receiver_transitions_csv` records each data arrival at a queue pair's receiver.
`roce_sender_transitions_csv` records each tick, frame, ACK, NACK and timeout of its sender.
The logs must agree on the CE mark echoed by each ACK or NACK.

A sender builds a frame when the network card of its host chooses it. The logs here say when the
sender waits for the card, and that it sends only then. They do not say whom the card has to choose,
and they do not check `end_ns`, the time when a frame has left, beyond this: the card has no other
frame of a queue pair before it.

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
  /-- The card of the host has chosen the sender: a packet leaves. -/
  | frame
  | ack
  | nack
  | timeout
  deriving DecidableEq, Repr

def parseSenderKind : String → Except String SenderKind
  | "tick" => pure .tick
  | "frame" => pure .frame
  | "ack" => pure .ack
  | "nack" => pure .nack
  | "timeout" => pure .timeout
  | other => throw s!"invalid RoCE sender kind: '{other}'"

/-- An armed sender and a stopped one name the time of their tick. -/
def parsePacer (label : String) (tick : Option Nat) : Except String Turn.Pacer :=
  match label, tick with
  | "armed", some tick => pure (.armed tick)
  | "waiting", none => pure .waiting
  | "parked", none => pure .resting
  | "stopped", some tick => pure (.stopped tick)
  | "armed", none | "stopped", none => throw s!"RoCE pacer '{label}' names no tick"
  | "waiting", some _ | "parked", some _ => throw s!"RoCE pacer '{label}' names a tick"
  | other, _ => throw s!"invalid RoCE pacer state: '{other}'"

def parseCongestionControl : String → Except String Roce.CongestionControl
  | "dcqcn" => pure .dcqcn
  | "none" => pure .none
  | other => throw s!"invalid RoCE congestion_control: '{other}'"

def parseStatus : String → Except String Turn.Status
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
  /-- The pair's data priority (`0..=7`). -/
  dataClass : Nat
  config : Roce.SenderConfig
  /-- The rate after the transition. -/
  rateBps : Nat
  inputAcknowledgment : Option Nat
  /-- The CE mark echoed by an ACK or NACK. Other rows carry `none`. -/
  inputCeEcho : Option Bool
  emission : Option Roce.Emission
  emittedPayload : Option Nat
  /-- When the frame has left the card. -/
  endNs : Option Nat
  before : Roce.SenderState
  beforeStatus : Turn.Status
  after : Roce.SenderState
  afterStatus : Turn.Status
  srcLine : Nat
  deriving DecidableEq, Repr

/-- Parse one side of the sender transition. -/
def parseSenderState (fieldPrefix : String) (idx : Std.HashMap String Nat) (fields : Array String) :
    Except String Roce.SenderState := do
  pure
    { nextPsn := ← parseU64 (← getField idx fields s!"{fieldPrefix}_next_psn")
      sndUna := ← parseU64 (← getField idx fields s!"{fieldPrefix}_snd_una")
      bytesEmitted := ← parseU64 (← getField idx fields s!"{fieldPrefix}_bytes_emitted")
      packetsEmitted := ← parseU64 (← getField idx fields s!"{fieldPrefix}_packets_emitted")
      rtoDeadlineNs := ← parseOptU64 (← getField idx fields s!"{fieldPrefix}_rto_deadline_ns")
      lastFrameNs := ← parseU64 (← getField idx fields s!"{fieldPrefix}_last_frame_ns")
      pacer := ← parsePacer (← getField idx fields s!"{fieldPrefix}_pacer")
        (← parseOptU64 (← getField idx fields s!"{fieldPrefix}_next_tick_ns")) }

def parseSenderRow (lineNo : Nat) (idx : Std.HashMap String Nat) (fields : Array String) :
    Except String SenderRow := withLine lineNo do
  -- The schema requires the window and rate columns even when their features are disabled.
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
  let endNs ← parseOptU64 (← getField idx fields "end_ns")
  let emission ←
    match emitted, psn, bytes, retransmission, payload, endNs with
    | true, some psn, some bytes, some retransmission, some _, some _ =>
        pure (some { psn := psn, bytes := bytes, retransmission := retransmission })
    | false, none, none, none, none, none => pure none
    | _, _, _, _, _, _ => throw "emitted_* fields and end_ns must be present iff emitted = 1"
  pure
    { key := ← parseKey idx fields
      nodeId := ← parseU64 (← getField idx fields "node_id")
      flowId := ← parseU64 (← getField idx fields "flow_id")
      kind := ← parseSenderKind (← getField idx fields "kind")
      dataClass := dataClass
      config :=
        { mtuBytes := ← parseU64 (← getField idx fields "mtu_bytes")
          totalBytes := ← parseU64 (← getField idx fields "total_bytes")
          rtoNs := ← parseU64 (← getField idx fields "rto_ns")
          windowBytes := windowBytes
          variableWindow := variableWindow
          maximumRateBps := maximumRateBps
          initialRateBps := initialRateBps
          congestionControl := congestionControl }
      rateBps := ← parseU64 (← getField idx fields "rate_bps")
      inputAcknowledgment := ← parseOptU64 (← getField idx fields "input_acknowledgment")
      inputCeEcho := ← parseOpt parseBit (← getField idx fields "input_ce_echo")
      emission := emission
      emittedPayload := payload
      endNs := endNs
      before := ← parseSenderState "before" idx fields
      beforeStatus := ← parseStatus (← getField idx fields "before_status")
      after := ← parseSenderState "after" idx fields
      afterStatus := ← parseStatus (← getField idx fields "after_status")
      srcLine := lineNo }

/-- Columns written by `roce_sender_transitions_csv`. -/
def senderSchema : List String := [
    "time_ns",
    "event_phase",
    "event_origin_node",
    "event_origin_sequence",
    "node_id",
    "flow_id",
    "kind",
    "data_class",
    "mtu_bytes",
    "total_bytes",
    "before_last_frame_ns",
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
    "end_ns",
    "before_next_psn",
    "before_snd_una",
    "before_bytes_emitted",
    "before_packets_emitted",
    "before_rto_deadline_ns",
    "before_pacer",
    "before_next_tick_ns",
    "before_status",
    "after_next_psn",
    "after_snd_una",
    "after_bytes_emitted",
    "after_packets_emitted",
    "after_rto_deadline_ns",
    "after_pacer",
    "after_next_tick_ns",
    "after_status",
    "congestion_control",
    "after_last_frame_ns"]

/-- Require every column of `senderSchema` and name any missing columns. -/
def parseSenderCsv (content : String) (allowEmpty := false) : Except String (List SenderRow) :=
  parseCsvRows content senderSchema parseSenderRow allowEmpty
    (missingMessage := "sender log lacks required column(s)")

/-- Sender rows with the DCQCN row of the same event and flow. A queue pair's controller has no
events of its own. Keep unmatched DCQCN rows so the checker can reject any controller transition
without a corresponding sender transition. -/
inductive SenderItem
  | sender (row : SenderRow) (controller : Option DcqcnEventLog.Row)
  | dcqcn (row : DcqcnEventLog.Row)

/-- Merges the two logs in the order of their events, pairing the rows of one event (linear). -/
def mergeLogs : List SenderRow → List DcqcnEventLog.Row → List SenderItem → List SenderItem
  | [], [], acc => acc.reverse
  | s :: ss, [], acc => mergeLogs ss [] (.sender s none :: acc)
  | [], d :: ds, acc => mergeLogs [] ds (.dcqcn d :: acc)
  | s :: ss, d :: ds, acc =>
      if d.key < s.key then mergeLogs (s :: ss) ds (.dcqcn d :: acc)
      else if s.key < d.key then mergeLogs ss (d :: ds) (.sender s none :: acc)
      else if d.flowId = s.flowId then mergeLogs ss ds (.sender s (some d) :: acc)
      else mergeLogs (s :: ss) ds (.dcqcn d :: acc)
termination_by ss ds => ss.length + ds.length

/-- What the sender checker tracks per queue pair `(node_id, flow_id)`. -/
structure FlowTrack where
  config : Roce.SenderConfig
  /-- The state after the pair's last transition. -/
  state : Roce.SenderState
  /-- The pair's controller after its last DCQCN row; `none` before its first one, while the
  controller is pristine: unarmed, so nothing is due and its rate is the configured initial rate. -/
  controller : Option Dcqcn.State
  dataClass : Nat

/-- The rate of a queue pair: that of its controller, or the initial rate. -/
def rateOf (config : Roce.SenderConfig) (controller : Option Dcqcn.State) : Nat :=
  (controller.map (·.currentRateBps)).getD config.initialRateBps

/--
A tick or retransmission timeout that is set contributes a pending `(time, rank, name)`.
The controller owns no separate events. A full run executes all live events through
`stop_time_ns` in `EventKey` order, so a later row cannot skip a pending event.
-/
def pendingEvents (flow : FlowTrack) : List (Nat × Nat × String) :=
  let tick := flow.state.pacer.due.map (fun t => (t, 0, "RoCE pacing tick"))
  let timeout := flow.state.rtoDeadlineNs.map (fun t => (t, 1, "RoCE timeout"))
  [tick, timeout].filterMap id

/--
A row may occur no later than the pair's earliest pending event. An arrival (phase 0)
precedes a timer at the same instant, and a frame (phase 2) follows it. Two timers on one host can
also share an instant. Their order depends on origin sequences that the pending state does not record.
-/
def checkPending (role : String) (lineNo : Nat) (source : Nat × Nat) (flow : FlowTrack)
    (key : DaysExecutor.EventKey) : Except String Unit := do
  for (pendingNs, _, name) in pendingEvents flow do
    requireAt role lineNo (key.timeNs < pendingNs || (key.timeNs = pendingNs && key.phase ≤ 1))
      s!"pending {name} at {pendingNs} did not fire before this row (node_id={source.1}, flow_id={source.2})"

/-- What the log says about the stop time: the latest tick that is set and the earliest one that
would come too late, each with its line. -/
structure StopBounds where
  latestWithin : Option (Nat × Nat) := none
  earliestBeyond : Option (Nat × Nat) := none

structure SenderTrack where
  flows : Std.HashMap (Nat × Nat) FlowTrack := ∅
  lastPayload : Std.HashMap Nat Nat := ∅
  /-- When the last frame of a queue pair has left the card of a host. -/
  busyUntil : Std.HashMap Nat Nat := ∅
  stop : StopBounds := {}

/-- The row-local shape rules of a sender row: phase, which optional fields are present, and the
validity of its configuration and states. -/
def checkSenderShape (row : SenderRow) : Except String Unit := do
  let at_ := requireAt "sender" row.srcLine
  at_ (Roce.validSenderConfig row.config) "invalid RoCE sender configuration"
  at_ (Roce.validSenderState row.config row.before) "invalid RoCE sender before-state"
  at_ (Roce.validSenderState row.config row.after) "invalid RoCE sender after-state"
  at_ (row.inputCeEcho.isSome = (row.kind = .ack || row.kind = .nack))
    "RoCE input_ce_echo present iff the row is an ACK or NACK"
  at_ (row.inputAcknowledgment.isSome = (row.kind = .ack || row.kind = .nack))
    "RoCE input_acknowledgment present iff the row is an ACK or NACK"
  at_ (row.emission.isSome = (row.kind = .frame)) "RoCE emission present iff the row is a frame"
  match row.kind with
  | .tick =>
      at_ (row.key.phase = 1) "RoCE pacing tick must have phase 1"
      at_ (row.before.pacer = .armed row.key.timeNs) "RoCE tick of a pacer not armed for this time"
  | .frame =>
      at_ (row.key.phase = 2) "RoCE frame must have phase 2"
      at_ (row.before.pacer = .waiting) "RoCE frame of a sender that does not wait for the card"
      at_ (row.endNs.any (row.key.timeNs < ·)) "RoCE frame ends no later than it starts"
  | .ack | .nack =>
      at_ (row.key.phase = 0) "RoCE ACK or NACK arrival must have phase 0"
      at_ (row.inputAcknowledgment.all (· ≤ row.before.bytesEmitted))
        "RoCE acknowledgment above the sender's high-water mark"
  | .timeout =>
      at_ (row.key.phase = 1) "RoCE timeout must have phase 1"
      at_ (row.before.rtoDeadlineNs = some row.key.timeNs)
        "RoCE timeout fires without an armed deadline at this time"

/-- The stop time for the replay of a row. If it is not given, take one that fits the row, and
`checkStop` records what the row says about it. -/
def stopFor (stopTimeNs : Option Nat) (after : Turn.Pacer) : Nat :=
  stopTimeNs.getD (match after with | .stopped tick => tick - 1 | _ => Roce.maxU64)

/-- A tick that is set lies within the run, and a stopped sender's next one does not. -/
def checkStop (stopTimeNs : Option Nat) (line : Nat) (after : Turn.Pacer) (bounds : StopBounds) :
    Except String StopBounds := do
  let at_ := requireAt "sender" line
  match after, stopTimeNs with
  | .armed tick, some stop => do
      at_ (tick ≤ stop) s!"RoCE tick {tick} is set after stop_time_ns={stop}"
      pure bounds
  | .stopped tick, some stop => do
      at_ (stop < tick) s!"RoCE pacer is stopped before a tick {tick} within stop_time_ns={stop}"
      pure bounds
  | .armed tick, none =>
      pure { bounds with
        latestWithin :=
          match bounds.latestWithin with
          | some (latest, at_) => if tick > latest then some (tick, line) else some (latest, at_)
          | none => some (tick, line) }
  | .stopped tick, none =>
      pure { bounds with
        earliestBeyond :=
          match bounds.earliestBeyond with
          | some (earliest, at_) => if tick < earliest then some (tick, line) else some (earliest, at_)
          | none => some (tick, line) }
  | _, _ => pure bounds

/-- One stop time fits all ticks that are set and all that would come too late. -/
def StopBounds.check (bounds : StopBounds) : Except String Unit :=
  match bounds.latestWithin, bounds.earliestBeyond with
  | some (within, withinLine), some (beyond, beyondLine) =>
      if within < beyond then pure ()
      else throw s!"sender: no single stop time fits the pacer decisions: tick {within} (line {withinLine}) is armed and tick {beyond} (line {beyondLine}) is stopped"
  | _, _ => pure ()

/--
Check the controller transition at this sender row, starting from the previous DCQCN
state or an unarmed controller. A DCQCN pair must have a row at the same key exactly
when one or more of the following conditions hold.

* An ACK or NACK echoes CE and leaves the pair incomplete. This requires a `feedback` row.
* An ACK completes the pair. An `advance` row freezes the controller.
* A rate change is due strictly before the arrival time for phase 0, or one nanosecond after the
  time of a tick, a timeout or a frame. This requires an `advance` row unless the transition already
  requires a `feedback` row. The DCQCN checker recomputes the updates.

A frozen controller emits no further rows. Return the updated controller state.
-/
def checkControllerJoin (row : SenderRow) (controllerRow : Option DcqcnEventLog.Row)
    (controller : Option Dcqcn.State) : Except String (Option Dcqcn.State) := do
  let at_ := requireAt "sender" row.srcLine
  let total := row.config.totalBytes
  let bound := row.key.timeNs + min row.key.phase 1
  let completeBefore := row.before.sndUna ≥ total
  let due := !completeBefore &&
    controller.any (fun c => min (Dcqcn.increaseDue c) (Dcqcn.decreaseDue c) < bound)
  let feedback := (row.kind = .ack || row.kind = .nack) && row.inputCeEcho = some true &&
    row.after.sndUna < total
  let froze := !completeBefore && row.after.sndUna ≥ total
  -- A fixed-rate pair never writes DCQCN rows, even for a CE echo or completion.
  if row.config.congestionControl = .none then
    if let some d := controllerRow then
      throw s!"dcqcn: line {d.srcLine}: DCQCN row of a queue pair without congestion control (node_id={d.nodeId}, flow_id={d.flowId})"
    return controller
  match controllerRow with
  | none =>
      at_ (!feedback)
        s!"RoCE ACK or NACK echoes CE on an incomplete queue pair but has no DCQCN feedback row (node_id={row.nodeId}, flow_id={row.flowId})"
      at_ (!froze)
        s!"RoCE ACK completes the queue pair but has no DCQCN row freezing its controller (node_id={row.nodeId}, flow_id={row.flowId})"
      at_ (!due)
        s!"RoCE transition has no DCQCN row although a controller rate instant is due before {bound} (node_id={row.nodeId}, flow_id={row.flowId})"
      pure controller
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
      atD (d.before.currentRateBps = rateOf row.config controller)
        "DCQCN rate differs from the queue pair's tracked controller rate"
      pure (some d.after)

/-- The step of the specification for a sender row. `rate` is the rate after the controller's step. A
row that lacks its input or its end has none. -/
def replaySender (row : SenderRow) (rate stop : Nat) : Option (Roce.SenderState × Option Roce.Emission) :=
  let now := row.key.timeNs
  match row.kind, row.inputAcknowledgment, row.endNs with
  | .tick, _, _ => some (Roce.onTick row.config rate now stop row.before, none)
  | .frame, _, some end_ =>
      let (state, emission) := Roce.onFrame row.config rate now end_ stop row.before
      some (state, some emission)
  | .ack, some value, _ => some (Roce.onFeedback row.config rate now value stop false row.before, none)
  | .nack, some value, _ => some (Roce.onFeedback row.config rate now value stop true row.before, none)
  | .timeout, _, _ => some (Roce.onTimeout row.config rate now stop row.before, none)
  | _, _, _ => none

/-- Check a sender transition against the tracked state and controller, then update the per-pair state
and shared bounds. -/
def checkSenderItem (stopTimeNs : Option Nat) (track : SenderTrack) (row : SenderRow)
    (controllerRow : Option DcqcnEventLog.Row) : Except String SenderTrack := do
  let at_ := requireAt "sender" row.srcLine
  let source := (row.nodeId, row.flowId)
  let prior := track.flows.get? source
  -- Continuity: the first row starts from the initial state, later rows where the pair stood.
  match prior with
  | none =>
      at_ (row.kind = .tick && row.before = Roce.initialSender row.key.timeNs)
        s!"RoCE sender first state is not initial (node_id={row.nodeId}, flow_id={row.flowId})"
  | some flow => do
      at_ (flow.config = row.config)
        s!"RoCE sender config discontinuity (node_id={row.nodeId}, flow_id={row.flowId})"
      at_ (flow.dataClass = row.dataClass)
        s!"RoCE data_class discontinuity (node_id={row.nodeId}, flow_id={row.flowId})"
      at_ (flow.state = row.before)
        s!"RoCE sender state discontinuity (node_id={row.nodeId}, flow_id={row.flowId})"
      checkPending "sender" row.srcLine source flow row.key
  checkSenderShape row
  let before := prior.bind (·.controller)
  at_ (row.beforeStatus = Roce.status row.config (rateOf row.config before) row.before)
    "RoCE sender before-status disagrees with its state"
  -- The controller's transition at this row comes first: the row reads the rate it leaves.
  let controller ← checkControllerJoin row controllerRow before
  let rate := rateOf row.config controller
  at_ (row.rateBps = rate) "RoCE rate differs from the DCQCN controller's current rate"
  match replaySender row rate (stopFor stopTimeNs row.after.pacer) with
  | none => throw s!"sender: line {row.srcLine}: RoCE row lacks an input"
  | some (state, emission) => do
      at_ (row.emission = emission) "RoCE emission mismatch"
      at_ (row.after = state) "RoCE sender after-state mismatch"
  at_ (row.afterStatus = Roce.status row.config rate row.after)
    "RoCE sender after-status disagrees with its state"
  let stop ← checkStop stopTimeNs row.srcLine row.after.pacer track.stop
  -- The card of a host sends one frame at a time.
  let busyUntil ←
    match row.endNs with
    | none => pure track.busyUntil
    | some end_ => do
        at_ (track.busyUntil.getD row.nodeId 0 ≤ row.key.timeNs)
          s!"RoCE frame leaves while the card still sends another one (node_id={row.nodeId})"
        pure (track.busyUntil.insert row.nodeId end_)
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
  pure
    { flows := track.flows.insert source
        { config := row.config, state := row.after, controller := controller, dataClass := row.dataClass }
      busyUntil := busyUntil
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
before the stop (any logged event, any tick that is set).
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

/--
Join sender rows with validated DCQCN records from the same run.
When the image's `stopTimeNs` is unknown, one stop time must separate every tick that is set
from every one that would come too late.
-/
def checkSenderRows (stopTimeNs horizonNs : Option Nat) (rows : List SenderRow)
    (dcqcn : List DcqcnEventLog.Row) (latestReceiver := 0) : Except String Unit := do
  inRole "sender" (checkKeyOrder (·.key) (·.srcLine) rows)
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
  -- A prefix holds no event at or after its horizon.
  if let some horizon := horizonNs then
    for row in rows do
      requireAt "sender" row.srcLine (row.key.timeNs < horizon) s!"event at or after horizon_ns={horizon}"
    for d in dcqcn do
      requireAt "dcqcn" d.srcLine (d.key.timeNs < horizon) s!"event at or after horizon_ns={horizon}"
  let mut track : SenderTrack := {}
  for item in mergeLogs rows pairRows [] do
    match item with
    | .sender row controller => track ← checkSenderItem stopTimeNs track row controller
    | .dcqcn d =>
        throw s!"dcqcn: line {d.srcLine}: DCQCN row of a queue pair at no sender row of the pair at its event key (node_id={d.nodeId}, flow_id={d.flowId})"
  track.stop.check
  let latest := rows.foldl (fun n r => max n r.key.timeNs) latestReceiver
  checkPendingAtEnd stopTimeNs horizonNs (dcqcn.foldl (fun n d => max n d.key.timeNs) latest) track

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
    (receiver : List ReceiverRow) (dcqcn : List DcqcnEventLog.Row) : Except String Unit := do
  inRole "receiver" (checkReceiverRows receiver)
  if let some stop := stopTimeNs then
    for row in receiver do
      requireAt "receiver" row.srcLine (row.key.timeNs ≤ stop) s!"event after stop_time_ns={stop}"
  if let some horizon := horizonNs then
    for row in receiver do
      requireAt "receiver" row.srcLine (row.key.timeNs < horizon) s!"event at or after horizon_ns={horizon}"
  checkSenderRows stopTimeNs horizonNs sender dcqcn (receiver.getLast?.map (·.key.timeNs) |>.getD 0)
  checkCrossRole sender receiver

end LeanGuard.Days.RoceEventLog
