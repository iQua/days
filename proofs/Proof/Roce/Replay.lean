import Proof.Roce.ReplayStop
import Proof.Roce.Record
import Proof.Roce.ReceiverRow
import Proof.Time.Key

/-! Typed sender records and the expected transition inside checkSenderItem.
The controller join supplies the current rate and due time, and the
tracked floor is the one left by the preceding transition. -/

namespace RoceProof

open Aeneas Aeneas.Std RustTime RustTime.roce
open LeanGuard.Days.Roce LeanGuard.Days.RoceEventLog
open PfcControl.Grid (senderView)

def senderRow (r : RoceSenderRecord) (line : Nat) : SenderRow where
  key := EventProof.key r.key
  nodeId := r.node.val
  flowId := r.flow.val
  kind := match r.kind with
    | .Tick => .tick
    | .Ack => .ack
    | .Nack => .nack
    | .Timeout => .timeout
    | .Resume => .resume
  classPaused := r.class_paused
  windowBlocked := r.window_blocked
  dataClass := r.data_class.val
  config := ⟨r.mtu_bytes.val, r.total_bytes.val, r.pacing_interval_ns.val,
    r.rto_ns.val, r.window_bytes.val, r.variable_window, r.maximum_rate_bps.val,
    r.initial_rate_bps.val, match r.congestion_control with
      | .Dcqcn => .dcqcn
      | .None => .none⟩
  rateBps := r.rate_bps.map UScalar.val
  inputAcknowledgment := r.input_acknowledgment.map UScalar.val
  inputCeEcho := r.input_ce_echo
  emitted := r.emitted.isSome
  emission := r.emitted.map emitted
  emittedPayload := r.emitted.map (·.payload.val)
  before := senderView r.before
  after := senderView r.after
  controllerDueNs := r.controller_due_ns.val
  srcLine := line

/-- A closing send creates a floor only on the parked branch with
work left. In particular, an exhausted generator creates no floor. -/
theorem finish_floor (c : SenderConfig) (s : SenderState) (rate n due : Nat)
    (e : Option Emission) (within : Bool) (order : s.sndUna ≤ s.nextPsn) :
    let out := finishTick c rate n due within s e
    (if out.emission.isSome && out.state.pacer = .parked && out.state.nextPsn < c.totalBytes
      then some (n + c.pacingIntervalNs) else none) = RoceSpec.tickFloor c n false false out := by
  cases within <;> simp only [finishTick, Bool.false_eq_true, ite_false, ite_true] <;> split_ifs
  all_goals simp [settle, RoceSpec.tickFloor] at *
  all_goals grind

def closedTick (c : SenderConfig) (s : SenderState) (rate : Nat) (paused : Bool) : Bool :=
  !paused && s.nextPsn < c.totalBytes && windowBound c rate s

theorem tick_replayed (r : SenderRow) (rate stop : Nat) (floor : Option Nat)
    (kind : r.kind = .tick)
    (order : r.before.sndUna ≤ r.before.nextPsn)
    (gate : r.windowBlocked = closedTick r.config r.before rate r.classPaused)
    (out : SenderResult) (step : out = RoceSpec.tick r.config r.before rate r.key.timeNs
      r.controllerDueNs stop r.classPaused)
    (view : r.after = out.state) (sent : r.emitted = out.emission.isSome) :
    replaySender r rate floor = out ∧
      replayFloor r floor = RoceSpec.tickFloor r.config r.key.timeNs r.classPaused
        r.windowBlocked out := by
  simp only [replaySender, replayFloor, kind, view, sent, gate, closedTick]
  subst out
  cases hp : r.classPaused
  · by_cases h : r.before.nextPsn < r.config.totalBytes ∧ windowBound r.config rate r.before
    · simp [h.1, h.2, RoceSpec.tick, RoceSpec.tickFloor]
    have clear : (decide (r.before.nextPsn < r.config.totalBytes) &&
        windowBound r.config rate r.before) = false := by
      simp only [← Bool.not_eq_true, Bool.and_eq_true, decide_eq_true_eq]
      exact h
    simp only [RoceSpec.tick, Bool.false_eq_true, ite_false, h, Bool.not_false,
      Bool.true_and, clear, Bool.and_true, decide_true, Bool.false_and, Bool.false_or,
      reduceCtorEq, decide_false]
    constructor
    · exact (tick_recoverable r.config r.before rate r.key.timeNs r.controllerDueNs order).replay _
    · have paid := paid_order r.config r.before rate r.key.timeNs order
      have eq := finish_floor r.config (pay r.config rate r.key.timeNs r.before).1 rate
        r.key.timeNs r.controllerDueNs (pay r.config rate r.key.timeNs r.before).2
        (decide (r.key.timeNs + r.config.pacingIntervalNs ≤ stop)) paid
      simp only [tick_parts, Bool.and_eq_true, decide_eq_true_eq] at eq ⊢
      rw [← eq]
      split_ifs <;> rfl
  · simp [RoceSpec.tick, RoceSpec.tickFloor]

theorem feedback_replayed (r : SenderRow) (rate ack : Nat) (nack within : Bool)
    (floor : Option Nat) (kind : r.kind = if nack then .nack else .ack)
    (input : r.inputAcknowledgment = some ack) (free : r.windowBlocked = false)
    (out : SenderResult) (step : out = onFeedback r.config rate r.key.timeNs ack
      r.controllerDueNs nack r.inputCeEcho within floor r.before)
    (view : r.after = out.state) :
    replaySender r rate floor = out ∧
      replayFloor r floor =
        if out.state.pacer = .parked ∧ out.state.sndUna < r.config.totalBytes then floor else none := by
  subst out
  constructor
  · have recovered := (feedback_recoverable r.config r.before rate r.key.timeNs ack
      r.controllerDueNs nack r.inputCeEcho floor).replay within
    cases nack <;> simpa only [replaySender, kind, view, input, Bool.false_eq_true, ite_false,
      ite_true] using recovered
  · cases nack <;> simp [replayFloor, kind, free, view]

theorem timeout_replayed (r : SenderRow) (rate : Nat) (within : Bool) (floor : Option Nat)
    (kind : r.kind = .timeout) (free : r.windowBlocked = false)
    (view : r.after = (onTimeout r.config rate r.key.timeNs within r.before).state) :
    replaySender r rate floor = onTimeout r.config rate r.key.timeNs within r.before ∧
      replayFloor r floor = none := by
  constructor
  · simp only [replaySender, kind, view]
    exact (restart_recoverable r.config (expiredState r.config r.key.timeNs r.before)
      rate r.key.timeNs false).replay within
  · simp [replayFloor, kind, free]

theorem resume_replayed (r : SenderRow) (rate : Nat) (within : Bool) (floor : Option Nat)
    (kind : r.kind = .resume) (free : r.windowBlocked = false)
    (view : r.after = (onResume r.config rate r.key.timeNs within r.before).state) :
    replaySender r rate floor = onResume r.config rate r.key.timeNs within r.before ∧
      replayFloor r floor = none := by
  constructor
  · simp only [replaySender, kind, view]
    exact (restart_recoverable r.config r.before rate r.key.timeNs false).replay within
  · simp [replayFloor, kind, free]

end RoceProof
