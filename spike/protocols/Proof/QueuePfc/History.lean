import Proof.QueuePfc.ControlTrace

namespace QueuePfcProof

open Aeneas Aeneas.Std RustQueuePfc.mechanism_trace
open LeanGuard.Days.MechanismEventLog
open PfcLog (ReplayState MonitorState)

def newer (st : ReplayState) (k : RustQueuePfc.event.EventKey) : Prop :=
  ∀ prev, st.lastKey = some prev → prev < key k

def monitorId (r : PfcThresholdTransitionRecord) : Nat × Nat × Nat × Nat :=
  (r.node.val, r.queue_id.val, r.controlled_link.val, r.priority.val)

def queueId (r : PfcControlTransitionRecord) : Nat × Nat × Nat × Nat :=
  (r.node.val, r.queue_id.val, r.controlled_link.val, r.priority.val)

def observed (r : PfcThresholdTransitionRecord) (depth : U64) (asserted : Bool) : MonitorState :=
  ⟨some r.xon_bytes.val, some r.xoff_bytes.val, some r.buffer_capacity_bytes.val,
    some depth.val, some asserted⟩

def monitorContinuous (st : ReplayState) (r : PfcThresholdTransitionRecord) : Prop :=
  ∀ prev, st.monitors.get? (monitorId r) = some prev →
    prev = observed r r.before_occupancy_bytes r.before_asserted

def queueContinuous (st : ReplayState) (r : PfcControlTransitionRecord) : Prop :=
  ∀ prev, st.queues.get? (queueId r) = some prev → prev = names r.before_controllers.val

def sendId (r : PfcThresholdTransitionRecord) (c : PfcControlAction) : Nat × Nat × Nat × Bool :=
  (r.node.val, r.controlled_link.val, r.priority.val, pause c)

def receiveId (r : PfcControlTransitionRecord) : Nat × Nat × Nat × Bool :=
  (r.controller.val, r.controlled_link.val, r.priority.val, pause r.action)

def sent (st : ReplayState) (r : PfcThresholdTransitionRecord) : ReplayState :=
  let pending := match r.emitted with
    | none => st.pending
    | some c => st.pending.insert (sendId r c) (st.pending.getD (sendId r c) 0 + 1)
  {st with
    monitors := st.monitors.insert (monitorId r)
      (observed r r.after_occupancy_bytes r.after_asserted)
    pending
    lastKey := some (key r.key)}

def received (st : ReplayState) (r : PfcControlTransitionRecord) : ReplayState :=
  let count := st.pending.getD (receiveId r) 0
  let pending := if count > 0 then st.pending.insert (receiveId r) (count - 1) else st.pending
  {st with
    queues := st.queues.insert (queueId r) (names r.after_controllers.val)
    pending
    lastKey := some (key r.key)}

private theorem unit_then {α : Type} (x : Except String Unit)
    (f : Unit → Except String α) (y : α) :
    (x >>= f) = .ok y ↔ x = .ok () ∧ f () = .ok y := by
  cases x with
  | ok u => cases u; simp [Bind.bind, Except.bind]
  | error e => simp [Bind.bind, Except.bind]

private theorem pause_eq (c : PfcControlAction) : (action c == .pause) = pause c := by
  cases c <;> rfl

/-- Exact conditions and post-state of the stateful trace checker
    on a typed threshold record, including first observation. -/
theorem threshold_step_iff (st next : ReplayState) (r : PfcThresholdTransitionRecord)
    (line : Nat) :
    PfcLog.stepRow st (thresholdRow r line) = .ok next ↔
      newer st r.key ∧ monitorContinuous st r ∧
      PfcLog.checkRow (thresholdRow r line) = .ok () ∧ sent st r = next := by
  cases hm : st.monitors.get? (monitorId r)
  case' some prev => cases prev
  all_goals
    unfold monitorId at hm
    cases hp : st.lastKey <;> cases he : r.emitted <;>
      simp only [PfcLog.stepRow, thresholdRow, newer, monitorContinuous, observed, monitorId,
        sent, sendId, hm, hp, he, Pure.pure, Except.pure] <;>
      simp [unit_then, require_ok, pause_eq, and_assoc]

/-- A delivery is permitted at a zero pending count. A control row
    consumes one matching outstanding frame when there is one. -/
theorem control_step_iff (st next : ReplayState) (r : PfcControlTransitionRecord)
    (line : Nat) :
    PfcLog.stepRow st (controlRow r line) = .ok next ↔
      newer st r.key ∧ queueContinuous st r ∧
      PfcLog.checkRow (controlRow r line) = .ok () ∧ received st r = next := by
  have diff : (PfcLog.Kind.control == PfcLog.Kind.threshold) = false := rfl
  cases hm : st.queues.get? (queueId r) <;> unfold queueId at hm <;>
    cases hp : st.lastKey <;>
      simp only [PfcLog.stepRow, controlRow, newer, queueContinuous, queueId, received, receiveId,
        hm, hp, Pure.pure, Except.pure, diff] <;> simp [unit_then, require_ok, pause_eq]
  all_goals
    first
    | exact fun _ _ => ⟨of_decide_eq_true, decide_eq_true⟩
    | exact ⟨fun ⟨a, b, c⟩ => ⟨of_decide_eq_true a, of_decide_eq_true b, c⟩,
        fun ⟨a, b, c⟩ => ⟨decide_eq_true a, decide_eq_true b, c⟩⟩

end QueuePfcProof
