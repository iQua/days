import Proof.Roce.Replay
import LeanGuard.Days.RoceWitness

/-! The transport witness compares sets keyed by dispatch and token.
An installation and a cancellation have different keys even if the
two deadlines coincide. -/

namespace RoceProof.Guard

open LeanGuard.Days.Roce LeanGuard.Days.RoceEventLog LeanGuard.Days.RoceWitness

def requested (r : SenderRow) : Option Nat :=
  if r.kind = .tick ∨ r.before.pacer ≠ .armed then pendingTick r.after else none

def reset (r : SenderRow) : Bool :=
  r.after.sndUna > r.before.sndUna ||
    (r.kind == .nack && r.inputAcknowledgment == some r.before.sndUna)

def replacement (r : SenderRow) : RoceSpec.Replacement :=
  ⟨if reset r then r.before.rtoDeadlineNs else none,
   if reset r || r.kind == .timeout || r.before.rtoDeadlineNs.isNone then
     r.after.rtoDeadlineNs else none⟩

def insertTimer (ts : Timers) (id token : Nat) (cancel : Bool) (kind : String)
    (time : Option Nat) : Timers :=
  match time with
  | none => ts
  | some t => ts.insert (id, cancel, token, kind, t)

def inventory (ts : Timers) (id token : Nat) (tick : Option Nat)
    (change : RoceSpec.Replacement) : Timers :=
  let paced := insertTimer ts id token false "pacing_timer" tick
  let removed := insertTimer paced id token true "timeout" change.remove
  insertTimer removed id token false "timeout" change.install

theorem requested_iff (r : SenderRow)
    (visible : r.after.pacer = .armed → r.after.nextTickNs.isSome) :
    requested r = if r.after.pacer == .armed && (r.kind == .tick || r.before.pacer != .armed)
      then some (r.after.nextTickNs.getD 0) else none := by
  by_cases armed : r.after.pacer = .armed
  · obtain ⟨t, time⟩ := Option.isSome_iff_exists.mp (visible armed)
    simp [requested, pendingTick, armed, time]
  · simp [requested, pendingTick, armed]

theorem timers_replayed (r : SenderRow) (ts : Timers) (id token : Nat)
    (visible : r.after.pacer = .armed → r.after.nextTickNs.isSome) :
    changeTimers ts id token r = inventory ts id token (requested r) (replacement r) := by
  rw [requested_iff r visible]
  simp only [changeTimers, Id.run, inventory, replacement, reset]
  generalize (r.after.pacer == .armed && (r.kind == .tick || r.before.pacer != .armed)) = pace
  by_cases changed : reset r = true
  · unfold reset at changed
    simp only [changed, Bool.true_or, ite_true]
    cases pace <;> cases r.before.rtoDeadlineNs <;> cases r.after.rtoDeadlineNs <;> rfl
  · have no := Bool.eq_false_iff.mpr changed
    unfold reset at no
    simp only [no, Bool.false_or, Bool.false_eq_true, ite_false]
    cases pace <;> cases old : r.before.rtoDeadlineNs <;> cases r.after.rtoDeadlineNs <;>
      simp [insertTimer] <;> first | rfl | (split <;> rfl)

theorem feedback_reset (r : SenderRow) (ack : Nat) (nack : Bool)
    (kind : r.kind = if nack then .nack else .ack)
    (input : r.inputAcknowledgment = some ack)
    (step : SameData (ackState r.config r.key.timeNs ack nack r.before) r.after) :
    reset r = RoceSpec.fresh r.before.sndUna ack nack := by
  apply Bool.eq_iff_iff.mpr
  cases nack <;>
    simp [reset, step.una, ackState, afterAck, withDeadline, kind, input, RoceSpec.fresh] <;>
    split_ifs <;> simp <;> omega

theorem feedback_timers (r : SenderRow) (ack : Nat) (nack : Bool)
    (kind : r.kind = if nack then .nack else .ack)
    (input : r.inputAcknowledgment = some ack)
    (step : SameData (ackState r.config r.key.timeNs ack nack r.before) r.after) :
    replacement r = RoceSpec.replace r.config r.before ack r.key.timeNs nack := by
  have silent : (r.kind == .timeout) = false := by cases nack <;> simp [kind]
  rw [replacement, feedback_reset r ack nack kind input step, silent, step.timer, ackState,
    RoceSpec.replace]
  split
  · rename_i h
    have le : r.before.sndUna ≤ ack := by
      have m := frontier_move _ _ _ ((fresh_test _ _ _).mp h)
      omega
    simp [h, afterAck, withDeadline, max_eq_right le]
  · rename_i h
    cases old : r.before.rtoDeadlineNs <;> simp [h]

/-- Every charged tick installation is a first deadline. An idle
tick contributes nothing even if the old deadline remains visible. -/
theorem tick_timers (r : SenderRow) (cost : Nat) (kind : r.kind = .tick)
    (una : r.after.sndUna = r.before.sndUna)
    (bill : Alarm r.config.rtoNs r.key.timeNs r.before.rtoDeadlineNs r.after.rtoDeadlineNs 1 0 cost) :
    requested r = pendingTick r.after ∧ replacement r =
      ⟨none, if cost = 1 then some (r.key.timeNs + r.config.rtoNs) else none⟩ := by
  simp [requested, replacement, reset, kind, una]
  generalize r.before.rtoDeadlineNs = old, r.after.rtoDeadlineNs = next at bill ⊢
  cases bill
  · cases old <;> rfl
  · rfl

theorem timeout_timers (r : SenderRow) (kind : r.kind = .timeout)
    (active : r.before.rtoDeadlineNs = some r.key.timeNs)
    (timed : timedRight r.config r.before)
    (step : SameData (expiredState r.config r.key.timeNs r.before) r.after) :
    replacement r = ⟨none, some (r.key.timeNs + r.config.rtoNs)⟩ := by
  obtain ⟨on, debt⟩ := timed.mp (by simp [active])
  simp [replacement, reset, kind, step.una, step.timer, expiredState, withDeadline, on, debt]

theorem resume_timers (r : SenderRow) (kind : r.kind = .resume)
    (step : SameData r.before r.after) : replacement r = ⟨none, none⟩ := by
  simp [replacement, reset, kind, step.una, step.timer]

end RoceProof.Guard
