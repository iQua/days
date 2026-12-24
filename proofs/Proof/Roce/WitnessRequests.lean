import Proof.Roce.WitnessTimers

/-! An ACK, timeout or resume installs a pacing event only on a
successful restart. A pre-existing tick survives without duplication.
The checker infers the same request just from the two pacer states. -/

namespace RoceProof.Guard

open LeanGuard.Days.Roce LeanGuard.Days.RoceEventLog

def newTick (s : SenderState) (out : SenderResult) : Option Nat :=
  if s.pacer = .armed then none else pendingTick out.state

variable {c : SenderConfig} {s : SenderState} {n rate due ack stop : Nat}
    {within nack : Bool} {floor : Option Nat} {out : SenderResult}

private theorem settle_pending (c : SenderConfig) (s : SenderState) (rate : Nat) (st : Status) :
    pendingTick (settle c rate s st) = pendingTick s := by
  unfold pendingTick settle
  by_cases active : s.pacer = .armed
  · simp [active]
  · simp [active]
    grind

theorem restart_tick (clocked : Bool) :
    let z := settled c rate (restart c n within clocked s)
    newTick s z = if within then z.stopQuery else none := by
  simp only [restart]
  split
  · cases within <;> simp only [newTick, settled, settle_pending] <;> simp +contextual [pendingTick]
  · rename_i can
    have off : s.pacer ≠ .armed := by simp at can; exact can.1
    cases within <;> simp only [newTick, settled, settle_pending] <;>
      simp [pendingTick, off]

theorem fresh_tick :
    let z := settled c rate (freshRestart c rate n due within floor s)
    newTick s z = if within then z.stopQuery else none := by
  simp only [freshRestart]
  split
  · cases within <;> simp only [newTick, settled, settle_pending] <;> simp +contextual [pendingTick]
  · rename_i can
    have off : s.pacer ≠ .armed := by simp at can; exact can.1
    cases floor
    · exact restart_tick false
    · simp only
      split
      · split <;> cases within <;> simp only [newTick, settled, settle_pending] <;>
          simp [pendingTick, off]
      · exact restart_tick true

theorem feedback_tick (ce : Option Bool)
    (parked : floor ≠ none → s.pacer ≠ .armed) :
    let z := onFeedback c rate n ack due nack ce within floor s
    newTick s z = if within then z.stopQuery else none := by
  by_cases fresh : freshAck s ack nack
  · rw [feedback_fresh _ _ _ _ _ _ _ _ _ _ fresh]
    exact fresh_tick (s := afterAck c n ack nack s)
  simp only [onFeedback, ite_eq_left (stale_condition _ _ _ fresh)]
  cases floor
  · cases within <;> simp only [newTick, settle_pending] <;> simp +contextual [pendingTick]
  · have off := parked (by simp)
    simp only
    split <;> cases within <;> simp only [newTick, settle_pending] <;> simp [pendingTick, off]

theorem request_replayed (r : SenderRow) (other : r.kind ≠ .tick)
    (after : r.after = out.state)
    (request : newTick r.before out = if within then out.stopQuery else none)
    (answer : RoceSpec.consistentStop stop within out) :
    requested r = out.stopQuery.filter (· ≤ stop) := by
  have eq : requested r = newTick r.before out := by
    simp [requested, other, after, newTick]
  rw [eq, request]
  cases time : out.stopQuery with
  | none => simp
  | some t =>
    have choice := answer t time
    cases within <;> simp_all [Option.filter]

theorem feedback_requested (r : SenderRow) (ce : Option Bool)
    (kind : r.kind = .ack ∨ r.kind = .nack)
    (parked : floor ≠ none → r.before.pacer ≠ .armed)
    (result : out = onFeedback r.config rate r.key.timeNs ack r.controllerDueNs
      nack ce within floor r.before)
    (view : r.after = out.state) (answer : RoceSpec.consistentStop stop within out) :
    requested r = out.stopQuery.filter (· ≤ stop) := by
  subst out
  exact request_replayed r (by grind) view (feedback_tick ce parked) answer

theorem timeout_requested (r : SenderRow) (kind : r.kind = .timeout)
    (result : out = onTimeout r.config rate r.key.timeNs within r.before)
    (view : r.after = out.state) (answer : RoceSpec.consistentStop stop within out) :
    requested r = out.stopQuery.filter (· ≤ stop) := by
  subst out
  exact request_replayed r (by grind) view
    (restart_tick (c := r.config) (s := expiredState r.config r.key.timeNs r.before)
      (rate := rate) (n := r.key.timeNs) (within := within) false) answer

theorem resume_requested (r : SenderRow) (kind : r.kind = .resume)
    (result : out = onResume r.config rate r.key.timeNs within r.before)
    (view : r.after = out.state) (answer : RoceSpec.consistentStop stop within out) :
    requested r = out.stopQuery.filter (· ≤ stop) := by
  subst out
  exact request_replayed r (by grind) view
    (restart_tick (c := r.config) (s := r.before) (rate := rate)
      (n := r.key.timeNs) (within := within) false) answer

end RoceProof.Guard
