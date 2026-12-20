import Proof.Roce.Fronts

/-! Projection of a response. A newly installed timeout consumes one
reply, except on a live firing. Imported stale timeouts are inert. -/

namespace RoceProof

open LeanGuard.Days.Roce
open RoceSpec (slots packets)

variable {c : SenderConfig} {s t : SenderState} {n rate phase stop due ack : Nat}
    {f f' : Option Nat} {within nack : Bool} {out : SenderResult}

theorem ack_alarm (ht : timedRight c s) (step : SameData (ackState c n ack nack s) t) :
    Alarm c.rtoNs n s.rtoDeadlineNs t.rtoDeadlineNs 0 1
      (RoceSpec.replace c s ack n nack).install.isSome.toNat := by
  rw [step.timer, ackState, RoceSpec.replace]
  split
  · rename_i fresh
    have active := (fresh_test s ack nack).mp fresh
    have progress : s.sndUna ≤ ack := by have := frontier_move _ _ _ active; omega
    simp only [afterAck, withDeadline, max_eq_right progress, Bool.and_eq_true,
      bne_iff_ne, decide_eq_true_eq]
    by_cases renew : c.rtoNs ≠ 0 ∧ ack < s.bytesEmitted
    · have armed := ht.mpr ⟨renew.1, progress.trans_lt renew.2⟩
      cases timer : s.rtoDeadlineNs
      · simp [timer] at armed
      · simp only [ite_eq_left renew]
        exact .replace (Nat.pos_of_ne_zero renew.1)
    · simp only [ite_eq_right renew]
      cases s.rtoDeadlineNs
      · exact .idle
      · exact .disarm
  · exact .idle

theorem Request.pulse {x : ClockState} {replies cost : Nat}
    (req : Request c x n phase within out)
    (retain : f' = none ∨ f' = x.floor)
    (care : f' ≠ none → out.state.pacer = .parked ∧ out.state.sndUna < c.totalBytes)
    (cmp : RoceSpec.consistentStop stop within out)
    (move : Progress c x (clocksOf out.state f'))
    (timer : Alarm c.rtoNs n x.timer out.state.rtoDeadlineNs 0 replies cost) :
    Pulse c stop x (clocksOf out.state f') n phase phase
      ⟨0, (out.stopQuery.filter (· ≤ stop)).isSome.toNat, replies, cost⟩ := by
  rw [← req.issue stop cmp]
  exact .other (req.drift _ retain care) move timer

theorem feedback_pulse (ce : Bool) (arrival : phase ≤ n) (ht : timedRight c s)
    (aligned : boundary c s.sndUna = true) (top : ack ≤ c.totalBytes)
    (valid : boundary c ack = true) (off : f ≠ none → pendingTick s = none)
    (retain : f' = none ∨ f' = f)
    (result : out = onFeedback c rate n ack due nack (some ce) within f s)
    (care : f' ≠ none → out.state.pacer = .parked ∧ out.state.sndUna < c.totalBytes)
    (cmp : RoceSpec.consistentStop stop within out) :
    Pulse c stop (clocksOf s f) (clocksOf out.state f') n phase phase
      ⟨0, (out.stopQuery.filter (· ≤ stop)).isSome.toNat, 1,
         (RoceSpec.replace c s ack n nack).install.isSome.toNat⟩ := by
  subst out
  exact (feedback_request (some ce) arrival off).pulse retain care cmp
    ((feedback_data _).progress aligned top valid _ _) (ack_alarm ht (feedback_data _))

theorem resume_pulse (cmp : RoceSpec.consistentStop stop within (onResume c rate n within s)) :
    let z := onResume c rate n within s
    Pulse c stop (clocksOf s none) (clocksOf z.state none) n phase phase
      ⟨0, (z.stopQuery.filter (· ≤ stop)).isSome.toNat, 0, 0⟩ := by
  have step := release_data (c := c) (s := s) (n := n) (rate := rate) (within := within)
  refine resume_request.pulse (.inl rfl) (by simp) cmp ?_ ?_
  · constructor <;> simp [clocksOf, step.una, step.cursor]
  · rw [step.timer]
    exact .idle

theorem timeout_pulse (ht : timedRight c s) (active : s.rtoDeadlineNs = some n)
    (cmp : RoceSpec.consistentStop stop within (onTimeout c rate n within s)) :
    let z := onTimeout c rate n within s
    Pulse c stop (clocksOf s f) (clocksOf z.state none) n phase phase
      ⟨0, (z.stopQuery.filter (· ≤ stop)).isSome.toNat, 0, 1⟩ := by
  obtain ⟨on, pending⟩ := ht.mp (by simp [active])
  have step := timeout_data (c := c) (s := s) (n := n) (rate := rate) (within := within)
  refine timeout_request.pulse (.inl rfl) (by simp) cmp ?_ ?_
  · constructor <;> simp [clocksOf, step.una, step.cursor, expiredState, withDeadline]
  · rw [step.timer]
    simp [clocksOf, active, expiredState, withDeadline, on, pending]
    exact .fire (Nat.pos_of_ne_zero on)

end RoceProof
