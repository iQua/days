import Proof.Roce.Request

/-! Classification of all four restart sources, including an old
echo, and of all responses that cannot request a new event. -/

namespace RoceProof

open LeanGuard.Days.Roce
open RoceSpec (slots packets)

variable {c : SenderConfig} {s : SenderState} {n phase rate due ack : Nat} {f : Option Nat}
  {within nack : Bool}

private theorem fresh_request (arrival : phase ≤ n) (h : freshAck s ack nack) :
    Request c (clocksOf s f) n phase within
      (settled c rate (freshRestart c rate n due within f (afterAck c n ack nack s))) := by
  let a := afterAck c n ack nack s
  have unchanged : Request c (clocksOf s f) n phase within (settled c rate (a, none)) :=
    no_request (q := s) (s := a) rfl rfl _
  have order : s.sndUna ≤ a.sndUna := le_max_left _ _
  have shift : s.sndUna < a.sndUna ∨ a.nextPsn = a.sndUna := by
    cases nack <;> simp [a, afterAck, withDeadline, freshAck] at h ⊢
    omega
  unfold freshRestart
  split
  · exact unchanged
  · rename_i eligible
    simp only [Bool.or_eq_true, decide_eq_true_eq, not_or, not_le] at eligible
    have idle : (clocksOf s f).tick = none := by
      have inactive : s.pacer ≠ .armed := eligible.1.1
      simp [clocksOf, pendingTick, inactive]
    cases f with
    | none => exact request_grid (q := s) (s := a) rfl rfl rfl order _
    | some floor =>
      simp only
      split
      · rename_i early
        split
        · exact unchanged
        · have req := Request.floor (s := a) (rate := rate) (c := c) (within := within)
            idle rfl arrival early
          cases within <;> exact req
      · rename_i later
        have req := Request.immediate (s := a) (rate := rate) (c := c) (within := within)
          (phase := phase) idle rfl (Nat.lt_of_not_ge later) shift
        rw [restart, ite_eq_right (by simp [eligible.1.1, Nat.not_le.mpr eligible.1.2,
          Nat.not_le.mpr eligible.2])]
        cases within <;> exact req

theorem feedback_request (ce : Option Bool) (arrival : phase ≤ n)
    (free : f ≠ none → pendingTick s = none) :
    Request c (clocksOf s f) n phase within
      (onFeedback c rate n ack due nack ce within f s) := by
  by_cases h : freshAck s ack nack
  · rw [feedback_fresh _ _ _ _ _ _ _ _ _ _ h]
    exact fresh_request arrival h
  simp only [onFeedback, ite_eq_left (stale_condition _ _ _ h)]
  cases f with
  | none => exact no_request (s := s) rfl rfl _
  | some floor =>
    simp only
    split
    · rename_i recheck
      have early : n ≤ floor := by simp at recheck; grind
      have off : (clocksOf s (some floor)).tick = none := free (by simp)
      have req := Request.floor (s := s) (rate := rate) (c := c) (within := within)
        off rfl arrival early
      cases within <;> exact req
    · exact no_request (s := s) rfl rfl _

theorem resume_request :
    Request c (clocksOf s none) n phase within (onResume c rate n within s) :=
  request_grid (s := s) rfl rfl rfl le_rfl none

theorem timeout_request :
    Request c (clocksOf s f) n phase within (onTimeout c rate n within s) :=
  request_grid (q := s) (s := withDeadline c {s with nextPsn := s.sndUna} (some (n + c.rtoNs)))
    rfl rfl rfl le_rfl f

end RoceProof
