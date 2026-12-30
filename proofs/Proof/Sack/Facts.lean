import Proof.Sack.Spec

/-!
# TCP with SACK: facts about the specification

* `lost_below`: if IsLost holds for an octet, it holds for each lower one.
* `lengths_eq`: outside a recovery the sender sends the segments of `TcpHost.lengths`.
* `enterReno_eq`, `enterCubic_eq`: a recovery starts with the cut of the controller in `Proof/Tcp/Spec.lean`, without the
  three segments that RFC 5681 §3.2 step 3 adds. The flight is at most the window (difference 25).
* `enterReno_lowers`, `enterCubic_lowers`: so no recovery raises the window, except to 2 SMSS.
-/

namespace SackSpec

open TcpSpec

/-- **IsLost can only go from true to false at higher octets.** So rule 1 of NextSeg need only look at the lowest one. -/
theorem lost_below {smss : ℕ} (rs : List Range) {s t : ℕ} (le : s ≤ t) (lost : isLost smss rs t = true) :
    isLost smss rs s = true := by
  have key : ∀ rs : List Range,
      (rs.filter fun r => decide (t + 1 < r.2)).length ≤ (rs.filter fun r => decide (s + 1 < r.2)).length ∧
      ((rs.filter fun r => decide (t + 1 < r.2)).map fun r => r.2 - max r.1 (t + 1)).sum ≤
        ((rs.filter fun r => decide (s + 1 < r.2)).map fun r => r.2 - max r.1 (s + 1)).sum := by
    intro rs
    induction rs with
    | nil => simp
    | cons r rs ih =>
      by_cases ht : t + 1 < r.2
      · have hs : s + 1 < r.2 := by omega
        simp only [List.filter_cons, ht, hs, decide_true, ↓reduceIte, List.length_cons, List.map_cons, List.sum_cons]
        omega
      · by_cases hs : s + 1 < r.2 <;>
          simp only [List.filter_cons, ht, hs, decide_true, decide_false, ↓reduceIte, Bool.false_eq_true, List.length_cons,
            List.map_cons, List.sum_cons] <;> omega
  have := key rs
  simp only [isLost, decide_eq_true_eq] at lost ⊢
  omega

/-- The limit of the number of steps has no effect: the segments are those of `TcpHost.lengths`. -/
theorem lengths_eq (cubic : Bool) (smss : ℕ) : ∀ n left room, left ≤ n →
    Sender.lengths cubic smss n left room = TcpHost.lengths cubic false smss left room
  | 0, left, room, h => by
    have : left = 0 := by omega
    subst this
    rw [TcpHost.lengths]
    simp [Sender.lengths, TcpHost.amount]
  | n + 1, left, room, h => by
    rw [TcpHost.lengths, Sender.lengths]
    by_cases z : TcpHost.amount cubic smss left room = 0
    · simp [z]
    · simp only [z, ↓reduceIte, ↓reduceDIte, Bool.false_eq_true]
      rw [lengths_eq cubic smss n _ _ (by
        have : TcpHost.amount cubic smss left room ≤ left := by unfold TcpHost.amount; split <;> omega
        omega)]

/-- The cut of Reno is that of its third duplicate ACK, without the inflation. -/
theorem enterReno_eq (s : Reno) (flight high : ℕ) (two : s.dupacks = 2) (out : s.phase ≠ .recovery)
    (free : s.recover = 0) :
    { Control.enterReno s flight high with dupacks := 3, cwnd := sat ((Control.enterReno s flight high).cwnd + sat (3 * s.smss)) } =
      (s.dupAck flight high).1 := by
  simp [Control.enterReno, Reno.dupAck, lossFlight, two, out, free, sat, word]

/-- The cut of CUBIC is that of its third duplicate ACK, without the inflation. -/
theorem enterCubic_eq (s : Cubic) (flight high : ℕ) (two : s.dupacks = 2) (out : s.phase ≠ .recovery)
    (free : s.recover = 0) :
    { Control.enterCubic s flight high with
        dupacks := 3, cwnd := min ((Control.enterCubic s flight high).ssthresh + 3 * seg) maxWindow } =
      (s.dupAck flight high).1 := by
  simp [Control.enterCubic, Cubic.dupAck, Cubic.reduce, lossFlight, Cubic.windowBytes, Control.window, two, out, free, sat, word]

/-- A recovery halves the window of Reno at least, down to the lower limit. -/
theorem enterReno_lowers (s : Reno) (flight high : ℕ) :
    (Control.enterReno s flight high).cwnd ≤ max (s.cwnd / 2) (2 * s.smss) := by
  simp only [Control.enterReno, lossThreshold, sat]
  omega

/-- A recovery leaves at most 7/10 of the window of CUBIC, down to the lower limit. -/
theorem enterCubic_lowers (s : Cubic) (flight high : ℕ) :
    (Control.enterCubic s flight high).cwnd ≤ max (s.cwnd * 7 / 10) (2 * seg) := by
  have h : toSeg (min flight (Control.cubic s).window) s.smss ≤ s.cwnd := by
    have a : min flight (Control.cubic s).window ≤ s.cwnd * s.smss / seg :=
      (min_le_right _ _).trans (min_le_left _ _)
    have b : (s.cwnd * s.smss / seg) * seg / s.smss ≤ s.cwnd :=
      Nat.div_le_of_le_mul ((Nat.div_mul_le_self _ _).trans (Nat.mul_comm _ _).le)
    have c := Nat.div_le_div_right (c := s.smss) (Nat.mul_le_mul_right seg a)
    exact (min_le_left _ _).trans (c.trans b)
  simp only [Control.enterCubic, Cubic.reduce, Cubic.threshold]
  omega

end SackSpec
