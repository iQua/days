import Proof.RoundRobin.Heads

namespace RoundProof.Drr

/-- One class, with a fixed first eligible packet up to service. -/
def grants (bytes initial quantum : Nat) : Nat :=
  (bytes - initial + quantum - 1) / quantum

def grant (bytes quantum credit : Nat) : Nat :=
  if credit < bytes then credit + quantum else credit

def funding (bytes initial quantum : Nat) : Nat → Nat
  | 0 => initial
  | n + 1 => grant bytes quantum (funding bytes initial quantum n)

theorem needed_iff {q : Nat} (positive : 0 < q) (b d k : Nat) :
    grants b d q ≤ k ↔ b ≤ d + k * q := by
  unfold grants
  rw [Nat.div_le_iff_le_mul positive]
  omega

theorem funding_mono (b d q n : Nat) :
    funding b d q n ≤ funding b d q (n + 1) := by
  rw [funding, grant]
  split <;> omega

theorem funding_closed {q : Nat} (positive : 0 < q) (b d n : Nat) :
    funding b d q n = d + min n (grants b d q) * q := by
  induction n with
  | zero => simp [funding]
  | succ n ih =>
    rw [funding, grant, ih]
    by_cases h : grants b d q ≤ n
    · have enough := (needed_iff positive b d (grants b d q)).mp le_rfl
      rw [Nat.min_eq_right h, Nat.min_eq_right (Nat.le_succ_of_le h), ite_eq_right (by omega)]
    · have short := mt (needed_iff positive b d n).mpr h
      rw [Nat.min_eq_left (by omega), Nat.min_eq_left (by omega),
        ite_eq_left (by omega), Nat.succ_mul]
      omega

theorem funded_iff {q : Nat} (positive : 0 < q) (b d n : Nat) :
    b ≤ funding b d q n ↔ grants b d q ≤ n := by
  rw [funding_closed positive, ← needed_iff positive, le_min_iff]
  simp

theorem stops_at_fit {q : Nat} (positive : 0 < q) (b d n : Nat)
    (last : n ≤ max (grants b d q) 1) :
    funding b d q n = if d < b then d + n * q else d := by
  rw [funding_closed positive]
  have zero : grants b d q ≤ 0 ↔ b ≤ d := by simpa using needed_iff positive b d 0
  split
  · rw [Nat.min_eq_left (by omega)]
  · rw [show grants b d q = 0 from by omega]
    simp

end RoundProof.Drr
