import LeanGuard.Days.Dcqcn.Semantics

namespace DcqcnHostProof

open LeanGuard.Days.Dcqcn

/-- The pending contribution is an exact multiple of the Q63 denominator. -/
theorem alpha_step_eq (c : Config) (a : Nat) (pending : Bool) :
    alphaStep c a pending =
      (alphaOne - c.gQ63) * a / alphaOne + (if pending then c.gQ63 else 0) := by
  cases pending
  · rfl
  · exact Nat.add_mul_div_right _ _ (by decide : 0 < alphaOne)

theorem alpha_step_le (c : Config) (a : Nat) (pending : Bool)
    (hg : c.gQ63 ≤ alphaOne) (ha : a ≤ alphaOne) :
    alphaStep c a pending ≤ alphaOne := by
  rw [alpha_step_eq]
  calc
    _ ≤ (alphaOne - c.gQ63) * alphaOne / alphaOne + c.gQ63 := by
      apply Nat.add_le_add (Nat.div_le_div_right (Nat.mul_le_mul_left _ ha))
      cases pending
      · exact Nat.zero_le _
      · exact Nat.le_refl _
    _ = alphaOne := by rw [Nat.mul_div_cancel _ (by decide), Nat.sub_add_cancel hg]

theorem decay_le (c : Config) (n a : Nat) (hg : c.gQ63 ≤ alphaOne) (ha : a ≤ alphaOne) :
    decay c n a ≤ alphaOne := by
  induction n generalizing a with
  | zero => exact ha
  | succ n ih =>
    rw [decay]
    split
    · exact Nat.zero_le _
    · exact ih _ (alpha_step_le c a false hg ha)

end DcqcnHostProof
