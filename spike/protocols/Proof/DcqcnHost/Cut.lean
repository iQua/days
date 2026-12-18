import Std

namespace DcqcnHostProof

/-- The high word plus a carry for a nonzero low word is the ceiling of
`rate * alpha / 2^64`. It fits in the rate, and subtracting it rounds the
retained part down as in `decreaseCheck`. -/
theorem cut_identity (rate alpha : Nat) (ha : alpha ≤ 2 ^ 63) :
    let p := rate * alpha
    let reduction := p / 2 ^ 64 + (if p % 2 ^ 64 = 0 then 0 else 1)
    reduction ≤ rate ∧ rate - reduction = rate * (2 ^ 64 - alpha) / 2 ^ 64 := by
  have hp := Nat.mul_le_mul_left rate (show alpha ≤ 2 ^ 64 by omega)
  dsimp only
  rw [Nat.mul_sub]
  split <;> omega

end DcqcnHostProof
