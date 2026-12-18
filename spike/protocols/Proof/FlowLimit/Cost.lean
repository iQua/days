import LeanGuard.Days.Semantics

namespace FlowLimitProof

/-- A zero gain suffices exactly when the initial balance covers the cost. -/
def funded (cost balance gain : Nat) : Prop :=
  0 < gain ∨ cost ≤ balance

def wait (cost balance gain : Nat) : Nat :=
  if balance < cost then (cost - balance + gain - 1) / gain else 0

def fullTicks (n price balance gain : Nat) : Nat :=
  max n (wait (n * price) balance gain)

def rounds (n tail price last balance gain : Nat) : Nat :=
  let f := fullTicks n price balance gain
  if tail = 0 then f
  else f + max (wait last (balance + f * gain - n * price) gain) 1

theorem wait_iff {cost balance gain : Nat} (pay : funded cost balance gain) (t : Nat) :
    wait cost balance gain ≤ t ↔ cost ≤ balance + t * gain := by
  unfold wait
  split
  · have pos : 0 < gain := by unfold funded at pay; omega
    rw [← Nat.lt_succ_iff, Nat.div_lt_iff_lt_mul pos, Nat.succ_mul]
    omega
  · omega

theorem full_iff {n price balance gain : Nat} (pay : funded (n * price) balance gain) (t : Nat) :
    fullTicks n price balance gain ≤ t ↔ n ≤ t ∧ n * price ≤ balance + t * gain := by
  rw [fullTicks, Nat.max_le, wait_iff pay]

theorem full_bound {n price balance gain : Nat} (pay : funded (n * price) balance gain) :
    n * price ≤ balance + fullTicks n price balance gain * gain :=
  ((full_iff pay _).mp (Nat.le_refl _)).2

theorem full_zero (price balance gain : Nat) : fullTicks 0 price balance gain = 0 := by
  simp [fullTicks, wait]

private theorem succ_eq {a b : Nat} (pos : 0 < a)
    (test : ∀ t, a ≤ t + 1 ↔ b ≤ t) : a = b + 1 := by
  have h := (test b).mpr (Nat.le_refl _)
  have j := (test (a - 1)).mp (by omega)
  omega

theorem full_send {n price balance gain : Nat}
    (pay : funded ((n + 1) * price) balance gain) (ready : price ≤ balance + gain) :
    fullTicks (n + 1) price balance gain =
      fullTicks n price (balance + gain - price) gain + 1 := by
  have enough : funded (n * price) (balance + gain - price) gain := by
    unfold funded at *
    rw [Nat.succ_mul] at pay
    omega
  refine succ_eq (Nat.lt_of_lt_of_le (Nat.succ_pos _) (Nat.le_max_left ..)) fun t => ?_
  rw [full_iff pay, full_iff enough, Nat.succ_mul, Nat.succ_mul]
  omega

theorem full_block {n price balance gain : Nat}
    (pay : funded ((n + 1) * price) balance gain) (blocked : balance + gain < price) :
    fullTicks (n + 1) price balance gain = fullTicks (n + 1) price (balance + gain) gain + 1 := by
  have enough : funded ((n + 1) * price) (balance + gain) gain := by unfold funded at *; omega
  refine succ_eq (Nat.lt_of_lt_of_le (Nat.succ_pos _) (Nat.le_max_left ..)) fun t => ?_
  rw [full_iff pay, full_iff enough, Nat.succ_mul, Nat.succ_mul]
  -- A missed tick cannot be made up by sending two full packets at once.
  have gap : t * gain ≤ t * price := Nat.mul_le_mul_left _ (by omega)
  constructor
  · rintro ⟨len, credit⟩
    by_cases h : n = t
    · subst n; omega
    · omega
  · omega

theorem rounds_send {n tail price last balance gain : Nat}
    (pay : funded ((n + 1) * price) balance gain) (ready : price ≤ balance + gain) :
    rounds (n + 1) tail price last balance gain =
      rounds n tail price last (balance + gain - price) gain + 1 := by
  unfold rounds
  rw [full_send pay ready]
  generalize fullTicks n price (balance + gain - price) gain = f
  have h : balance + (f + 1) * gain - (n + 1) * price =
      balance + gain - price + f * gain - n * price := by
    rw [Nat.succ_mul, Nat.succ_mul]
    omega
  simp only [h]
  split <;> omega

theorem rounds_block {n tail price last balance gain : Nat}
    (pay : funded ((n + 1) * price) balance gain) (blocked : balance + gain < price) :
    rounds (n + 1) tail price last balance gain =
      rounds (n + 1) tail price last (balance + gain) gain + 1 := by
  unfold rounds
  rw [full_block pay blocked]
  generalize fullTicks (n + 1) price (balance + gain) gain = f
  have h : balance + (f + 1) * gain = balance + gain + f * gain := by
    rw [Nat.succ_mul]
    omega
  simp only [h]
  split <;> omega

theorem rounds_last {tail price last balance gain : Nat}
    (p : tail ≠ 0) :
    rounds 0 tail price last balance gain = fullTicks 1 last balance gain := by
  simp [rounds, full_zero, p]
  simp [fullTicks, Nat.max_comm]

end FlowLimitProof
