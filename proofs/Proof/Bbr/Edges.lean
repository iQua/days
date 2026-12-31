import Proof.Bbr.Spec

/-!
# The boundaries of packets

Packet `k` of a flow of `t` octets has the octets from `k * m` to `min (k * m + m) t`.
-/

namespace BbrProof

open BbrSpec (divUp)

/-- `x` is a boundary of the packets of a flow: each packet has `m` octets, and only the last one can have less. -/
def Edge (m t x : ℕ) : Prop := m ∣ x ∨ x = t

variable {m t x y : ℕ}

theorem divUp_mul (pos : 0 < m) (k : ℕ) : divUp (k * m) m = k := by
  unfold divUp
  rw [Nat.div_eq_iff pos]
  omega

theorem divUp_mono (h : x ≤ y) : divUp x m ≤ divUp y m := Nat.div_le_div_right (by omega)

theorem divUp_le (pos : 0 < m) {k : ℕ} : divUp x m ≤ k ↔ x ≤ k * m := by
  unfold divUp
  rw [Nat.div_le_iff_le_mul_add_pred pos, Nat.mul_comm m k]
  omega

theorem lt_divUp (pos : 0 < m) {k : ℕ} : k < divUp x m ↔ k * m < x := by
  rw [← not_le, divUp_le pos, not_le]

/-- A boundary below the end of the flow begins a packet. -/
theorem Edge.start (e : Edge m t x) (h : x < t) : ∃ k, x = k * m := by
  rcases e with ⟨k, e⟩ | e
  · exact ⟨k, by rw [e, Nat.mul_comm]⟩
  · omega

/-- The packet that begins at a boundary ends at the next one. -/
theorem Edge.next {k : ℕ} (e : Edge m t y) (le : y ≤ t) (h : k * m < y) : min (k * m + m) y = min (k * m + m) t := by
  rcases e with ⟨j, e⟩ | e
  · rw [Nat.mul_comm] at e
    have : k < j := by
      by_contra c
      have := Nat.mul_le_mul_right m (Nat.le_of_not_lt c)
      omega
    have : (k + 1) * m ≤ j * m := Nat.mul_le_mul_right m this
    rw [Nat.add_mul] at this
    omega
  · rw [e]

theorem Edge.stop {k : ℕ} : Edge m t (min (k * m + m) t) := by
  rcases Nat.le_total (k * m + m) t with h | h
  · rw [Nat.min_eq_left h]
    exact .inl ⟨k + 1, by rw [Nat.mul_add, Nat.mul_comm m k]; omega⟩
  · rw [Nat.min_eq_right h]
    exact .inr rfl

/-- The last packet of the octets below a boundary. -/
theorem Edge.last (pos : 0 < m) (e : Edge m t y) (h : 0 < y) :
    (y - 1) / m * m < y ∧ y = min ((y - 1) / m * m + m) t ∨ t < y := by
  by_cases c : t < y
  · exact .inr c
  have below := Nat.div_mul_le_self (y - 1) m
  have above := Nat.lt_div_mul_add (a := y - 1) pos
  refine .inl ⟨by omega, ?_⟩
  rcases e with ⟨j, e⟩ | e
  · obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by rcases j with _ | j <;> simp_all⟩
    have : (y - 1) / m = i := by
      rw [Nat.div_eq_iff pos, e, Nat.mul_add, Nat.mul_comm m i]
      omega
    rw [this]
    rw [Nat.mul_comm] at e
    rw [Nat.add_mul] at e
    omega
  · omega

/-- The number of the packet that ends at `min (k * m + m) t`. -/
theorem index_of {k : ℕ} (pos : 0 < m) (h : k * m < t) : (min (k * m + m) t - 1) / m = k := by
  rw [Nat.div_eq_iff pos]
  omega

theorem divUp_stop {k : ℕ} (pos : 0 < m) (h : k * m < t) : divUp (min (k * m + m) t) m = k + 1 := by
  refine le_antisymm ((divUp_le pos).mpr (by rw [Nat.add_mul]; omega)) ((lt_divUp pos).mpr (by omega))

end BbrProof
