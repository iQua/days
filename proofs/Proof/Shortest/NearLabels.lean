import Proof.Shortest.Bounds

namespace ShortestProof

open ShortestSpec

variable {g : Graph} {s t : Nat}

theorem minimum_zero : Minimum g s t 0 :=
  Labels.minimum (label := fun _ => 0) ⟨rfl, rfl, fun _ _ _ => Nat.zero_le _⟩

theorem minimum_one (different : s ≠ t) : Minimum g s t 1 := by
  apply Labels.minimum (label := fun v => if v = s then 0 else 1)
  refine ⟨ite_eq_left rfl, ite_eq_right different.symm, ?_⟩
  intro u v _
  split_ifs <;> omega

theorem minimum_two (different : s ≠ t) (apart : ¬ g.Edge s t) : Minimum g s t 2 := by
  apply Labels.minimum (label := fun v => if v = s then 0 else if v = t then 2 else 1)
  refine ⟨ite_eq_left rfl, by simp [different.symm], ?_⟩
  intro u v edge
  have noJump : ¬ (u = s ∧ v = t) := by
    rintro ⟨rfl, rfl⟩
    exact apart edge
  split_ifs <;> omega

/-- The middle two levels separate neighbors of the source from those of
the target. No enumeration or uniqueness of the links is required. -/
theorem minimum_three (different : s ≠ t) (apart : ¬ g.Edge s t)
    (separate : ∀ v, g.Edge s v → ¬ g.Edge t v) : Minimum g s t 3 := by
  classical
  apply Labels.minimum (label := fun v =>
    if v = s then 0 else if v = t then 3 else if g.Edge s v then 1 else 2)
  refine ⟨ite_eq_left rfl, by simp [different.symm], ?_⟩
  intro u v edge
  by_cases hu : u = s
  · subst u
    have hv : v ≠ t := fun h => apart (h ▸ edge)
    simp only [ite_eq_right hv, ite_eq_left edge]
    split_ifs <;> omega
  by_cases hv : v = t
  · subst v
    have far : ¬ g.Edge s u := fun h => separate u h edge.symm
    simp only [ite_eq_right hu, ite_eq_right different.symm, ite_eq_right far]
    split_ifs <;> omega
  simp only [ite_eq_right hu, ite_eq_right hv]
  split_ifs <;> omega

end ShortestProof
