import Proof.Endpoints.GridSpec

namespace EndpointProof

open GridSpec

/-- The first switch change determines the width of any rectangular layout. -/
theorem row_zero {layout : List Entry} {s w i : Nat} (rect : Rectangle layout s w)
    (hi : i < layout.length) :
    layout[i].1 = layout[0].1 ↔ i < w := by
  rw [rect.ranks, Nat.zero_div, ← Nat.lt_one_iff, Nat.div_lt_iff_lt_mul rect.cols, Nat.one_mul]

/-- A rank change takes place exactly at each positive multiple of the width. -/
def Boundary (layout : List Entry) (w i : Nat) (pos : 0 < i) (hi : i < layout.length) : Prop :=
  layout[i].1 ≠ layout[i - 1].1 ↔ i % w = 0

private theorem boundary_iff {layout : List Entry} {w i : Nat}
    (pos : 0 < i) (hi : i < layout.length) :
    Boundary layout w i pos hi ↔
      (layout[i].1 = layout[i - 1].1 ↔ i / w = (i - 1) / w) := by
  cases i with
  | zero => omega
  | succ n =>
    unfold Boundary
    simp only [Nat.succ_div, Nat.dvd_iff_mod_eq_zero, Nat.succ_sub_one]
    split <;> omega

private theorem all_ranks {entries layout : List Entry} {w : Nat}
    (ranked : Ranked entries layout)
    (check : ∀ i (pos : 0 < i) (hi : i < layout.length), Boundary layout w i pos hi)
    (i j : Nat) (hi : i < layout.length) (hj : j < layout.length) :
    layout[i].1 = layout[j].1 ↔ i / w = j / w := by
  have mono : ∀ a b (ha : a < layout.length) (hb : b < layout.length),
      a ≤ b → layout[a].1 ≤ layout[b].1 := by
    intro a b ha hb le
    rcases Nat.eq_or_lt_of_le le with rfl | lt
    · exact Nat.le_refl _
    have ord := List.pairwise_iff_getElem.mp ranked.2 a b ha hb lt
    omega
  have span : ∀ a b (ha : a < layout.length) (hb : b < layout.length),
      a ≤ b → (layout[a].1 = layout[b].1 ↔ a / w = b / w) := by
    intro a b ha hb le
    induction b with
    | zero =>
      obtain rfl : a = 0 := by omega
      simp
    | succ b ih =>
      by_cases eq : a = b + 1
      · subst a
        simp
      have lt : b < layout.length := by omega
      have ab : a ≤ b := by omega
      have prev := ih lt ab
      have step := (boundary_iff (by omega) hb).mp (check (b + 1) (by omega) hb)
      simp only [Nat.succ_sub_one] at step
      have := mono a b ha lt ab
      have := mono b (b + 1) lt hb (by omega)
      have := Nat.div_le_div_right (c := w) ab
      have := Nat.div_le_div_right (c := w) (show b ≤ b + 1 by omega)
      omega
  by_cases h : i ≤ j
  · exact span i j hi hj h
  · rw [eq_comm, eq_comm (a := i / w)]
    exact span j i hj hi (by omega)

theorem rectangle_iff {entries layout : List Entry} {w : Nat}
    (ranked : Ranked entries layout) (nonempty : 0 < layout.length) (positive : 0 < w) :
    Rectangle layout (layout.length / w) w ↔
      layout.length % w = 0 ∧
      ∀ i (pos : 0 < i) (hi : i < layout.length), Boundary layout w i pos hi := by
  constructor
  · intro rect
    refine ⟨?_, fun i pos hi => (boundary_iff pos hi).mpr (rect.ranks _ _ _ _)⟩
    exact Nat.mod_eq_zero_of_dvd ⟨layout.length / w, rect.size.trans (Nat.mul_comm _ _)⟩
  · rintro ⟨divides, check⟩
    have size := Nat.div_add_mod layout.length w
    rw [divides, Nat.add_zero, Nat.mul_comm] at size
    have rows : 0 < layout.length / w := by
      apply Nat.pos_of_ne_zero
      intro h
      rw [h, Nat.zero_mul] at size
      omega
    exact ⟨rows, positive, size.symm, all_ranks ranked check⟩

end EndpointProof
