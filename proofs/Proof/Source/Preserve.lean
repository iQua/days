import Proof.Source.Spec

/-! Each emission keeps the constant generator consistent and reduces its remaining
packet count by one. -/

namespace SourceSpec

theorem Constant.emit_consistent (c : Constant) (stop k : ℕ) :
    let e := c.emit stop k
    c.Consistent stop e.packets e.bytes e.next := by
  refine ⟨rfl, ?_⟩
  simp only [Constant.emit, Constant.after]
  by_cases h : c.sends (k + 1)
  · by_cases hs : c.departure (k + 1) ≤ stop
    · simp [h, hs]
    · simp [h, hs]; omega
  · simp [h]

theorem Constant.remaining_step (c : Constant) (k r : ℕ) (h : c.Remaining k r) :
    c.Remaining (k + 1) (r - 1) := by
  intro j
  have := h (j + 1)
  rw [show k + (j + 1) = k + 1 + j by omega] at this
  rw [this]; omega

end SourceSpec
