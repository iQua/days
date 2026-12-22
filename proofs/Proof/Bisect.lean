import Proof.Words

/-! One probe of a bisection over a slice, for the SP and WFQ insertion
ranks. The caller supplies the order that makes its test monotone. -/
namespace Protocols

open Aeneas Aeneas.Std Result

/-- On a list where the test stays true once it holds, a probe tells on
which side of it the first hit lies. -/
theorem probe {α : Type} {p : α → Bool} {xs : List α}
    (mono : xs.Pairwise fun a b => p a = true → p b = true) {m : Nat} (h : m < xs.length) :
    if p xs[m] = true then xs.findIdx p ≤ m else m < xs.findIdx p := by
  split
  · rename_i hit
    refine Nat.le_of_not_lt fun before => ?_
    simp [List.not_of_lt_findIdx before] at hit
  · rename_i miss
    refine Nat.lt_of_not_le fun after => miss ?_
    have found : p (xs[xs.findIdx p]'(by omega)) = true := List.findIdx_getElem
    rcases Nat.lt_or_eq_of_le after with lt | eq
    · exact List.pairwise_iff_getElem.mp mono _ _ _ h lt found
    · simpa only [eq] using found

/-- The midpoint `lo + (hi - lo) / 2` and its successor fit the word. -/
theorem midpoint {lo hi : Usize} (h : lo.val < hi.val) :
    ∃ d half mid next : Usize, hi - lo = ok d ∧ d / 2#usize = ok half ∧ lo + half = ok mid ∧
      mid + 1#usize = ok next ∧ lo.val ≤ mid.val ∧ mid.val < hi.val ∧ next.val = mid.val + 1 := by
  obtain ⟨d, sub, dv⟩ := success (Usize.sub_spec (x := hi) (y := lo) (by omega))
  obtain ⟨half, div, hv⟩ := success (Usize.div_spec d (y := 2#usize) (by decide))
  have two : (2#usize).val = 2 := rfl
  rw [two] at hv
  obtain ⟨mid, add, mv⟩ := success (Usize.add_spec (x := lo) (y := half) (by scalar_tac))
  obtain ⟨next, inc, nv⟩ := success (Usize.add_spec (x := mid) (y := 1#usize) (by scalar_tac))
  exact ⟨d, half, mid, next, sub, div, add, inc, by omega, by omega, nv⟩

end Protocols
