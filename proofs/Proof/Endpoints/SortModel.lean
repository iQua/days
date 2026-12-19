import Aeneas

namespace SortModel

open Aeneas.Std
open scoped Classical

variable {α : Type}

/-- Any total transitive comparison admits a sorted permutation. -/
theorem ordered (xs : List α) (r : α → α → Prop)
    (trans : ∀ a b c, r a b → r b c → r a c) (total : ∀ a b, r a b ∨ r b a) :
    ∃ ys : List α, ys.Perm xs ∧ ys.Pairwise r := by
  let le : α → α → Bool := fun a b => decide (r a b)
  have chain : ∀ a b c, le a b → le b c → le a c := by simpa [le] using trans
  have all : ∀ a b, (le a b || le b a) = true := by simpa [le] using total
  refine ⟨xs.mergeSort le, List.mergeSort_perm _ _, ?_⟩
  simpa [le] using List.pairwise_mergeSort chain all xs

theorem slice (xs : Slice α) (r : α → α → Prop)
    (trans : ∀ a b c, r a b → r b c → r a c) (total : ∀ a b, r a b ∨ r b a) :
    ∃ ys : Slice α, ys.val.Perm xs.val ∧ ys.val.Pairwise r := by
  obtain ⟨ys, perm, sorted⟩ := ordered xs.val r trans total
  have bound : ys.length ≤ Usize.max := by rw [perm.length_eq]; scalar_tac
  refine ⟨Slice.from ys bound, ?_⟩
  rw [Slice.from_val]
  exact ⟨perm, sorted⟩

end SortModel
