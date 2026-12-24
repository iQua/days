import Proof.Round.End.Sorts

/-! # The sort on a list of a concrete run

The library model starts a sort from an unknown order (`Sorted.shuffled`), so Lean cannot evaluate a sort. If entries with equal keys are equal, the result is known in spite of that (`sorts_to`). -/

namespace EndCode

open Aeneas Aeneas.Std Result RustTime

/-- **A sort returns the ascending list `r`**, if entries with equal keys are equal. -/
theorem sorts_to {T K : Type} {cmp : K → K → Result Ordering} {le : K → K → Prop} (reads : ∀ a b, ∃ o, cmp a b = ok o ∧ (o = .lt → le a b) ∧ (o ≠ .lt → le b a))
    (trans : ∀ {a b c}, le a b → le b c → le a c) {l r : List (K × T)} (perm : r.Perm l) (order : r.Pairwise fun a b => le a.1 b.1)
    (one : ∀ a ∈ r, ∀ b ∈ r, le a.1 b.1 → le b.1 a.1 → a = b) : Sorted.of (fun a b => cmp a.1 b.1) [] (Sorted.shuffled l).val = ok r := by
  obtain ⟨s, run, perm', order'⟩ := sorted_of (cmp := fun a b : K × T => cmp a.1 b.1) (le := fun a b => le a.1 b.1) (fun a b => reads a.1 b.1) trans (Sorted.shuffled l).val [] .nil
  rw [run]
  have all : s.Perm r := ((by simpa using perm' : s.Perm _).trans (Sorted.shuffled l).property).trans perm.symm
  exact congrArg ok (List.Perm.eq_of_pairwise (fun a b ma mb ab ba => one a (all.mem_iff.mp ma) b mb ab ba) order' order all)

/-- The sort of packets by their ids. -/
theorem ids_to {T : Type} {l r : List (event.PayloadId × T)} (perm : r.Perm l) (order : r.Pairwise fun a b => a.1.val ≤ b.1.val) (one : ∀ a ∈ r, ∀ b ∈ r, a.1 = b.1 → a = b) :
    Sorted.of (fun a b => event.PayloadId.Insts.CoreCmpOrd.cmp a.1 b.1) [] (Sorted.shuffled l).val = ok r :=
  sorts_to (le := fun a b : event.PayloadId => a.val ≤ b.val) (fun a b => ⟨_, DispatchProof.Library.compared a b, fun is => (Nat.compare_eq_lt.mp is).le, fun is => Nat.not_lt.mp fun lt => is (Nat.compare_eq_lt.mpr lt)⟩)
    Nat.le_trans perm order fun a ma b mb ab ba => one a ma b mb (UScalar.eq_of_val_eq (Nat.le_antisymm ab ba))

/-- The sort of events by their keys. -/
theorem events_to {T : Type} {l r : List (event.EventKey × T)} (perm : r.Perm l) (order : r.Pairwise fun a b => EventProof.key a.1 ≤ EventProof.key b.1)
    (one : ∀ a ∈ r, ∀ b ∈ r, EventProof.key a.1 = EventProof.key b.1 → a = b) :
    Sorted.of (fun a b => event.EventKey.Insts.CoreCmpOrd.cmp a.1 b.1) [] (Sorted.shuffled l).val = ok r :=
  sorts_to (le := fun a b => EventProof.key a ≤ EventProof.key b) keys_compared DaysExecutor.EventKey.le_trans perm order
    fun a ma b mb ab ba => one a ma b mb (DaysExecutor.EventKey.le_antisymm ab ba)

end EndCode
