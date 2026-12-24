import Proof.Round.End.Sorts

/-! # The sort on a list of a concrete run

The library model starts a sort from an unknown order (`Sorted.shuffled`), so Lean cannot evaluate a sort. If the keys are distinct, the result is known in spite of that (`sorts_to`). -/

namespace EndCode

open Aeneas Aeneas.Std Result RustTime

theorem shuffled_nil {T : Type} : (Sorted.shuffled ([] : List T)).val = [] := (Sorted.shuffled _).property.eq_nil
theorem shuffled_one {T : Type} (x : T) : (Sorted.shuffled [x]).val = [x] := (Sorted.shuffled _).property.eq_singleton

/-- **A sort by distinct keys returns the ascending list `r`.** -/
theorem sorts_to {T K : Type} {cmp : K → K → Result Ordering} {le : K → K → Prop} (reads : ∀ a b, ∃ o, cmp a b = ok o ∧ (o = .lt → le a b) ∧ (o ≠ .lt → le b a))
    (trans : ∀ {a b c}, le a b → le b c → le a c) {l r : List (K × T)} (perm : r.Perm l) (order : r.Pairwise fun a b => le a.1 b.1 ∧ ¬le b.1 a.1) :
    Sorted.of (fun a b => cmp a.1 b.1) [] (Sorted.shuffled l).val = ok r := by
  obtain ⟨s, run, perm', order'⟩ := sorted_of (cmp := fun a b : K × T => cmp a.1 b.1) (le := fun a b => le a.1 b.1) (fun a b => reads a.1 b.1) trans (Sorted.shuffled l).val [] .nil
  rw [run]
  have all : s.Perm r := ((by simpa using perm' : s.Perm _).trans (Sorted.shuffled l).property).trans perm.symm
  have sym : Std.Symm fun a b : K × T => ¬(le a.1 b.1 ∧ le b.1 a.1) := ⟨fun _ _ no h => no h.symm⟩
  have apart := order.imp (S := fun a b : K × T => ¬(le a.1 b.1 ∧ le b.1 a.1)) fun h both => h.2 both.2
  refine congrArg ok (List.Perm.eq_of_pairwise (fun a b ma mb ab ba => ?_) order' (order.imp fun h => h.1) all)
  by_contra other
  exact apart.forall (all.mem_iff.mp ma) mb other ⟨ab, ba⟩

/-- The sort of packets, or of path choices, by their ids. -/
theorem ids_to {T : Type} {l r : List (event.PayloadId × T)} (perm : r.Perm l) (order : r.Pairwise fun a b => a.1.val < b.1.val) :
    Sorted.of (fun a b => event.PayloadId.Insts.CoreCmpOrd.cmp a.1 b.1) [] (Sorted.shuffled l).val = ok r :=
  sorts_to (le := fun a b : event.PayloadId => a.val ≤ b.val) (fun a b => ⟨_, DispatchProof.Library.compared a b, fun is => (Nat.compare_eq_lt.mp is).le, fun is => Nat.not_lt.mp fun lt => is (Nat.compare_eq_lt.mpr lt)⟩)
    Nat.le_trans perm (order.imp fun lt => ⟨lt.le, Nat.not_le.mpr lt⟩)

/-- The sort of events by their keys. -/
theorem events_to {T : Type} {l r : List (event.EventKey × T)} (perm : r.Perm l) (order : r.Pairwise fun a b => EventProof.key a.1 < EventProof.key b.1) :
    Sorted.of (fun a b => event.EventKey.Insts.CoreCmpOrd.cmp a.1 b.1) [] (Sorted.shuffled l).val = ok r :=
  sorts_to (le := fun a b => EventProof.key a ≤ EventProof.key b) keys_compared DaysExecutor.EventKey.le_trans perm
    (order.imp fun lt => ⟨DaysExecutor.EventKey.lt_implies_le lt, DaysExecutor.EventKey.not_le_of_lt lt⟩)

end EndCode
