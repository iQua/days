import Proof.Round.End.Sorts
import Proof.Dispatch.Evaluate

/-! # The sort on a list of a concrete run

The library model starts a sort from an unknown order (`Sorted.shuffled`), so Lean cannot evaluate a sort. If entries with equal keys are equal, the result is known in spite of that (`sort_to`). -/

namespace EndCode

open Aeneas Aeneas.Std Result RustTime
open DispatchProof.Small

variable {T K F : Type} {key : core.ops.function.FnMut F T K} {ord : core.cmp.Ord K} {f : F} {k : T → K} {le : K → K → Prop}

/-- **A sort returns the ascending list `r`**, if entries with equal keys are equal. -/
theorem sort_to (keys : ∀ x, key.call_mut f x = ok (k x, f)) (reads : ∀ a b, ∃ o, ord.cmp a b = ok o ∧ (o = .lt → le a b) ∧ (o ≠ .lt → le b a)) (trans : ∀ {a b c}, le a b → le b c → le a c)
    {l r : List T} (small : Nat.ble l.length 4294967295 = true) (perm : r.Perm l) (order : r.Pairwise fun a b => le (k a) (k b)) (one : ∀ a ∈ r, ∀ b ∈ r, le (k a) (k b) → le (k b) (k a) → a = b) :
    core.slice.Slice.sort_unstable_by_key key ord (lit l) f = ok (lit r) := by
  obtain ⟨t, run, all, order'⟩ := by_key keys reads trans (lit l)
  rw [run]
  rw [lit_val l small] at all
  have small' : Nat.ble r.length 4294967295 = true := by rw [perm.length_eq]; exact small
  exact congrArg ok (Slice.ext _ _ ((List.Perm.eq_of_pairwise (fun a b ma mb ab ba => one a (perm.mem_iff.mpr (all.mem_iff.mp ma)) b mb ab ba) order' order (all.trans perm.symm)).trans (lit_val r small').symm))

/-- The sort of packets by their ids. -/
theorem ids_to {key : core.ops.function.FnMut F T event.PayloadId} {f : F} {k : T → event.PayloadId} (keys : ∀ x, key.call_mut f x = ok (k x, f)) {l r : List T} (small : Nat.ble l.length 4294967295 = true)
    (perm : r.Perm l) (order : r.Pairwise fun a b => (k a).val ≤ (k b).val) (one : ∀ a ∈ r, ∀ b ∈ r, (k a).val = (k b).val → a = b) :
    core.slice.Slice.sort_unstable_by_key key event.PayloadId.Insts.CoreCmpOrd (lit l) f = ok (lit r) :=
  sort_to keys (le := fun a b : event.PayloadId => a.val ≤ b.val) (fun a b => ⟨_, DispatchProof.Library.compared a b, fun is => (Nat.compare_eq_lt.mp is).le, fun is => Nat.not_lt.mp fun lt => is (Nat.compare_eq_lt.mpr lt)⟩)
    Nat.le_trans small perm order fun a ma b mb ab ba => one a ma b mb (Nat.le_antisymm ab ba)

/-- The sort of events by their keys. -/
theorem events_to {l r : List event.Event} (small : Nat.ble l.length 4294967295 = true) (perm : r.Perm l) (order : r.Pairwise fun a b => EventProof.key a.key ≤ EventProof.key b.key)
    (one : ∀ a ∈ r, ∀ b ∈ r, EventProof.key a.key = EventProof.key b.key → a = b) :
    fel.sort_events.closure.Insts.CoreOpsFunctionFnOnceTupleVecEventVecEvent.call_once () ⟨lit l⟩ = ok ⟨lit r⟩ := by
  have run := sort_to (key := fel.sort_by_key.closure.Insts.CoreOpsFunctionFnMutTupleShared0EventEventKey) (ord := event.EventKey.Insts.CoreCmpOrd) (f := ()) (k := fun a : event.Event => a.key)
    (le := fun a b => EventProof.key a ≤ EventProof.key b) (fun _ => rfl) keys_compared
    DaysExecutor.EventKey.le_trans small perm order fun a ma b mb ab ba => one a ma b mb (DaysExecutor.EventKey.le_antisymm ab ba)
  simp only [fel.sort_events.closure.Insts.CoreOpsFunctionFnOnceTupleVecEventVecEvent.call_once, fel.sort_by_key, lift, alloc.vec.Vec.deref_mut, bind_ok, Std.uncurry_apply_pair, run]

end EndCode
