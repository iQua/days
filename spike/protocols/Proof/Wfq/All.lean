import Proof.Wfq.Iter

namespace WfqProof
open Aeneas.Std Result RustWfq RustWfq.scalar

abbrev zeroTest := wfq_complete.closure.Insts.CoreOpsFunctionFnMutTupleShared1U64Bool

abbrev allZero := RustWfq.core.slice.iter.Iter.Insts.CoreIterTraitsIteratorIteratorSharedAT.all zeroTest

theorem all_zero_iter (it : Iter U64) :
    ∃ rest, allZero it () = ok (((remaining it).map UScalar.val).all (· = 0), rest) := by
  unfold allZero RustWfq.core.slice.iter.Iter.Insts.CoreIterTraitsIteratorIteratorSharedAT.all
  generalize h : remaining it = xs
  induction xs generalizing it with
  | nil =>
    obtain ⟨x, rest, step, tail⟩ := next_slice it
    cases x with
    | some x => simp [h] at tail
    | none =>
      refine ⟨rest, ?_⟩
      rw [RustWfq.core.iter.traits.iterator.Iterator.all.default, step]
      simp
  | cons x xs ih =>
    obtain ⟨item, rest, step, tail⟩ := next_slice it
    cases item with
    | none => simp [h] at tail
    | some a =>
      simp [h] at tail
      obtain ⟨rfl, tail⟩ := tail
      rw [RustWfq.core.iter.traits.iterator.Iterator.all.default, step]
      simp only [bind_ok, zeroTest,
        wfq_complete.closure.Insts.CoreOpsFunctionFnMutTupleShared1U64Bool,
        wfq_complete.closure.Insts.CoreOpsFunctionFnMutTupleShared1U64Bool.call_mut,
        UScalar.eq_equiv, show (0#u64).val = 0 from rfl, List.map_cons, List.all_cons]
      by_cases eq : x.val = 0
      · simpa [eq] using ih rest tail.symm
      · exact ⟨rest, by simp [eq]⟩

theorem all_zero (v : alloc.vec.Vec U64) :
    ∃ rest, allZero ⟨v.deref, 0⟩ () = ok ((v.val.map UScalar.val).all (· = 0), rest) := by
  simpa [remaining, alloc.vec.Vec.deref] using all_zero_iter ⟨v.deref, 0⟩

end WfqProof
