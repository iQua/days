import Proof.Time.Funs
import Proof.PacketStore.Spec
import Proof.Words

/-! # Vector reads and writes used by the packet-store proofs -/

namespace StoreProof

open Aeneas Aeneas.Std Result RustTime

theorem vindex {α : Type} (v : alloc.vec.Vec α) (i : Usize) (h : i.val < v.val.length) :
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice α) v i = ok v.val[i.val] := by
  simp [alloc.vec.Vec.index_slice_index, alloc.vec.Vec.index_usize,
    alloc.vec.Vec.getElem?_Nat_eq, List.getElem?_eq_getElem h]

theorem vindex_mut {α : Type} (v : alloc.vec.Vec α) (i : Usize) (h : i.val < v.val.length) :
    alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice α) v i =
      ok (v.val[i.val], fun x => v.set i x) := by
  simp [alloc.vec.Vec.index_mut_slice_index, alloc.vec.Vec.index_mut_usize,
    alloc.vec.Vec.index_usize, alloc.vec.Vec.getElem?_Nat_eq, List.getElem?_eq_getElem h]

theorem succ_usize (i : Usize) (h : i.val + 1 ≤ Usize.max) :
    ∃ j : Usize, i + 1#usize = ok j ∧ j.val = i.val + 1 := by
  obtain ⟨j, add, eq⟩ := Protocols.success (Usize.add_spec (x := i) (y := 1#usize) (by scalar_tac))
  exact ⟨j, add, by simpa using eq⟩

end StoreProof
