import Proof.Wfq.Class

namespace WfqProof
open Aeneas.Std Result

variable {T : Type}

/-- The vector reads and write-back functions used by wfq_complete. -/
theorem index (v : alloc.vec.Vec T) (k : Usize) (bound : k.val < v.val.length) :
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice T) v k = ok v.val[k.val] := by
  rw [alloc.vec.Vec.index_slice_index]
  obtain ⟨x, run, rfl⟩ := Protocols.success (alloc.vec.Vec.index_usize_spec v k bound)
  exact run

theorem index_mut (v : alloc.vec.Vec T) (k : Usize) (bound : k.val < v.val.length) :
    alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice T) v k =
      ok (v.val[k.val], v.set k) := by
  rw [alloc.vec.Vec.index_mut_slice_index]
  obtain ⟨⟨x, back⟩, run, rfl, rfl⟩ := Protocols.success (alloc.vec.Vec.index_mut_usize_spec v k bound)
  exact run

theorem written (v : alloc.vec.Vec T) (k : Usize) (x : T) :
    (v.set k x).val = v.val.set k.val x := by
  simp [alloc.vec.Vec.set]

theorem read_word (v : alloc.vec.Vec U64) (k : Usize) (bound : k.val < v.val.length) :
    (v.val.map UScalar.val).getD k.val 0 = v.val[k.val].val := by
  rw [List.getD_eq_getElem _ _ (by simpa using bound), List.getElem_map]

theorem decrement (x : U64) (pos : 0 < x.val) :
    ∃ y, x - 1#u64 = ok y ∧ y.val = x.val - 1 := by
  have safe : (1#u64).val ≤ x.val := pos
  obtain ⟨y, run, val, _⟩ := Protocols.success (U64.sub_spec safe)
  exact ⟨y, run, val⟩

theorem mem_written (v : List T) (k : Nat) (x y : T) (mem : y ∈ v.set k x) :
    y = x ∨ y ∈ v := by
  induction v generalizing k with
  | nil => simp at mem
  | cons a v ih =>
    cases k with
    | zero =>
      simp at mem
      exact mem.imp_right (List.mem_cons_of_mem a)
    | succ k =>
      simp only [List.set_cons_succ, List.mem_cons] at mem
      rcases mem with rfl | tail
      · exact .inr List.mem_cons_self
      · exact (ih k tail).imp_right (List.mem_cons_of_mem a)

end WfqProof
