import Proof.QueueOrder.Pfc
import Proof.QueueOrder.Mutation

namespace QueueOrderProof

open Aeneas Aeneas.Std Result
open RustQueueOrder.scalar RustQueueOrder.image

/-- A slot returned by the extracted search exists in the physical FIFO and
    is at the front of its own class. The extracted pop removes its key and
    preserves the correspondence for the next service or admission. -/
theorem pop_selected_tracks (q : PfcClassOrder) (p : PfcQueueState) (xs : List Entry)
    (tracks : Tracks q xs) (fits : xs.length ≤ Usize.max)
    (slot : Usize) (selected : q.first_unpaused_position p = ok (some slot)) :
    ∃ (i : Usize) (k : U64) (next : PfcClassOrder),
      xs[slot.val]? = some (i.val, k) ∧ q.pop i = ok (some k, next) ∧
      next.next_seq = q.next_seq ∧ Tracks next (xs.eraseIdx slot.val) ∧
      (Fresh q xs → Fresh next (xs.eraseIdx slot.val)) := by
  obtain ⟨chosen, run, index⟩ := first_by_scan_refines q p xs tracks fits
  rw [selected] at run
  have eq : chosen = some slot := by simpa using run.symm
  rw [eq, Option.map_some] at index
  obtain ⟨bound, allowed, earlier⟩ := List.findIdx?_eq_some_iff_getElem.mp index.symm
  have valid := tracks.valid xs[slot.val] (List.getElem_mem bound)
  let i := Usize.ofNat xs[slot.val].1 (Nat.le_trans (Nat.le_of_lt valid) (by decide))
  let k := xs[slot.val].2
  have first : ∀ x ∈ xs.take slot.val, x.1 ≠ i.val := by
    intro x mem same
    obtain ⟨j, hj, hx⟩ := List.mem_iff_getElem.mp mem
    rw [List.getElem_take] at hx
    rw [List.length_take] at hj
    apply earlier j (by omega)
    rw [hx, same]
    exact allowed
  have full : Tracks q (xs.take slot.val ++ (i.val, k) :: xs.drop (slot.val + 1)) := by
    have split := List.take_append_drop slot.val xs
    rw [List.drop_eq_getElem_cons bound] at split
    exact split.symm ▸ tracks
  obtain ⟨next, pop, seq, tracked⟩ := pop_tracks q i _ _ k full first
  refine ⟨i, k, next, List.getElem?_eq_getElem bound, pop, seq, ?_, ?_⟩
  · rwa [List.eraseIdx_eq_take_drop_succ]
  · intro fresh x mem
    rw [seq]
    exact fresh x ((List.eraseIdx_sublist xs slot.val).subset mem)

end QueueOrderProof
