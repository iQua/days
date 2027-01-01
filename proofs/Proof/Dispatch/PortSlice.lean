import Proof.Dispatch.PortSplice

/-! # Reassembling a port after a change in the middle of a list

Both admission and service preserve the waiting views strictly before
and after the port they operate on. The port itself may gain or lose a
packet. The lemma only needs the new length at that port. -/

namespace DispatchProof.Model.PortRow

open DaysExecutor DispatchSpec

variable {α : Type} {ps : List PortRow} {i j : Nat} {p q w : PortRow}

theorem outside {l r : List PortRow} (found : (l ++ p :: r)[j]? = some w)
    (ne : l.length ≠ j) : w ∈ l ∨ w ∈ r := by
  rcases Nat.lt_or_gt_of_ne ne with later | earlier
  · rw [List.getElem?_append_right later.le] at found
    obtain ⟨k, h⟩ : ∃ k, j - l.length = k + 1 := ⟨j - l.length - 1, by omega⟩
    rw [h, List.getElem?_cons_succ] at found
    exact .inr (List.mem_of_getElem? found)
  · rw [List.getElem?_append_left earlier] at found
    exact .inl (List.mem_of_getElem? found)

theorem views (found : ps[i]? = some p) (f g : Nat → α) (middle : List α)
    (size : q.queue.length = middle.length)
    (whole : ((waiting (ps.set i q)).map g) =
      (waiting (ps.take i)).map f ++ (middle ++ (waiting (ps.drop (i+1))).map f)) :
    q.queue.map g = middle ∧
      ∀ j, i ≠ j → ∀ w, ps[j]? = some w → w.queue.map g = w.queue.map f := by
  obtain ⟨l, r, n, split, write⟩ := focus found
  rw [write, split, ← n, List.take_left, ← List.drop_drop, List.drop_left, List.drop_succ_cons, List.drop_zero] at whole
  simp only [waiting_eq, List.flatMap_append, List.flatMap_cons, List.map_append] at whole
  obtain ⟨left, tail⟩ := List.append_inj whole (by simp)
  obtain ⟨here, right⟩ := List.append_inj tail (by rw [List.length_map, size])
  refine ⟨here, ?_⟩
  intro j ne w at'
  rw [split] at at'
  apply List.map_congr_left
  intro x inQ
  rcases outside at' (by rw [n]; exact ne) with prior | later
  · exact List.map_inj_left.mp left x (List.mem_flatMap.mpr ⟨_, prior, inQ⟩)
  · exact List.map_inj_left.mp right x (List.mem_flatMap.mpr ⟨_, later, inQ⟩)

theorem length_before (found : ps[i]? = some p) :
    offset ps i + p.queue.length ≤ (waiting ps).length := by
  obtain ⟨l, r, n, split, _⟩ := focus found
  rw [offset, split, ← n, List.take_left]
  simp only [waiting_eq, List.flatMap_append, List.flatMap_cons, List.length_append]
  omega

theorem around (found : ps[i]? = some p) :
    waiting ps = waiting (ps.take i) ++ (p.queue ++ waiting (ps.drop (i+1))) := by
  obtain ⟨l, r, n, split, _⟩ := focus found
  rw [split, ← n, List.take_left, ← List.drop_drop, List.drop_left, List.drop_succ_cons, List.drop_zero]
  simp only [waiting_eq, List.flatMap_append, List.flatMap_cons]

end DispatchProof.Model.PortRow
