import Proof.Dispatch.PathTransmission

/-! # An incoming packet still has the same predecessor

An arrival may be at the terminal, which is not an egress of the
decoded path. The distinctness of the course of the run rules out a
second occurrence as a source. -/

namespace DispatchProof.Trip

open Aeneas Aeneas.Std Result RustTime DaysExecutor DispatchSpec EventProof
open Model Completion SwitchArm Route HostArm SprayProof

private theorem append_take {α : Type} {xs ys : List α} {k : Nat}
    (agree : xs.take k = ys.take k) (tail : List α) :
    (xs ++ tail).take k = (ys ++ tail).take k := by
  have sizes := congrArg List.length agree
  simp only [List.length_take] at sizes
  rw [List.take_append, List.take_append, agree, show k - xs.length = k - ys.length by omega]

private theorem past_target {xs ys front back : List Nat} {node origin last : Nat}
    (h : xs.take (xs.idxOf node + 1) = ys.take (xs.idxOf node + 1)) (one : xs.Nodup)
    (distinct : (ys ++ [last]).Nodup)
    (sent : xs ++ [last] = front ++ origin :: node :: back) : front.length + 1 ≤ xs.idxOf node := by
  have at' : (xs ++ [last])[front.length+1]? = some node := by
    rw [sent, List.getElem?_append_right (by omega)]
    simp
  by_cases early : front.length + 1 < xs.length
  · rw [List.getElem?_append_left early] at at'
    exact (index_at one at').symm.le
  · rw [List.getElem?_append_right (by omega)] at at'
    obtain ⟨low, same⟩ := List.getElem?_eq_some_iff.mp at'
    simp only [List.length_singleton] at low
    have eq : front.length + 1 - xs.length = 0 := by omega
    rw [eq] at at'
    have end' : last = node := Option.some.inj at'
    subst end'
    have absent : last ∉ xs := by
      intro mem
      have found : last ∈ xs.take (xs.idxOf last + 1) := by
        have inside := List.idxOf_lt_length_of_mem mem
        apply List.mem_of_getElem? (i := xs.idxOf last)
        rw [List.getElem?_take_of_lt (Nat.lt_succ_self _), List.getElem?_eq_getElem inside, List.getElem_idxOf]
      rw [h] at found
      exact (List.nodup_append.mp distinct).2.2 last (List.mem_of_mem_take found) last List.mem_cons_self rfl
    rw [List.idxOf_eq_length absent]
    omega

theorem Common.cross {net : Network} {x y : Path} {node origin terminal : event.NodeId}
    (h : Common net (.incoming node.val) x y) (distinct : (sources net y ++ [terminal.val]).Nodup)
    (sent : ∃ front back, lps net.links.deref (decodedLinks x) terminal = front ++ origin :: node :: back) :
    ∃ front back, lps net.links.deref (decodedLinks y) terminal = front ++ origin :: node :: back := by
  obtain ⟨front, back, sent⟩ := sent
  have sent' := congrArg (List.map UScalar.val) sent
  change ((decodedLinks x).map (sourceOf net.links.deref) ++ [terminal]).map _ = _ at sent'
  simp only [List.map_append, List.map_cons, List.map_nil, List.map_map, Function.comp_def] at sent'
  have through := past_target (node := node.val) h.same.targets h.left.distinct distinct sent'
  rw [List.length_map] at through
  have eq := append_take h.same.targets [terminal.val]
  have prefix' : (lps net.links.deref (decodedLinks x) terminal).take (front.length + 2) =
      (lps net.links.deref (decodedLinks y) terminal).take (front.length + 2) := by
    refine (List.map_injective_iff (f := fun n : U64 => n.val)).mpr (fun _ _ => UScalar.eq_of_val_eq) ?_
    have short := congrArg (List.take (front.length + 2)) eq
    have le : front.length + 2 ≤ span net x (.incoming node.val) + 1 := Nat.succ_le_succ through
    simp only [List.take_take, Nat.min_eq_left le] at short
    simpa only [lps, sources, List.map_take, List.map_append, List.map_map, List.map_cons, List.map_nil, Function.comp_def] using short
  rw [sent, List.take_append] at prefix'
  simp only [show front.length + 2 - front.length = 2 by omega,
    List.take_of_length_le (show front.length ≤ front.length + 2 by omega)] at prefix'
  refine ⟨front, (lps net.links.deref (decodedLinks y) terminal).drop (front.length + 2), ?_⟩
  conv_lhs => rw [← List.take_append_drop (front.length + 2) (lps net.links.deref (decodedLinks y) terminal), ← prefix']
  simp

end DispatchProof.Trip
