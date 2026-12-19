import Proof.Shortest.Network
import Proof.Shortest.NearLabels

namespace ShortestProof

open Aeneas Aeneas.Std Result alloc.vec RustShortest.topos.route.shortest ShortestSpec

variable {T : Type} {ops : Network T} {net : T} {g : Graph}

/-- Every vertex in the unscanned suffix must be separated from the target.
Only membership matters, so repeated endpoints of parallel links are harmless. -/
private theorem separate_scan (lib : Library ops net g) (t : Usize)
    (ns : Vec Usize) (i : Usize) (ht : t.val < g.size)
    (valid : ∀ v ∈ ns.val, v.val < g.size) :
    ∃ b, near_loop ops net t ns i = ok b ∧
      (b = true ↔ ∀ v ∈ ns.val.drop i.val, ¬ g.Edge t.val v.val) := by
  rw [near_loop.eq_def]
  simp only [UScalar.lt_equiv, Vec.len_val]
  by_cases hi : i.val < ns.length
  · have read : Vec.index (core.slice.index.SliceIndexUsizeSlice Usize) ns i =
        ok ns.val[i.val] := read_vec ns i hi
    obtain ⟨hit, link, edge⟩ := lib.linked ns.val[i.val] t (valid _ (List.getElem_mem _)) ht
    simp only [hi, ↓reduceIte, read, bind_ok, link]
    cases hit with
    | true =>
      refine ⟨false, rfl, iff_of_false Bool.false_ne_true ?_⟩
      intro separated
      rw [List.drop_eq_getElem_cons hi] at separated
      exact separated _ List.mem_cons_self (edge.mp rfl).symm
    | false =>
      obtain ⟨j, add, step⟩ := advance i ns.len (by rwa [Vec.len_val])
      obtain ⟨b, run, rest⟩ := separate_scan lib t ns j ht valid
      refine ⟨b, by simp only [Bool.false_eq_true, ↓reduceIte, add, bind_ok, run], ?_⟩
      rw [rest, step, List.drop_eq_getElem_cons hi, List.forall_mem_cons]
      exact (and_iff_right (fun h => Bool.false_ne_true (edge.mpr (Graph.Edge.symm h)))).symm
  · exact ⟨true, by simp [hi], by simp [List.drop_eq_nil_of_le (Nat.le_of_not_lt hi)]⟩
termination_by ns.length - i.val
decreasing_by omega

theorem near_refines (lib : Library ops net g) (s t hops : Usize)
    (hs : s.val < g.size) (ht : t.val < g.size) (short : hops.val ≤ 3) :
    ∃ b, near ops net s t hops = ok b ∧ (b = true → Minimum g s.val t.val hops.val) := by
  rw [near]
  split
  · subst hops
    exact ⟨_, rfl, fun _ => minimum_zero⟩
  split
  · exact ⟨false, rfl, by simp⟩
  rename_i positive different
  have ne : s.val ≠ t.val := mt (UScalar.eq_equiv s t).mpr different
  split
  · subst hops
    exact ⟨true, rfl, fun _ => minimum_one ne⟩
  rename_i longer
  obtain ⟨hit, link, edge⟩ := lib.linked s t hs ht
  rw [link, bind_ok]
  cases hit with
  | true => exact ⟨false, rfl, by simp⟩
  | false =>
    have apart : ¬ g.Edge s.val t.val := fun h => Bool.false_ne_true (edge.mpr h)
    simp only [Bool.false_eq_true, ↓reduceIte]
    split
    · subst hops
      exact ⟨true, rfl, fun _ => minimum_two ne apart⟩
    rename_i far
    have three : hops.val = 3 := by scalar_tac
    obtain ⟨ns, read, valid, covers⟩ := lib.neighbors s hs
    obtain ⟨b, run, separated⟩ := separate_scan lib t ns 0#usize ht valid
    refine ⟨b, by rw [read, bind_ok, run], ?_⟩
    intro accept
    rw [three]
    apply minimum_three ne apart
    intro v adj
    obtain ⟨x, mem, rfl⟩ := List.mem_map.mp (covers v adj)
    exact separated.mp accept x mem

/-- A lower bound of zero carries no endpoint information. The caller
obtains equality in that case from the actual walk. Completeness at three
hops additionally requires that the neighbor list contain no extra vertices. -/
theorem near_complete (lib : Library ops net g) (s t hops : Usize)
    (hs : s.val < g.size) (ht : t.val < g.size) (short : hops.val ≤ 3)
    (sound : ∀ ns, ops.neighbors net s = ok ns → ∀ v ∈ ns.val, g.Edge s.val v.val)
    (low : Minimum g s.val t.val hops.val) (zero : hops.val = 0 → s = t) :
    near ops net s t hops = ok true := by
  rw [near]
  split
  · subst hops
    simp [zero rfl]
  have different : s ≠ t := by
    rintro rfl
    have bound := low [s.val] (.single hs)
    simp at bound
    scalar_tac
  rw [ite_eq_right different]
  split
  · rfl
  obtain ⟨hit, link, edge⟩ := lib.linked s t hs ht
  have apart : hit ≠ true := by
    intro h
    have bound := low [s.val, t.val] (.step hs (edge.mp h) (.single ht))
    simp at bound
    scalar_tac
  rw [link, bind_ok, ite_eq_right apart]
  split
  · rfl
  have three : hops.val = 3 := by scalar_tac
  obtain ⟨ns, read, valid, _⟩ := lib.neighbors s hs
  obtain ⟨b, run, separated⟩ := separate_scan lib t ns 0#usize ht valid
  have accept : b = true := by
    apply separated.mpr
    intro v mem adj
    have bound := low [s.val, v.val, t.val]
      (.step hs (sound ns read v mem) (.step (valid v mem) adj.symm (.single ht)))
    simp [three] at bound
  rw [read, bind_ok, run, accept]

end ShortestProof
