import Proof.Shortest.Network

namespace ShortestProof

open Aeneas Aeneas.Std Result RustShortest.topos.route.shortest ShortestSpec

variable {T N : Type} {ops : Network T} {net : T} {g : Graph}
  {vertex : Vertex N} {idx : N → Nat}

private theorem first_vertex {s t v : Nat} {tail : List Nat}
    (path : Walk g s t (v :: tail)) : s = v ∧ s < g.size := by
  cases path <;> exact ⟨rfl, by assumption⟩

private theorem consecutive {u v t : Nat} {tail : List Nat} (valid : u < g.size) :
    Walk g u t (u :: v :: tail) ↔ g.Edge u v ∧ Walk g v t (v :: tail) := by
  constructor
  · intro path
    cases path with
    | step _ edge rest =>
      obtain ⟨rfl, _⟩ := first_vertex rest
      exact ⟨edge, rest⟩
  · exact fun ⟨edge, rest⟩ => .step valid edge rest

theorem zero_of_walk {s t : Nat} {path : List Nat} (walk : Walk g s t path)
    (zero : path.length - 1 = 0) : s = t := by
  cases walk with
  | single => rfl
  | step _ _ rest =>
    rw [List.length_cons, Nat.add_sub_cancel] at zero
    exact (rest.nonempty (List.length_eq_zero_iff.mp zero)).elim

/-- Each successful iteration prepends a checked edge to the walk from
the next vertex. The last vertex must be the requested target. -/
private theorem walk_suffix (lib : Library ops net g) (ids : Index vertex idx)
    (t : Usize) (path : Slice N) (size prior i : Usize)
    (count : size.val = g.size) (valid : prior.val < g.size) :
    ∃ b, walk_loop vertex ops net t path size prior i = ok b ∧
      (b = true ↔ Walk g prior.val t.val (prior.val :: (path.val.drop i.val).map idx)) := by
  rw [walk_loop.eq_def]
  simp only [UScalar.lt_equiv, Slice.len_val]
  by_cases hi : i.val < path.length
  · obtain ⟨v, read, value⟩ := ids.read path.val[i.val]
    simp only [hi, ↓reduceIte, read_slice _ _ hi, bind_ok, read]
    rw [List.drop_eq_getElem_cons hi, List.map_cons, ← value, consecutive valid]
    split
    · refine ⟨false, rfl, iff_of_false Bool.false_ne_true ?_⟩
      rintro ⟨_, rest⟩
      have h := (first_vertex rest).2
      rw [← count] at h
      scalar_tac
    have bound : v.val < g.size := by rw [← count]; scalar_tac
    obtain ⟨j, add, step⟩ := advance i path.len (by rwa [Slice.len_val])
    have query : ∃ hit, (if j = path.len then ops.linked net v prior
        else ops.linked net prior v) = ok hit ∧ (hit = true ↔ g.Edge prior.val v.val) := by
      split
      · obtain ⟨hit, link, edge⟩ := lib.linked v prior bound valid
        exact ⟨hit, link, edge.trans ⟨Graph.Edge.symm, Graph.Edge.symm⟩⟩
      · exact lib.linked prior v valid bound
    obtain ⟨hit, link, edge⟩ := query
    rw [add, bind_ok, link, bind_ok]
    cases hit with
    | false => exact ⟨false, rfl, by simp [← edge]⟩
    | true =>
      obtain ⟨b, run, rest⟩ := walk_suffix lib ids t path size v j count bound
      refine ⟨b, run, ?_⟩
      rw [← step, and_iff_right (edge.mp rfl)]
      exact rest
  · refine ⟨decide (prior = t), by simp [hi], ?_⟩
    rw [List.drop_eq_nil_of_le (Nat.le_of_not_lt hi), List.map_nil, decide_eq_true_eq]
    constructor
    · rintro rfl
      exact .single valid
    · exact fun h => (UScalar.eq_equiv _ _).mpr (zero_of_walk h rfl)
termination_by path.length - i.val
decreasing_by omega

theorem walk_refines (lib : Library ops net g) (ids : Index vertex idx)
    (s t : Usize) (path : Slice N) (hs : s.val < g.size) :
    ∃ b, walk vertex ops net s t path = ok b ∧
      (b = true ↔ Walk g s.val t.val (path.val.map idx)) := by
  by_cases empty : path.length = 0
  · refine ⟨false, by simp [walk, core.slice.Slice.is_empty, empty],
      iff_of_false Bool.false_ne_true ?_⟩
    intro h
    exact h.nonempty (by rw [List.length_eq_zero_iff.mp empty, List.map_nil])
  have head : (0#usize).val < path.length := Nat.pos_of_ne_zero empty
  obtain ⟨v, read, value⟩ := ids.read path.val[(0#usize).val]
  simp only [walk, core.slice.Slice.is_empty, empty, decide_false, Bool.false_eq_true,
    ↓reduceIte, bind_ok, read_slice _ _ head, read, bne_iff_ne, ne_eq]
  have front : path.val.drop (0#usize).val = path.val := rfl
  rw [← front, List.drop_eq_getElem_cons head, List.map_cons, ← value]
  split
  · rename_i different
    exact ⟨false, rfl, iff_of_false Bool.false_ne_true
      (fun h => different ((UScalar.eq_equiv _ _).mpr (first_vertex h).1.symm))⟩
  rename_i same
  obtain rfl := not_not.mp same
  obtain ⟨size, nodes, count⟩ := lib.nodes
  obtain ⟨b, run, rest⟩ := walk_suffix lib ids t path size v 1#usize count hs
  exact ⟨b, by rw [nodes, bind_ok, run], rest⟩

end ShortestProof
