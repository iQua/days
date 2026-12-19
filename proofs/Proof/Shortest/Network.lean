import Proof.Shortest.Bounds
import Proof.Shortest.Funs
import Proof.Words

namespace ShortestProof

open Aeneas Aeneas.Std Result alloc.vec RustShortest.topos.route.shortest ShortestSpec

/-- A switch's graph index, independent of its weight. -/
structure Index {N : Type} (vertex : Vertex N) (idx : N → Nat) : Prop where
  read : ∀ v, ∃ i, vertex.id v = ok i ∧ i.val = idx v

/-- All reads describe the same undirected graph. A search or label producer
may be wrong. No bounds, accuracy or order are assumed for its proposal. -/
structure Library {T : Type} (ops : Network T) (net : T) (g : Graph) : Prop where
  nodes : ∃ n, ops.node_count net = ok n ∧ n.val = g.size
  links : ∃ n, ops.edge_count net = ok n ∧ n.val = g.links.length
  edge : ∀ i : Usize, i.val < g.links.length →
    ∃ a b, ops.edge net i = ok (a, b) ∧ g.links[i.val]? = some (a.val, b.val) ∧
      a.val < g.size ∧ b.val < g.size
  linked : ∀ a b : Usize, a.val < g.size → b.val < g.size →
    ∃ x, ops.linked net a b = ok x ∧ (x = true ↔ g.Edge a.val b.val)
  neighbors : ∀ s : Usize, s.val < g.size →
    ∃ ns, ops.neighbors net s = ok ns ∧
      (∀ v ∈ ns.val, v.val < g.size) ∧ (∀ v, g.Edge s.val v → v ∈ ns.val.map (·.val))
  propose : ∀ s goal step : Usize, s.val < g.size → step.val ≤ 1 →
    ∃ labels, ops.propose net s goal step = ok labels

theorem read_slice {N : Type} (v : Slice N) (i : Usize) (h : i.val < v.val.length) :
    Slice.index_usize v i = ok v.val[i.val] := by
  obtain ⟨_, run, rfl⟩ := Protocols.success (Slice.index_usize_spec v i h)
  exact run

theorem read_vec {N : Type} (v : Vec N) (i : Usize) (h : i.val < v.val.length) :
    v.index_usize i = ok v.val[i.val] := by
  obtain ⟨_, run, rfl⟩ := Protocols.success (Vec.index_usize_spec v i h)
  exact run

theorem advance (i n : Usize) (h : i.val < n.val) :
    ∃ j, i + 1#usize = ok j ∧ j.val = i.val + 1 :=
  Protocols.success (Usize.add_spec (x := i) (y := 1#usize) (by scalar_tac))

end ShortestProof
