import Proof.Shortest.Decision

/-! The seven-switch chain from `tests/fixtures/shortest_chain.toml`. Both
directions take six hops and use the general certificate. -/

namespace ShortestWitness

open Aeneas Aeneas.Std Result alloc.vec RustShortest.topos.route.shortest ShortestSpec ShortestProof

private def switches : List Usize := [0#usize, 1#usize, 2#usize, 3#usize, 4#usize, 5#usize, 6#usize]
private def links := switches.zip switches.tail
def g : Graph := ⟨7, links.map fun p => (p.1.val, p.2.val)⟩

def forward : Vec Usize := Vec.from switches (by change 7 ≤ Usize.max; scalar_tac)
def backward : Vec Usize := Vec.from switches.reverse (by change 7 ≤ Usize.max; scalar_tac)

theorem forward_values : forward.val.map (·.val) = [0, 1, 2, 3, 4, 5, 6] := by
  rw [forward, Vec.from_val]
  rfl

theorem backward_values : backward.val.map (·.val) = [6, 5, 4, 3, 2, 1, 0] := by
  rw [backward, Vec.from_val]
  rfl

private instance (a b : Nat) : Decidable (g.Edge a b) := by unfold Graph.Edge; infer_instance

private def adjacent (a : Usize) : Vec Usize :=
  Vec.from (switches.filter fun b => decide (g.Edge a.val b.val))
    (Nat.le_trans (List.length_filter_le _ _) (by change 7 ≤ Usize.max; scalar_tac))

def vertex : Vertex Usize := ⟨fun v => ok v⟩

def ops : Network Unit where
  node_count _ := ok 7#usize
  edge_count _ := ok 6#usize
  edge _ i := ok (links[i.val]?.getD (0#usize, 0#usize))
  linked _ a b := ok (decide (g.Edge a.val b.val))
  neighbors _ a := ok (adjacent a)
  propose _ s _ _ := ok (if s.val = 0 then forward else backward)

theorem ids : Index vertex (fun v => v.val) := ⟨fun v => ⟨v, rfl, rfl⟩⟩

theorem lib : Library ops () g where
  nodes := ⟨7#usize, rfl, rfl⟩
  links := ⟨6#usize, rfl, rfl⟩
  edge i hi := by
    have bound : i.val < links.length := by simpa only [g, List.length_map] using hi
    have endpoints : ∀ p ∈ links, p.1.val < g.size ∧ p.2.val < g.size := by decide
    refine ⟨links[i.val].1, links[i.val].2, ?_, ?_, endpoints _ (List.getElem_mem bound)⟩
    · simp only [ops, List.getElem?_eq_getElem bound]
      rfl
    · rw [g, List.getElem?_map, List.getElem?_eq_getElem bound]
      rfl
  linked _ _ _ _ := ⟨_, rfl, decide_eq_true_iff⟩
  neighbors a _ := by
    refine ⟨adjacent a, rfl, ?_, ?_⟩
    · intro u mem
      rw [adjacent, Vec.from_val] at mem
      have bounded : ∀ x ∈ switches, x.val < g.size := by decide
      exact bounded _ (List.mem_filter.mp mem).1
    · intro v edge
      have bounds : ∀ e ∈ g.links, e.1 < 7 ∧ e.2 < 7 := by decide
      have hv : v < 7 := edge.elim (fun h => (bounds _ h).2) (fun h => (bounds _ h).1)
      have listed : v ∈ switches.map (·.val) := by
        change v ∈ [0, 1, 2, 3, 4, 5, 6]
        simp
        omega
      obtain ⟨x, mem, rfl⟩ := List.mem_map.mp listed
      rw [adjacent, Vec.from_val]
      exact List.mem_map.mpr ⟨x, List.mem_filter.mpr ⟨mem, decide_eq_true edge⟩, rfl⟩
  propose _ _ _ _ _ := ⟨_, rfl⟩

private theorem hop {a b t : Nat} {rest : List Nat} (here : a < g.size) (edge : g.Edge a b)
    (tail : Walk g b t (b :: rest)) : Walk g a t (a :: b :: rest) := .step here edge tail

private theorem certificate {s t : Nat} {f : Nat → Nat} (start : f s = 0) (finish : f t = 6)
    (edges : ∀ e ∈ g.links, f e.2 ≤ f e.1 + 1 ∧ f e.1 ≤ f e.2 + 1) :
    Labels g s t 6 1 f :=
  ⟨start, finish, fun _ _ h => h.elim (fun h => (edges _ h).1) (fun h => (edges _ h).2)⟩

theorem forward_ready :
    Ready ops () g 0 6 (decode (fun v : Usize => v.val) (some forward)) := by
  rw [decode, Option.map_some, forward_values]
  refine ⟨by decide, by decide, ?_, ?_⟩
  · repeat' refine hop (by decide) (by decide) ?_
    exact .single (by decide)
  · change Proposed ops () g 0 6 6 1
    intro a d k ha _ _
    refine ⟨forward, by simp [ops, ha], ?_, ?_⟩
    · rw [forward, Vec.from_val]
      rfl
    · unfold labelAt
      simp only [Vec.deref, Slice.from_val, forward, Vec.from_val]
      exact certificate rfl rfl (by decide)

theorem backward_ready :
    Ready ops () g 6 0 (decode (fun v : Usize => v.val) (some backward)) := by
  rw [decode, Option.map_some, backward_values]
  refine ⟨by decide, by decide, ?_, ?_⟩
  · repeat' refine hop (by decide) (by decide) ?_
    exact .single (by decide)
  · change Proposed ops () g 6 0 6 1
    intro a d k ha _ _
    refine ⟨backward, by simp [ops, ha], ?_, ?_⟩
    · rw [backward, Vec.from_val]
      rfl
    · unfold labelAt
      simp only [Vec.deref, Slice.from_val, backward, Vec.from_val]
      exact certificate rfl rfl (by decide)

end ShortestWitness
