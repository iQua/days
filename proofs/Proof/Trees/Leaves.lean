import Proof.Shortest.Decision

/-! The route proposal used to keep sparse stage lowering linear on stars.
Two distinct degree-one switches with the same neighbor have no tie, so
the shortcut preserves even the vertex sequence selected by search. -/

namespace TreeProof

open Aeneas Aeneas.Std Result alloc.vec RustShortest.topos.route.shortest
open ShortestSpec ShortestProof

variable {g : Graph}

/-- Every minimum-hop answer to the old request is the new proposal. -/
theorem leaf_route {s m t : Nat} (hs : s < g.size) (hm : m < g.size)
    (ht : t < g.size) (ne : s ≠ t)
    (left : ∀ x, g.Edge s x ↔ x = m) (right : ∀ x, g.Edge t x ↔ x = m) :
    Shortest g s t [s,m,t] ∧ ∀ result, Answer g s t result → result = some [s,m,t] := by
  have walk : Walk g s t [s,m,t] :=
    .step hs ((left m).mpr rfl)
      (.step hm (Or.symm ((right m).mpr rfl)) (.single ht))
  have mt : m ≠ t := by
    intro eq
    apply ne
    have edge := (left t).mpr eq.symm
    exact ((right s).mp (Or.symm edge)).trans eq
  have bound : ∀ path, Walk g s t path →
      2 ≤ path.length - 1 ∧ (path.length - 1 ≤ 2 → path = [s,m,t]) := by
    intro path h
    cases h with
    | single => contradiction
    | step _ link rest =>
      cases (left _).mp link
      cases rest with
      | single => contradiction
      | step _ _ rest =>
        cases rest with
        | single => simp
        | step _ _ more => cases more <;> simp
  refine ⟨⟨walk, fun path h => (bound path h).1⟩, ?_⟩
  rintro (_ | path) h
  · exact False.elim (h _ walk)
  · exact congrArg some ((bound path h.1).2 (h.2 _ walk))

/-- The common extracted publisher accepts the shortcut using just the
reader's exact source-neighbor list. Longer-route labels are irrelevant. -/
theorem leaf_accepted {T N : Type} {ops : Network T} {net : T}
    {vertex : Vertex N} {idx : N → Nat} (lib : Library ops net g) (ids : Index vertex idx)
    (s t : Usize) (m : Nat) (path : Vec N) (e w : Usize) (shape : Layout g e w)
    (hs : s.val < g.size) (hm : m < g.size) (ht : t.val < g.size) (ne : s.val ≠ t.val)
    (left : ∀ x, g.Edge s.val x ↔ x = m) (right : ∀ x, g.Edge t.val x ↔ x = m)
    (row : ∀ ns, ops.neighbors net s = ok ns → ∀ v ∈ ns.val, v.val = m)
    (proposal : path.val.map idx = [s.val,m,t.val]) :
    valid vertex ops net s t (some path) e w = ok true := by
  obtain ⟨b,h,_,complete⟩ := valid_refines lib ids s t (some path) e w shape
  rw [h, ← complete]
  simp only [decode, Option.map_some, proposal]
  obtain ⟨⟨walk,minimum⟩,_⟩ := leaf_route hs hm ht ne left right
  refine ⟨hs,ht,walk,?_⟩
  unfold Tight
  rw [ite_eq_left (by simp)]
  refine ⟨minimum, ?_⟩
  intro a ns eq lookup v mem
  cases UScalar.eq_of_val_eq eq
  exact (left _).mpr (row ns lookup v mem)

end TreeProof
