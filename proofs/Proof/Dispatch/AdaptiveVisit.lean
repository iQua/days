import Proof.Adaptive.Refine

/-! # The only places where a decoded route can still branch

The rank at a saved cut can have any legal low digit. In particular
the argument here does not require monotone ranks or an injection log. -/

namespace DispatchProof.AdaptiveArm

open Aeneas Aeneas.Std Result RustTime AdaptiveProof
open SprayProof (ft_tree_width ft_tree_leaves decodedLinks)

variable {f : spray.SprayFabric} {ep : EndsOf} {e : Ends} {s p r : U32} {xs : List Nat}

private theorem down (shape : Shape f) (tree : f.kind = .FatTree)
    (many : 1 < (candidates f s e.last).length) {g : Nat} (small : g < f.param_b.val)
    (here : s.val = f.param_a.val + e.last.val / f.param_b.val * f.param_b.val + g) : False := by
  have high : ¬s.val < f.param_a.val := by omega
  have tier := ((branch shape many).1.resolve_left high).2
  have pod : (s.val - f.param_a.val) / f.param_b.val = e.last.val / f.param_b.val := by
    rw [here, Nat.add_assoc, Nat.add_sub_cancel_left, Nat.add_comm,
      Nat.add_mul_div_right _ _ shape.width, Nat.div_eq_of_lt small, Nat.zero_add]
  simp only [candidates, model, tree, SprayProof.fabricOf, AdaptiveSpec.nextHops, ft_tree_leaves,
    ← shape.tree tree, FatTreeSpec.Tree.pod, ft_tree_width, high, tier, pod, ↓reduceIte] at many
  split at many <;> simp at many

theorem branch_position (hw : Wiring f ep) (ha : Ends.attached e f)
    (path : routeAt f e r = some xs) (visited : s.val ∈ xs)
    (many : 1 < (candidates f s e.last).length) :
    (s = e.first ∧ ∃ rest, xs = e.first.val :: rest) ∨
    (f.kind = .FatTree ∧ e.first.val / f.param_b.val ≠ e.last.val / f.param_b.val ∧
      r.val / f.param_b.val < f.param_b.val ∧
      s.val = f.param_a.val + e.first.val / f.param_b.val * f.param_b.val + r.val / f.param_b.val ∧
      ∃ rest, xs = e.first.val :: s.val :: rest) := by
  have ne : s.val ≠ e.last.val := by
    intro same
    unfold candidates at many
    rw [same] at many
    cases k : model f <;> simp [k, AdaptiveSpec.nextHops] at many
  have bounds := (branch hw.shape many).1
  obtain ⟨hs, hd⟩ := Ends.bounds hw ha
  cases k : f.kind with
  | Rail =>
    have low : s.val < f.param_a.val := bounds.resolve_right (fun h => by cases k.symm.trans h.1)
    simp only [routeAt, model, k, SprayProof.fabricOf, SpraySpec.Fabric.switchPath,
      hs, hd, and_self, ↓reduceIte] at path
    left
    split at path <;> split at path <;> cases path
    · exact ⟨UScalar.eq_of_val_eq (List.mem_singleton.mp visited), _, rfl⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at visited
      exact ⟨UScalar.eq_of_val_eq (by omega), _, rfl⟩
  | FatTree =>
    have upper : s.val < 2 * f.param_a.val := by rcases bounds with lt | ⟨_, lt⟩ <;> omega
    simp only [routeAt, model, k, SprayProof.fabricOf, SpraySpec.Fabric.switchPath,
      FatTreeSpec.Tree.pod, FatTreeSpec.Tree.agg, FatTreeSpec.Tree.core, ft_tree_leaves,
      ft_tree_width, ← hw.shape.tree k, hs, hd, and_self, ↓reduceIte] at path
    split at path
    · split at path <;> cases path
      exact .inl ⟨UScalar.eq_of_val_eq (List.mem_singleton.mp visited), _, rfl⟩
    split at path
    · rename_i single
      split at path <;> cases path
      rename_i small
      simp only [List.mem_cons, List.not_mem_nil, or_false] at visited
      rcases visited with eq | atAgg | eq
      · exact .inl ⟨UScalar.eq_of_val_eq eq, _, rfl⟩
      · rw [single] at atAgg
        exact (down hw.shape k many small atAgg).elim
      · exact (ne eq).elim
    · rename_i cross
      split at path <;> cases path
      rename_i small
      have hg := (Nat.div_lt_iff_lt_mul hw.shape.width).mpr small
      simp only [List.mem_cons, List.not_mem_nil, or_false] at visited
      rcases visited with eq | atAgg | atCore | atDown | eq
      · exact .inl ⟨UScalar.eq_of_val_eq eq, _, rfl⟩
      · exact .inr ⟨rfl, cross, hg, atAgg, _, by rw [atAgg]⟩
      · omega
      · exact (down hw.shape k many hg atDown).elim
      · exact (ne eq).elim

theorem visit (hw : Wiring f ep) (ha : Ends.attached e f)
    (path : routeAt f e r = some xs) (visited : s.val ∈ xs)
    (many : 1 < (candidates f s e.last).length) (mem : p.val ∈ candidates f s e.last) :
    ∃ r' hop, adaptive.refine f s e.last r p = ok r' ∧ Prefix f e s r p r' hop := by
  rcases branch_position hw ha path visited many with ⟨rfl, _, rfl⟩ | ⟨tree, cross, hg, here, _, rfl⟩
  · have diff : e.first ≠ e.last := by
      intro eq
      unfold candidates at many
      rw [eq] at many
      cases k : model f <;> simp [k, AdaptiveSpec.nextHops] at many
    obtain ⟨_, run, prefix', _⟩ := at_leaf hw ha diff many mem path
    exact ⟨_, _, run, prefix'⟩
  · obtain ⟨_, run, prefix', _⟩ := at_aggregation hw ha tree cross hg here rfl many mem path
    exact ⟨_, _, run, prefix'⟩

end DispatchProof.AdaptiveArm
