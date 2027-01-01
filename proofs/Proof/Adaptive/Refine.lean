import Proof.Adaptive.Decode

/-! # Rank digits are fixed from left to right -/

namespace AdaptiveProof

open Aeneas Aeneas.Std Result Protocols RustTime
open SprayProof (ft_tree_width ft_tree_leaves mul_add_lt_mul)

private theorem square_bound {f : spray.SprayFabric} (shape : Shape f) (tree : f.kind = .FatTree) :
    f.param_b.val * f.param_b.val ≤ U32.max := by
  have ha := shape.tree tree
  rw [Nat.mul_assoc] at ha
  have : f.param_a.val ≤ U32.max := by scalar_tac
  omega

private theorem two_digits {f ep e} {r : U32} {g c : Nat} (hw : Wiring f ep) (ha : Ends.attached e f)
    (tree : f.kind = .FatTree)
    (cross : e.first.val / f.param_b.val ≠ e.last.val / f.param_b.val)
    (hg : g < f.param_b.val) (hc : c < f.param_b.val) (rank : r.val = g * f.param_b.val + c) :
    ∃ rest, routeAt f e r = some (e.first.val ::
      (f.param_a.val + e.first.val / f.param_b.val * f.param_b.val + g) ::
      (2 * f.param_a.val + g * f.param_b.val + c) :: rest) := by
  have pos := hw.shape.width
  obtain ⟨hs, hd⟩ := Ends.bounds hw ha
  have different : e.first.val ≠ e.last.val := fun eq => cross (by rw [eq])
  have small := mul_add_lt_mul hg hc
  have div : r.val / f.param_b.val = g := by
    rw [rank, Nat.add_comm, Nat.add_mul_div_right _ _ pos, Nat.div_eq_of_lt hc, Nat.zero_add]
  have rem : r.val % f.param_b.val = c := by
    rw [rank, Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hc]
  have fit : r.val < f.param_b.val * f.param_b.val := rank ▸ small
  simp only [routeAt, model, tree, SprayProof.fabricOf, SpraySpec.Fabric.switchPath,
    FatTreeSpec.Tree.pod, FatTreeSpec.Tree.agg, FatTreeSpec.Tree.core, ft_tree_leaves,
    ft_tree_width, ← hw.shape.tree tree, hs, hd, different, cross, fit, div, rem, and_self, ↓reduceIte]
  exact ⟨_, rfl⟩

private theorem one_digit {f ep e} (hw : Wiring f ep) (ha : Ends.attached e f)
    (different : e.first ≠ e.last)
    (single : f.kind = .FatTree → e.first.val / f.param_b.val = e.last.val / f.param_b.val)
    (r : U32) (hr : r.val < f.param_b.val) :
    routeAt f e r = some [e.first.val, base f e.first + r.val, e.last.val] := by
  obtain ⟨hs, hd⟩ := Ends.bounds hw ha
  have ne : e.first.val ≠ e.last.val := fun h => different (UScalar.eq_of_val_eq h)
  cases hk : f.kind with
  | Rail =>
    simp only [routeAt, model, hk, SprayProof.fabricOf, SpraySpec.Fabric.switchPath,
      hs, hd, hr, ne, base, and_self, ↓reduceIte]
  | FatTree =>
    simp only [routeAt, model, hk, SprayProof.fabricOf, SpraySpec.Fabric.switchPath,
      FatTreeSpec.Tree.pod, FatTreeSpec.Tree.agg, ft_tree_leaves, ft_tree_width,
      ← hw.shape.tree hk, hs, hd, ne, hr, single hk, base, and_self, ↓reduceIte]

theorem at_leaf {f ep e xs} {p rank : U32} (hw : Wiring f ep) (ha : Ends.attached e f)
    (different : e.first ≠ e.last) (many : 1 < (candidates f e.first e.last).length)
    (mem : p.val ∈ candidates f e.first e.last)
    (before : routeAt f e rank = some (e.first.val :: xs)) :
    ∃ r, adaptive.refine f e.first e.last rank p = ok r ∧ Prefix f e e.first rank p r 1 ∧
      (f.kind = .FatTree → e.first.val / f.param_b.val ≠ e.last.val / f.param_b.val →
        Pending f e p r 2) := by
  obtain ⟨i, read, small, vp, _⟩ := position hw.shape many mem
  have pos := hw.shape.width
  have low := (Ends.bounds hw ha).1
  have notHigh : ¬ e.first >= f.param_a := by scalar_tac
  obtain ⟨a, divA, va⟩ := success (U32.div_spec e.first (y := f.param_b) (by omega))
  obtain ⟨b, divB, vb⟩ := success (U32.div_spec e.last (y := f.param_b) (by omega))
  by_cases single : f.kind = .FatTree → e.first.val / f.param_b.val = e.last.val / f.param_b.val
  · refine ⟨i, ?_, ?_, ?_⟩
    · cases hk : f.kind with
      | Rail => simp only [adaptive.refine, read, bind_ok, notHigh, hk, ↓reduceIte, Bool.false_eq_true]
      | FatTree =>
        have eq : a = b := UScalar.eq_of_val_eq (by rw [va, vb, single hk])
        simp [adaptive.refine, read, bind_ok, notHigh, hk, divA, divB, eq]
    · have after := one_digit hw ha different single i small
      rw [← vp] at after
      exact .leaf before after
    · exact fun tree cross => False.elim (cross (single tree))
  push Not at single
  obtain ⟨tree, cross⟩ := single
  have bound := square_bound hw.shape tree
  have digit := mul_add_lt_mul small pos
  obtain ⟨r, mul, vr⟩ := success (U32.mul_spec (x := i) (y := f.param_b) (by omega))
  have port : p.val = f.param_a.val + e.first.val / f.param_b.val * f.param_b.val + i.val := by
    simpa only [base, tree, low, ↓reduceIte] using vp
  refine ⟨r, ?_, ?_, ?_⟩
  · simp [adaptive.refine, read, bind_ok, notHigh, tree, divA, divB, va, vb, cross, mul]
  · obtain ⟨_, after⟩ := two_digits (r := r) hw ha tree cross small pos (by simpa using vr)
    rw [← port] at after
    exact .leaf before after
  · exact fun _ _ => .aggregation p r i.val tree cross small port vr


theorem at_aggregation {f ep e xs} {s p r : U32} {g : Nat}
    (hw : Wiring f ep) (ha : Ends.attached e f)
    (tree : f.kind = .FatTree) (cross : e.first.val / f.param_b.val ≠ e.last.val / f.param_b.val)
    (hg : g < f.param_b.val) (here : s.val = f.param_a.val + e.first.val / f.param_b.val * f.param_b.val + g)
    (digitAt : r.val / f.param_b.val = g) (many : 1 < (candidates f s e.last).length)
    (mem : p.val ∈ candidates f s e.last)
    (before : routeAt f e r = some (e.first.val :: s.val :: xs)) :
    ∃ r', adaptive.refine f s e.last r p = ok r' ∧ Prefix f e s r p r' 2 ∧
      g * f.param_b.val ≤ r'.val := by
  obtain ⟨i, read, small, vp, _⟩ := position hw.shape many mem
  have pos := hw.shape.width
  have high : f.param_a.val ≤ s.val := by omega
  have offset : (s.val - f.param_a.val) % f.param_b.val = g := by
    rw [here, Nat.add_assoc, Nat.add_sub_cancel_left, Nat.add_comm, Nat.add_mul_mod_self_right,
      Nat.mod_eq_of_lt hg]
  have port : p.val = 2 * f.param_a.val + g * f.param_b.val + i.val := by
    simpa only [base, tree, Nat.not_lt.mpr high, ↓reduceIte, offset] using vp
  have bound := square_bound hw.shape tree
  have digit := mul_add_lt_mul hg small
  obtain ⟨first, div, vf⟩ := success (U32.div_spec r (y := f.param_b) (by omega))
  rw [digitAt] at vf
  obtain ⟨baseRank, mul, vm⟩ := success
    (U32.mul_spec (x := first) (y := f.param_b) (by rw [vf]; omega))
  rw [vf] at vm
  obtain ⟨r', add, vr⟩ := success (U32.add_spec (x := baseRank) (y := i) (by omega))
  rw [vm] at vr
  refine ⟨r', ?_, ?_, by omega⟩
  · have tier : s >= f.param_a := high
    simp only [adaptive.refine, read, bind_ok, tier, ↓reduceIte, div, mul, add]
  · obtain ⟨_, after⟩ := two_digits hw ha tree cross hg small vr
    rw [← here] at after
    rw [← port] at after
    exact .agg before after

theorem refine_refines : RefineClaim := by
  intro f ep e s r hop p hw ha pending many mem
  have pos := hw.shape.width
  cases pending with
  | leaf different =>
    have start : ∃ xs, routeAt f e 0#u32 = some (e.first.val :: xs) := by
      by_cases single : f.kind = .FatTree → e.first.val / f.param_b.val = e.last.val / f.param_b.val
      · exact ⟨_, one_digit hw ha different single 0#u32 pos⟩
      push Not at single
      obtain ⟨tree, cross⟩ := single
      obtain ⟨_, before⟩ := two_digits (r := 0#u32) hw ha tree cross pos pos (by simp)
      exact ⟨_, before⟩
    obtain ⟨_, first⟩ := start
    obtain ⟨_, run, paths, next⟩ := at_leaf hw ha different many mem first
    exact ⟨_, refined_of_prefix hw ha many mem run (Nat.zero_le _) paths (fun _ => next)⟩
  | aggregation s r g tree cross hg here prior =>
    obtain ⟨_, before⟩ := two_digits (r := r) hw ha tree cross hg pos (by simpa using prior)
    rw [← here] at before
    have digitAt : r.val / f.param_b.val = g := by rw [prior, Nat.mul_div_cancel _ pos]
    obtain ⟨_, run, paths, vr⟩ := at_aggregation hw ha tree cross hg here digitAt many mem before
    exact ⟨_, refined_of_prefix hw ha many mem run (by omega) paths (by simp)⟩

end AdaptiveProof
