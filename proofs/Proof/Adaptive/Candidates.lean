import Proof.Adaptive.Invariant
import Proof.Spray.Path

/-! # A compact interval enumerates exactly the shortest next hops -/

namespace AdaptiveProof

open Aeneas Aeneas.Std Result Protocols RustTime

def model (f : spray.SprayFabric) : SpraySpec.Fabric :=
  SprayProof.fabricOf f.kind f.param_a.val f.param_b.val

def nodes (f : spray.SprayFabric) : Nat :=
  match f.kind with
  | .FatTree => 2 * f.param_a.val + f.param_b.val * f.param_b.val
  | .Rail => f.param_a.val + f.param_b.val

/-- The dimensions established by canonical fabric admission. Every switch
number must fit in one port word, including those in the last core row. -/
structure Shape (f : spray.SprayFabric) : Prop where
  leaves : 0 < f.param_a.val
  width : 0 < f.param_b.val
  tree : f.kind = .FatTree → f.param_a.val = 2 * f.param_b.val * f.param_b.val
  bound : nodes f ≤ 2 ^ 32

theorem leaves_model {f : spray.SprayFabric} (shape : Shape f) :
    leaves (model f) = f.param_a.val := by
  cases hk : f.kind with
  | Rail => simp only [model, hk, SprayProof.fabricOf, leaves]
  | FatTree =>
    simp only [model, hk, SprayProof.fabricOf, leaves, SprayProof.ft_tree_leaves, shape.tree hk]

def expand (h : adaptive.NextHops) : List Nat :=
  (List.range h.count.val).map (h.first.val + ·)

theorem length_expand (h : adaptive.NextHops) : (expand h).length = h.count.val := by
  simp [expand]

/-- Even before admission, the size calculation fits a 64-bit word.
At the largest two 32-bit inputs, `2*a + b*b` is exactly `2^64 - 1`. -/
theorem switch_valid_refines (f : spray.SprayFabric) (s : U32) :
    adaptive.switch_valid f s = ok (decide (0 < f.param_a.val ∧ 0 < f.param_b.val ∧
      nodes f ≤ 2 ^ 32 ∧ s.val < nodes f)) := by
  let a := UScalar.cast .U64 f.param_a
  let b := UScalar.cast .U64 f.param_b
  have va : a.val = f.param_a.val := SprayProof.u32_to_u64_val _
  have vb : b.val = f.param_b.val := SprayProof.u32_to_u64_val _
  have ha : a.val ≤ 4294967295 := by scalar_tac
  have hb : b.val ≤ 4294967295 := by scalar_tac
  unfold adaptive.switch_valid nodes
  cases hk : f.kind with
  | Rail =>
    obtain ⟨sum, add, vs⟩ := success (U64.add_spec (x := a) (y := b) (by scalar_tac))
    rw [va, vb] at vs
    dsimp only [a, b] at add
    simp [lift, add, gt_iff_lt, UScalar.lt_equiv, UScalar.le_equiv, vs]
    (repeat' split) <;> simp_all
  | FatTree =>
    have sq := Nat.mul_le_mul hb hb
    obtain ⟨twice, dbl, vd⟩ := success (U64.mul_spec (x := 2#u64) (y := a) (by scalar_tac))
    obtain ⟨square, mul, vm⟩ := success (U64.mul_spec (x := b) (y := b) (by scalar_tac))
    simp at vd
    obtain ⟨sum, add, vs⟩ := success (U64.add_spec (x := twice) (y := square) (by scalar_tac))
    rw [vd, vm, va, vb] at vs
    dsimp only [a, b] at dbl mul
    simp [lift, dbl, mul, add, gt_iff_lt, UScalar.lt_equiv, UScalar.le_equiv, vs]
    (repeat' split) <;> simp_all

theorem valid_on_shape {f : spray.SprayFabric} (shape : Shape f) (s : U32) :
    adaptive.switch_valid f s = ok (decide (s.val < nodes f)) := by
  simp only [switch_valid_refines, shape.leaves, shape.width, shape.bound, true_and]

private theorem row_start (base row width : U32) (hw : 0 < width.val)
    (bound : base.val + (row.val + 1) * width.val ≤ 2 ^ 32) :
    ∃ offset first, row * width = ok offset ∧ base + offset = ok first ∧
      first.val = base.val + row.val * width.val ∧ first.val + width.val ≤ 2 ^ 32 := by
  rw [Nat.add_mul, Nat.one_mul] at bound
  obtain ⟨offset, mul, vm⟩ := success (U32.mul_spec (x := row) (y := width) (by scalar_tac))
  obtain ⟨first, add, va⟩ := success (U32.add_spec (x := base) (y := offset) (by scalar_tac))
  exact ⟨offset, first, mul, add, by rw [va, vm], by omega⟩

/-- A leaf's pod is a full row of aggregation switches, also used on the
way down to the destination from a core. -/
private theorem pod_start (a b x : U32) (hb : 0 < b.val)
    (ha : a.val = 2 * b.val * b.val) (hx : x.val < a.val) (bound : 2 * a.val ≤ 2 ^ 32) :
    ∃ pod offset first, x / b = ok pod ∧ pod * b = ok offset ∧ a + offset = ok first ∧
      first.val = a.val + x.val / b.val * b.val ∧ first.val + b.val ≤ 2 ^ 32 := by
  obtain ⟨p, div, vp⟩ := success (U32.div_spec x (y := b) (by omega))
  have hp : p.val < 2 * b.val := by
    rw [vp, Nat.div_lt_iff_lt_mul hb, ← ha]
    exact hx
  have hrow := Nat.mul_le_mul_right b.val (show p.val + 1 ≤ 2 * b.val from hp)
  obtain ⟨offset, first, mul, add, vf, endRow⟩ := row_start a p b hb (by omega)
  exact ⟨p, offset, first, div, mul, add, by rw [vf, vp], endRow⟩

private theorem no_hops {f : spray.SprayFabric} (shape : Shape f) (s d : U32)
    (bad : f.param_a.val ≤ d.val ∨ nodes f ≤ s.val ∨ s.val = d.val) :
    AdaptiveSpec.nextHops (model f) s.val d.val = [] := by
  cases hk : f.kind with
  | Rail =>
    simp only [nodes, hk] at bad
    simp only [model, hk, SprayProof.fabricOf, AdaptiveSpec.nextHops, bad, ↓reduceIte]
  | FatTree =>
    simp only [nodes, hk] at bad
    simp only [model, hk, SprayProof.fabricOf, AdaptiveSpec.nextHops, FatTreeSpec.Tree.nodes,
      FatTreeSpec.Tree.cores, SprayProof.ft_tree_width, SprayProof.ft_tree_leaves,
      ← shape.tree hk, bad, ↓reduceIte]

private theorem singleton (x : U32) :
    expand {first := x, count := 1#u32} = [x.val] ∧ x.val + (1#u32).val ≤ 2 ^ 32 :=
  ⟨by simp [expand], by scalar_tac⟩

/-- All switch and leaf inputs, including out-of-range numbers. The bound
justifies adding either sampled index in the extracted route function. -/
theorem next_hops_refines (f : spray.SprayFabric) (s d : U32) (shape : Shape f) :
    ∃ h, adaptive.next_hops f s d = ok h ∧
      expand h = AdaptiveSpec.nextHops (model f) s.val d.val ∧
      h.first.val + h.count.val ≤ 2 ^ 32 := by
  unfold adaptive.next_hops
  by_cases bad : f.param_a.val ≤ d.val ∨ nodes f ≤ s.val ∨ s.val = d.val
  · rw [no_hops shape s d bad]
    refine ⟨{first := 0#u32, count := 0#u32}, ?_, by simp [expand], by decide⟩
    have valid := valid_on_shape shape s
    rcases bad with hd | hs | he
    · simp only [ge_iff_le, UScalar.le_equiv, hd, ↓reduceIte]
    · simp only [valid, bind_ok, decide_eq_false (Nat.not_lt.mpr hs), Bool.false_eq_true,
        ↓reduceIte]
      split <;> simp
    · simp only [UScalar.eq_equiv, he, ↓reduceIte]
      split <;> rfl
  have hd : d.val < f.param_a.val := by omega
  have hs : s.val < nodes f := by omega
  have he : s.val ≠ d.val := by omega
  have valid : adaptive.switch_valid f s = ok true := by
    simp only [valid_on_shape shape, decide_eq_true hs]
  simp only [ge_iff_le, UScalar.le_equiv, Nat.not_le.mpr hd, UScalar.eq_equiv, he, valid,
    bind_ok, ↓reduceIte]
  have bound := shape.bound
  have hb := shape.width
  cases hk : f.kind with
  | Rail =>
    simp only [nodes, hk] at bound hs bad
    simp only [model, hk, SprayProof.fabricOf, AdaptiveSpec.nextHops, bad, ↓reduceIte,
      UScalar.lt_equiv]
    by_cases leaf : s.val < f.param_a.val
    · simp only [leaf, ↓reduceIte]
      exact ⟨{first := f.param_a, count := f.param_b}, rfl, rfl, bound⟩
    · simp only [leaf, ↓reduceIte]
      exact ⟨{first := d, count := 1#u32}, rfl, singleton d⟩
  | FatTree =>
    have ha := shape.tree hk
    simp only [nodes, hk] at bound hs bad
    simp only [model, hk, SprayProof.fabricOf, AdaptiveSpec.nextHops, FatTreeSpec.Tree.nodes,
      FatTreeSpec.Tree.cores, FatTreeSpec.Tree.uplinks, FatTreeSpec.Tree.pod, FatTreeSpec.Tree.down,
      SprayProof.ft_tree_width, SprayProof.ft_tree_leaves, ← ha, bad, ↓reduceIte, UScalar.lt_equiv]
    by_cases leaf : s.val < f.param_a.val
    · obtain ⟨p, off, start, div, mul, add, vs, last⟩ :=
        pod_start f.param_a f.param_b s hb ha leaf (by omega)
      refine ⟨{first := start, count := f.param_b}, ?_, ?_, last⟩
      · simp only [leaf, ↓reduceIte, div, mul, add, bind_ok]
      · simp only [leaf, ↓reduceIte, expand, vs]
        congr 1
        funext i
        simp only [FatTreeSpec.Tree.agg, SprayProof.ft_tree_width, SprayProof.ft_tree_leaves, ← ha]
    have positive := Nat.mul_pos hb hb
    obtain ⟨twice, dbl, vt⟩ := success (U32.mul_spec (x := 2#u32) (y := f.param_a) (by scalar_tac))
    simp at vt
    simp only [leaf, ↓reduceIte, dbl, bind_ok, vt]
    by_cases agg : s.val < 2 * f.param_a.val
    · obtain ⟨row, sub, vr, _⟩ := success (U32.sub_spec (x := s) (y := f.param_a) (by scalar_tac))
      obtain ⟨p, div, vp⟩ := success (U32.div_spec row (y := f.param_b) (by omega))
      obtain ⟨q, dst, vq⟩ := success (U32.div_spec d (y := f.param_b) (by omega))
      simp only [agg, ↓reduceIte, sub, div, dst, bind_ok, vp, vq, vr]
      by_cases same : (s.val - f.param_a.val) / f.param_b.val = d.val / f.param_b.val
      · simp only [same, ↓reduceIte]
        exact ⟨{first := d, count := 1#u32}, rfl, singleton d⟩
      obtain ⟨g, rem, vg⟩ := success (U32.rem_spec row (y := f.param_b) (by omega))
      have hg : g.val < f.param_b.val := by rw [vg]; exact Nat.mod_lt _ hb
      have hrow := Nat.mul_le_mul_right f.param_b.val (show g.val + 1 ≤ f.param_b.val from hg)
      obtain ⟨off, start, mul, add, vs, last⟩ := row_start twice g f.param_b hb (by omega)
      refine ⟨{first := start, count := f.param_b}, ?_, ?_, last⟩
      · simp only [same, ↓reduceIte, rem, mul, add, bind_ok]
      · simp only [same, ↓reduceIte, expand, vs, vt, vg, vr]
        congr 1
        funext i
        simp only [FatTreeSpec.Tree.core, SprayProof.ft_tree_width, SprayProof.ft_tree_leaves, ← ha]
    · obtain ⟨p, off, start, div, mul, add, vs, last⟩ :=
        pod_start f.param_a f.param_b d hb ha hd (by omega)
      obtain ⟨row, sub, vr, _⟩ := success (U32.sub_spec (x := s) (y := twice) (by scalar_tac))
      obtain ⟨g, group, vg⟩ := success (U32.div_spec row (y := f.param_b) (by omega))
      have hg : g.val < f.param_b.val := by
        rw [vg, Nat.div_lt_iff_lt_mul hb]
        omega
      obtain ⟨out, plus, vo⟩ := success (U32.add_spec (x := start) (y := g) (by scalar_tac))
      refine ⟨{first := out, count := 1#u32}, ?_, ?_, (singleton out).2⟩
      · simp only [agg, ↓reduceIte, div, mul, add, sub, group, plus, bind_ok]
      · simp only [agg, ↓reduceIte, (singleton out).1, vo, vs, vg, vr, vt, FatTreeSpec.Tree.agg,
          SprayProof.ft_tree_width, SprayProof.ft_tree_leaves, ← ha]

end AdaptiveProof
