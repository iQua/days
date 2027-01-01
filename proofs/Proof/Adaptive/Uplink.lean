import Proof.Adaptive.PathSpec
import Proof.PacketStore.Basic

/-! # A candidate's column and directed link -/

namespace AdaptiveProof

open Aeneas Aeneas.Std Result Protocols RustTime
open SprayProof (ft_tree_width ft_tree_leaves u32_to_u64_val mul_add_lt_mul)

def base (f : spray.SprayFabric) (s : U32) : Nat :=
  let a := f.param_a.val
  let b := f.param_b.val
  match f.kind with
  | .Rail => a
  | .FatTree =>
    if s.val < a then a + s.val / b * b
    else 2 * a + (s.val - a) % b * b

theorem branch {f : spray.SprayFabric} {s d : U32} (shape : Shape f)
    (many : 1 < (candidates f s d).length) :
    (s.val < f.param_a.val ∨ f.kind = .FatTree ∧ s.val < 2 * f.param_a.val) ∧
    candidates f s d = (List.range f.param_b.val).map (base f s + ·) := by
  unfold candidates at *
  rw [AdaptiveSpec.nextHops_choice _ _ _ many]
  constructor
  · by_cases low : s.val < f.param_a.val
    · exact .inl low
    cases hk : f.kind with
    | Rail =>
      simp only [model, hk, SprayProof.fabricOf, AdaptiveSpec.nextHops, low, ↓reduceIte] at many
      split at many <;> simp at many
    | FatTree =>
      refine .inr ⟨rfl, ?_⟩
      by_contra high
      simp only [model, hk, SprayProof.fabricOf, AdaptiveSpec.nextHops, ft_tree_leaves,
        ← shape.tree hk, low, high, ↓reduceIte] at many
      split at many <;> simp at many
  · cases hk : f.kind with
    | Rail => simp only [model, hk, SprayProof.fabricOf, AdaptiveSpec.uplinks, base]
    | FatTree =>
      simp only [model, hk, SprayProof.fabricOf, AdaptiveSpec.uplinks, FatTreeSpec.Tree.uplinks,
        FatTreeSpec.Tree.pod, ft_tree_width,
        ft_tree_leaves, ← shape.tree hk, base]
      split <;> congr 1 <;> funext i <;>
        simp only [FatTreeSpec.Tree.agg, FatTreeSpec.Tree.core, ft_tree_width,
          ft_tree_leaves, ← shape.tree hk]

private theorem column (p a w : U32) (k i : Nat) (hi : i < w.val)
    (vp : p.val = a.val + k * w.val + i) :
    ∃ off pos, p - a = ok off ∧ off % w = ok pos ∧ pos.val = i := by
  obtain ⟨off, sub, vo, _⟩ := success (U32.sub_spec (x := p) (y := a) (by omega))
  obtain ⟨pos, rem, vr⟩ := success (U32.rem_spec off (y := w) (by omega))
  refine ⟨off, pos, sub, rem, ?_⟩
  rw [vr, vo, vp, Nat.add_assoc, Nat.add_sub_cancel_left, Nat.add_comm, Nat.add_mul_mod_self_right,
    Nat.mod_eq_of_lt hi]

theorem position {f : spray.SprayFabric} {s d p : U32} (shape : Shape f)
    (many : 1 < (candidates f s d).length) (mem : p.val ∈ candidates f s d) :
    ∃ i, adaptive.uplink_position f s p = ok i ∧ i.val < f.param_b.val ∧
      p.val = base f s + i.val ∧ (candidates f s d)[i.val]? = some p.val := by
  obtain ⟨tier, order⟩ := branch shape many
  rw [order] at mem ⊢
  obtain ⟨j, hj, eq⟩ := List.mem_map.mp mem
  have small := List.mem_range.mp hj
  suffices ∃ i, adaptive.uplink_position f s p = ok i ∧ i.val = j by
    obtain ⟨i, run, vi⟩ := this
    refine ⟨i, run, ?_⟩
    simp [vi, small, eq]
  unfold adaptive.uplink_position
  simp only [UScalar.lt_equiv]
  split
  · rename_i low
    let k := match f.kind with | .FatTree => s.val / f.param_b.val | .Rail => 0
    have vp : p.val = f.param_a.val + k * f.param_b.val + j := by
      rw [← eq]
      cases hk : f.kind <;> simp [base, k, hk, low]
    obtain ⟨off, i, sub, rem, vi⟩ := column _ _ _ k _ small vp
    exact ⟨i, by simp only [sub, bind_ok, rem], vi⟩
  · rename_i high
    obtain ⟨tree, _⟩ := tier.resolve_left high
    have bound := shape.bound
    simp only [nodes, tree] at bound
    have pos := Nat.mul_pos shape.width shape.width
    obtain ⟨a, dbl, va⟩ := success (U32.mul_spec (x := 2#u32) (y := f.param_a) (by scalar_tac))
    simp at va
    have vp : p.val = a.val + (s.val - f.param_a.val) % f.param_b.val * f.param_b.val + j := by
      rw [← eq]
      simp only [base, tree, high, ↓reduceIte, va]
    obtain ⟨off, i, sub, rem, vi⟩ := column _ _ _ _ _ small vp
    exact ⟨i, by simp only [dbl, bind_ok, sub, rem], vi⟩


/-- The row multiplication takes place in 64 bits before the cast to the
platform's index type. The table length bounds both operations. -/
private theorem lookup (table : alloc.vec.Vec event.LinkId) (ep : EndsOf)
    (row w i s p : U32) (inside : row.val * w.val + i.val < table.length)
    (hit : ∀ h, ep (table.val[row.val * w.val + i.val]'h) = (.switch s.val, .switch p.val)) :
    ∃ l, (do
      let offset ← UScalar.cast .U64 row * UScalar.cast .U64 w
      let cell ← offset + UScalar.cast .U64 i
      let idx := UScalar.cast .Usize cell
      if idx < alloc.vec.Vec.len table then
        let l ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice event.LinkId) table idx
        ok (some l)
      else ok none) = ok (some l) ∧ ep l = (.switch s.val, .switch p.val) := by
  have size : table.length ≤ Usize.max := table.property
  have le : Usize.max ≤ U64.max := by
    rcases Usize.bounds_eq with h | h <;> simp [h, U32.max_eq, U64.max_eq]
  obtain ⟨off, mul, vo⟩ := success (U64.mul_spec (x := UScalar.cast .U64 row)
    (y := UScalar.cast .U64 w) (by rw [u32_to_u64_val, u32_to_u64_val]; omega))
  rw [u32_to_u64_val, u32_to_u64_val] at vo
  obtain ⟨cell, add, vc⟩ := success (U64.add_spec (x := off)
    (y := UScalar.cast .U64 i) (by rw [u32_to_u64_val]; omega))
  rw [vo, u32_to_u64_val] at vc
  let idx := UScalar.cast .Usize cell
  have vi : idx.val = row.val * w.val + i.val := by
    rw [← vc]
    apply UScalar.cast_val_mod_pow_of_inBounds_eq
    have pos : 0 < 2 ^ UScalarTy.Usize.numBits := Nat.pow_pos (by decide)
    rw [Usize.max_def, Usize.numBits_def] at size
    omega
  have h : idx.val < table.length := by rw [vi]; exact inside
  have lt : idx < alloc.vec.Vec.len table := h
  refine ⟨table.val[idx.val]'h, ?_, ?_⟩
  · dsimp only [idx] at lt
    simp only [mul, bind_ok, add, lt, ↓reduceIte, StoreProof.vindex table (UScalar.cast .Usize cell) h]
    rfl
  · simpa only [vi] using hit inside

theorem uplink_refines : UplinkClaim := by
  intro f ep s d p hw many mem
  obtain ⟨i, read, small, vp, nth⟩ := position hw.shape many mem
  have links : ∃ l, adaptive.uplink f s p = ok (some l) ∧
      ep l = (.switch s.val, .switch p.val) := by
    unfold adaptive.uplink
    simp only [read, lift, bind_ok, UScalar.lt_equiv]
    split
    · rename_i low
      have inside : s.val * f.param_b.val + i.val < f.link_a.length := by
        cases hk : f.kind with
        | Rail => rw [hw.wired.rail_len_a hk]; exact mul_add_lt_mul low small
        | FatTree => rw [hw.wired.ft_len_a hk]; exact mul_add_lt_mul low small
      simp only [bind_ok]
      apply lookup f.link_a ep s f.param_b i s p inside
      intro h
      cases hk : f.kind with
      | Rail =>
        rw [hw.wired.rail_ep_a hk _ _ low small h, vp]
        simp only [base, hk]
      | FatTree =>
        rw [hw.wired.ft_ep_a hk _ _ low small h, vp]
        simp only [base, hk, low, ↓reduceIte]
    · rename_i high
      obtain ⟨tree, lt⟩ := (branch hw.shape many).1.resolve_left high
      obtain ⟨row, sub, vr, _⟩ := success (U32.sub_spec (x := s) (y := f.param_a) (by omega))
      have bound : row.val < f.param_a.val := by omega
      have inside : row.val * f.param_b.val + i.val < f.link_c.length := by
        rw [hw.wired.ft_len_c tree]
        exact mul_add_lt_mul bound small
      simp only [sub, bind_ok]
      apply lookup f.link_c ep row f.param_b i s p inside
      intro h
      have width := hw.shape.width
      have pod : row.val / f.param_b.val < 2 * f.param_b.val := by
        rw [Nat.div_lt_iff_lt_mul width, ← hw.shape.tree tree]
        exact bound
      have col := Nat.mod_lt row.val width
      have parts : row.val / f.param_b.val * f.param_b.val + row.val % f.param_b.val = row.val := by
        rw [Nat.mul_comm, Nat.div_add_mod]
      have cable := hw.wired.ft_ep_c tree _ _ _ pod col small (by rw [parts]; exact h)
      have source : f.param_a.val + row.val / f.param_b.val * f.param_b.val +
          row.val % f.param_b.val = s.val := by omega
      simp only [parts, source] at cable
      rw [cable, vp]
      simp only [base, tree, high, ↓reduceIte, vr]
  obtain ⟨l, hl, ends⟩ := links
  exact ⟨i, l, read, nth, hl, ends⟩

end AdaptiveProof
