import Proof.Rail.Funs
import Proof.FatTree.Spec
import Proof.Words

/-! The shipped selection is the specification's modulo-N choice on the fat tree. -/

namespace FatTreeProof

open Aeneas Aeneas.Std Result Protocols RustRail FatTreeSpec

/-- A k-ary fat tree whose switches all have `usize` indices. -/
structure Fits (t : Tree) : Prop where
  even : t.k % 2 = 0
  pos : 2 ≤ t.k
  room : t.nodes ≤ Usize.max

theorem Fits.width_pos {t : Tree} (f : Fits t) : 0 < t.width := by
  have := f.pos; simp [Tree.width]; omega

theorem Fits.k_eq {t : Tree} (f : Fits t) : t.k = 2 * t.width := by
  have := f.even; simp [Tree.width]; omega

theorem pick_map (W h : Nat) (f : Nat → Nat) (hW : 0 < W) :
    Tree.pick ((List.range W).map f) h = f (h % W) := by
  simp [Tree.pick, Nat.mod_lt h hW]

theorem agg_rel (t : Tree) (p a : Nat) : t.agg p a - t.leaves = a + p * t.width := by
  simp only [Tree.agg]; omega

/-- The specification's route in Days' index arithmetic. -/
theorem route_eq (t : Tree) (f : Fits t) (s d h : Nat) (hs : s < t.leaves) (hd : d < t.leaves) :
    t.route s d h = some
      (if s = d then [s]
       else if t.pod s = t.pod d then [s, t.agg (t.pod s) (h % t.width), d]
       else [s, t.agg (t.pod s) (h % t.width), t.core (h % t.width) (h / 2 ^ 32 % t.width),
         t.agg (t.pod d) (h % t.width), d]) := by
  have hW := f.width_pos
  have up : t.uplinks s = (List.range t.width).map (t.agg (t.pod s)) := by
    simp [Tree.uplinks, hs]
  have ha : h % t.width < t.width := Nat.mod_lt _ hW
  have ge : ¬ t.agg (t.pod s) (h % t.width) < t.leaves := by simp only [Tree.agg]; omega
  have top : t.uplinks (t.agg (t.pod s) (h % t.width)) =
      (List.range t.width).map (t.core (h % t.width)) := by
    simp only [Tree.uplinks, ge, ↓reduceIte]
    rw [agg_rel, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt ha]
  have hc : h / 2 ^ 32 % t.width < t.width := Nat.mod_lt _ hW
  have down : t.down (t.core (h % t.width) (h / 2 ^ 32 % t.width)) (t.pod d) =
      t.agg (t.pod d) (h % t.width) := by
    simp only [Tree.down, Tree.core]
    congr 1
    rw [Nat.add_assoc, Nat.add_sub_cancel_left, Nat.add_comm, Nat.add_mul_div_right _ _ hW,
      Nat.div_eq_of_lt hc, Nat.zero_add]
  simp only [Tree.route, hs, hd, and_self, ↓reduceIte, up, pick_map _ _ _ hW, top, down]

theorem cast64 (x : Usize) : (UScalar.cast .U64 x).val = x.val := by
  rw [UScalar.cast_val_eq, Nat.mod_eq_of_lt]
  have := x.hBounds
  rcases System.Platform.numBits_eq with h | h <;> simp_all [UScalarTy.Usize_numBits_eq] <;> omega

theorem castUsize (x : U64) (y : Usize) (h : x.val < y.val) : (UScalar.cast .Usize x).val = x.val := by
  rw [UScalar.cast_val_eq, Nat.mod_eq_of_lt]
  have := y.hBounds
  simp only [UScalarTy.Usize_numBits_eq] at this ⊢
  omega

theorem wc (n : Usize) : (alloc.vec.Vec.with_capacity Usize n).val = [] := by
  simp [alloc.vec.Vec.with_capacity]

theorem block (q W L s : Nat) (hW : 0 < W) (hq : q = s / W) (hs : s < L) (hL : W ∣ L) :
    q * W + W ≤ L := by
  obtain ⟨m, rfl⟩ := hL
  subst hq
  have : s / W < m := by
    rw [Nat.div_lt_iff_lt_mul hW]; rw [Nat.mul_comm] at hs; exact hs
  nlinarith

private theorem select_inside (t : Tree) (f : Fits t) (leaves width source target : Usize) (hash : U64)
    (hl : leaves.val = t.leaves) (hw : width.val = t.width)
    (hs : source.val < t.leaves) (hd : target.val < t.leaves) :
    topos.route.fat_tree.select leaves width source target hash ⦃ o =>
      o.map (fun v => v.val.map (·.val)) = t.route source.val target.val hash.val ⦄ := by
  have hW := f.width_pos
  have room := f.room
  have keq := f.k_eq
  have hn : t.nodes = 2 * t.leaves + t.width * t.width := rfl
  have hle : t.leaves = t.k * t.width := rfl
  have dvd : width.val ∣ leaves.val := ⟨t.k, by rw [hl, hw, hle, Nat.mul_comm]⟩
  rw [route_eq t f _ _ _ hs hd]
  unfold topos.route.fat_tree.select
  have n1 : ¬ source ≥ leaves := by scalar_tac
  have n2 : ¬ target ≥ leaves := by scalar_tac
  simp only [n1, n2, ↓reduceIte]
  let* ⟨ sp, sp_post ⟩ ← Usize.div_spec
  let* ⟨ tp, tp_post ⟩ ← Usize.div_spec
  have bs := block sp.val width.val leaves.val source.val (by omega) sp_post (by omega) dvd
  have bt := block tp.val width.val leaves.val target.val (by omega) tp_post (by omega) dvd
  have hroom : 2 * leaves.val + width.val * width.val ≤ Usize.max := by rw [hl, hw, ← hn]; exact room
  have gw := cast64 width
  have hmod : hash.val % width.val < width.val := Nat.mod_lt _ (by omega)
  have hmod2 : (hash.val >>> 32) % width.val < width.val := Nat.mod_lt _ (by omega)
  by_cases e : source = target
  · subst e
    simp only [↓reduceIte, bne_self_eq_false, Bool.false_eq_true]
    step*
    · simp [alloc.vec.Vec.with_capacity]; scalar_tac
    · simp [path1_post, alloc.vec.Vec.with_capacity]
  · have e' : source.val ≠ target.val := fun h => e (UScalar.eq_equiv _ _ |>.mpr h)
    by_cases p : sp = tp
    · have hpod : t.pod source.val = t.pod target.val := by
        simp only [Tree.pod]; have := congrArg UScalar.val p; scalar_tac
      simp only [e, p, ↓reduceIte, bne_self_eq_false, Bool.false_eq_true, bne_iff_ne, ne_eq,
        not_false_eq_true, decide_true]
      step*
      all_goals try (simp [alloc.vec.Vec.with_capacity] at *; scalar_tac)
      all_goals try (
        have gv : group.val = hash.val % width.val := by
          rw [group_post, castUsize i width (by rw [i_post, groups_post, gw]; exact hmod), i_post,
            groups_post, gw]
        simp only [path4_post, path3_post, path1_post, alloc.vec.Vec.with_capacity, List.map_append,
          List.map_cons, List.map_nil, Option.map_some, e', ↓reduceIte, hpod]
        simp only [Tree.agg, Tree.pod, i3_post, i2_post, i1_post, gv, tp_post, hl, hw]
        simp)
      have gv : group.val = hash.val % width.val := by
        rw [group_post, castUsize i width (by rw [i_post, groups_post, gw]; exact hmod), i_post,
          groups_post, gw]
      scalar_tac
    · have hpod : t.pod source.val ≠ t.pod target.val := by
        simp only [Tree.pod]; intro h; apply p; apply UScalar.eq_equiv _ _ |>.mpr; scalar_tac
      have p' : (sp != tp) = true := by simp [p]
      simp only [e, p, p', ↓reduceIte, bne_iff_ne, ne_eq, not_false_eq_true, decide_true]
      have gc : ∀ a b, a < width.val → b < width.val → a * width.val + b < width.val * width.val := by
        intro a b ha hb; nlinarith
      let* ⟨ path1, path1_post ⟩ ← alloc.vec.Vec.push_spec
      · simp [alloc.vec.Vec.with_capacity]; scalar_tac
      let* ⟨ groups, groups_post ⟩ ← UScalar.cast.step_spec
      let* ⟨ i, i_post ⟩ ← U64.rem_spec
      let* ⟨ group, group_post ⟩ ← UScalar.cast.step_spec
      have gv : group.val = hash.val % width.val := by
        rw [group_post, castUsize i width (by rw [i_post, groups_post, gw]; exact hmod), i_post,
          groups_post, gw]
      let* ⟨ i1, i1_post ⟩ ← Usize.mul_spec
      let* ⟨ i2, i2_post ⟩ ← Usize.add_spec
      let* ⟨ i3, i3_post ⟩ ← Usize.add_spec
      let* ⟨ path2, path2_post ⟩ ← alloc.vec.Vec.push_spec
      · simp only [path1_post, wc, List.length_append, List.length_cons, List.length_nil, List.nil_append, List.cons_append]; scalar_tac
      let* ⟨ i4, i4_post, _ ⟩ ← U64.ShiftRight_IScalar_spec
      let* ⟨ i5, i5_post ⟩ ← U64.rem_spec
      let* ⟨ core, core_post ⟩ ← UScalar.cast.step_spec
      have i5v : i5.val = (hash.val >>> 32) % width.val := by
        simp only [i5_post, i4_post, groups_post, gw]
      have cv : core.val = (hash.val >>> 32) % width.val := by
        rw [core_post, castUsize i5 width (by rw [i5v]; exact hmod2), i5v]
      have gcv := gc group.val core.val (by rw [gv]; exact hmod) (by rw [cv]; exact hmod2)
      let* ⟨ i6, i6_post ⟩ ← Usize.mul_spec
      let* ⟨ i7, i7_post ⟩ ← Usize.mul_spec
      let* ⟨ i8, i8_post ⟩ ← Usize.add_spec
      let* ⟨ i9, i9_post ⟩ ← Usize.add_spec
      let* ⟨ path3, path3_post ⟩ ← alloc.vec.Vec.push_spec
      · simp only [path2_post, path1_post, wc, List.length_append, List.length_cons, List.length_nil, List.nil_append, List.cons_append]; scalar_tac
      let* ⟨ i10, i10_post ⟩ ← Usize.mul_spec
      let* ⟨ i11, i11_post ⟩ ← Usize.add_spec
      let* ⟨ i12, i12_post ⟩ ← Usize.add_spec
      let* ⟨ path4, path4_post ⟩ ← alloc.vec.Vec.push_spec
      · simp only [path3_post, path2_post, path1_post, wc, List.length_append, List.length_cons, List.length_nil, List.nil_append, List.cons_append]; scalar_tac
      let* ⟨ path5, path5_post ⟩ ← alloc.vec.Vec.push_spec
      · simp only [path4_post, path3_post, path2_post, path1_post, wc, List.length_append, List.length_cons, List.length_nil, List.nil_append, List.cons_append]; scalar_tac
      simp only [path5_post, path4_post, path3_post, path2_post, path1_post,
        alloc.vec.Vec.with_capacity, List.map_append, List.map_cons, List.map_nil, Option.map_some,
        e', ↓reduceIte, hpod]
      simp only [Tree.agg, Tree.pod, Tree.core, i3_post, i2_post, i1_post, gv, sp_post, hl, hw,
        i9_post, i8_post, i7_post, i6_post, cv, i12_post, i11_post, i10_post, tp_post,
        Nat.shiftRight_eq_div_pow]
      simp


/-- `select` is the specification's route: `none` when an endpoint is not an edge switch, else the
modulo-N path. -/
theorem select_spec (t : Tree) (f : Fits t) (leaves width source target : Usize) (hash : U64)
    (hl : leaves.val = t.leaves) (hw : width.val = t.width) :
    topos.route.fat_tree.select leaves width source target hash ⦃ o =>
      o.map (fun v => v.val.map (·.val)) = t.route source.val target.val hash.val ⦄ := by
  by_cases hs : source.val < t.leaves
  · by_cases hd : target.val < t.leaves
    · exact select_inside t f leaves width source target hash hl hw hs hd
    · have n1 : ¬ source ≥ leaves := by scalar_tac
      have n2 : target ≥ leaves := by scalar_tac
      unfold topos.route.fat_tree.select
      simp [n1, n2, Tree.route, hd]
  · have n1 : source ≥ leaves := by scalar_tac
    unfold topos.route.fat_tree.select
    simp [n1, Tree.route, hs]

theorem select_refines (t : Tree) (f : Fits t) (leaves width source target : Usize) (hash : U64)
    (hl : leaves.val = t.leaves) (hw : width.val = t.width) :
    ∃ o, topos.route.fat_tree.select leaves width source target hash = ok o ∧
      o.map (fun v => v.val.map (·.val)) = t.route source.val target.val hash.val :=
  success (select_spec t f leaves width source target hash hl hw)

end FatTreeProof
