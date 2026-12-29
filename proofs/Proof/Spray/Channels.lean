import Proof.Spray.Path

/-!
# Spray union-channel collector completeness (`collect_pair_forward_hops`)

Proves that `spray::collect_pair_forward_hops` emits every consecutive physical
`(link, next_link_opt)` hop of every canonical candidate path decoded by
`spray::decode_path_links` for both k-ary FatTree and SpectrumX Rail fabrics.
Together with `decode_path_links_refines` and `SpecLaws.routeLinks_mem_forwardUnionChannels`,
this establishes that the validator's union-channel table covers every hop any
sprayed packet can traverse.
-/

namespace SprayProof

open Aeneas Aeneas.Std Result Protocols RustTime RustTime.spray SpraySpec

/-- Consecutive `(link, next_link_opt)` channel hops traversed by a link path. -/
def pathHops : List event.LinkId → List (event.LinkId × Option event.LinkId)
  | [] => []
  | [l] => [(l, none)]
  | l :: next :: rest => (l, some next) :: pathHops (next :: rest)

private theorem vec_push_ok {α : Type} (v : alloc.vec.Vec α) (x : α)
    (h : v.length + 1 ≤ Usize.max) :
    ∃ v', alloc.vec.Vec.push v x = ok v' ∧ v'.val = v.val ++ [x] ∧ v'.length = v.length + 1 := by
  obtain ⟨v', hv', hval⟩ := success (alloc.vec.Vec.push_spec v x (by scalar_tac))
  refine ⟨v', hv', hval, ?_⟩
  simp only [alloc.vec.Vec.length, hval, List.length_append, List.length_singleton]

private theorem usize_lt_of {a b : Usize} (h : a.val < b.val) : a < b := h
private theorem usize_not_lt_of {a b : Usize} (h : b.val ≤ a.val) : ¬ a < b := Nat.not_lt.mpr h
private theorem u32_val_lt_of_not_ge {a b : U32} (h : ¬ a >= b) : a.val < b.val := Nat.lt_of_not_ge h

private theorem loop0_spec
    (link_a link_b : alloc.vec.Vec event.LinkId)
    (up down : event.LinkId)
    (param_a param_b src_sw : U32) (ps di : Usize)
    (hb1 : 1 ≤ param_b.val)
    (haeq : param_a.val = 2 * param_b.val * param_b.val)
    (haw_max : param_a.val * param_b.val ≤ Usize.max)
    (hla : link_a.length = param_a.val * param_b.val)
    (hlb : link_b.length = param_a.val * param_b.val)
    (hs_leaf : src_sw.val < param_a.val)
    (hps_lt : ps.val < 2 * param_b.val)
    (hdi_lt : di.val < param_b.val) :
    ∀ (n : Nat) (g : Usize) (acc : alloc.vec.Vec (event.LinkId × Option event.LinkId)),
      g.val ≤ param_b.val →
      param_b.val - g.val = n →
      acc.length + 3 * n + 1 ≤ Usize.max →
      ∃ acc',
        spray.collect_pair_forward_hops_loop0 link_a link_b acc up down
          (UScalar.cast .Usize param_b) (UScalar.cast .Usize src_sw) ps di true g = ok (acc', true) ∧
        acc'.length = acc.length + 3 * n ∧
        (∀ h ∈ acc.val, h ∈ acc'.val) ∧
        (∀ g', g.val ≤ g' → g' < param_b.val →
          ∀ (h1' : src_sw.val * param_b.val + g' < link_a.length)
            (h2' : (ps.val * param_b.val + g') * param_b.val + di.val < link_b.length),
          let l1 := link_a.val[src_sw.val * param_b.val + g']'h1'
          let l2 := link_b.val[(ps.val * param_b.val + g') * param_b.val + di.val]'h2'
          (up, some l1) ∈ acc'.val ∧ (l1, some l2) ∈ acc'.val ∧ (l2, some down) ∈ acc'.val) := by
  have hu_w := u32_to_usize_val param_b
  have hu_s := u32_to_usize_val src_sw
  have ha_le : param_a.val ≤ param_a.val * param_b.val := Nat.le_mul_of_pos_right _ hb1
  have hb_le : param_b.val ≤ param_a.val * param_b.val := by
    have : 1 ≤ param_a.val := by
      have := Nat.mul_pos hb1 hb1; rw [haeq, Nat.mul_assoc]; omega
    exact Nat.le_mul_of_pos_left _ this
  intro n
  induction n with
  | zero =>
    intro g acc hgle hsub _
    rw [spray.collect_pair_forward_hops_loop0.eq_def]
    have hge : ¬ g < UScalar.cast .Usize param_b := usize_not_lt_of (by rw [hu_w]; omega)
    refine ⟨acc, by simp [hge], by omega, fun _ h => h, ?_⟩
    intro g' hg1 hg2; omega
  | succ n ih =>
    intro g acc hgle hsub hacc_room
    rw [spray.collect_pair_forward_hops_loop0.eq_def]
    have hg_lt : g.val < param_b.val := by omega
    have hg_lt' : g < UScalar.cast .Usize param_b := usize_lt_of (by rw [hu_w]; exact hg_lt)
    have hb1_lt : src_sw.val * param_b.val + g.val < param_a.val * param_b.val :=
      mul_add_lt_mul hs_leaf hg_lt
    have hmid : ps.val * param_b.val + g.val < param_a.val := by
      rw [haeq]; exact mul_add_lt_mul hps_lt hg_lt
    have hb2_lt : (ps.val * param_b.val + g.val) * param_b.val + di.val <
        param_a.val * param_b.val := mul_add_lt_mul hmid hdi_lt
    obtain ⟨i0, hi0, vi0⟩ := success (Usize.mul_spec (x := UScalar.cast .Usize src_sw)
      (y := UScalar.cast .Usize param_b) (by rw [hu_s, hu_w]; omega))
    obtain ⟨idx1, hidx1, vidx1⟩ := success (Usize.add_spec (x := i0) (y := g)
      (by rw [vi0, hu_s, hu_w]; omega))
    obtain ⟨i1, hi1, vi1⟩ := success (Usize.mul_spec (x := ps)
      (y := UScalar.cast .Usize param_b) (by rw [hu_w]; omega))
    obtain ⟨i2, hi2, vi2⟩ := success (Usize.add_spec (x := i1) (y := g)
      (by rw [vi1, hu_w]; omega))
    obtain ⟨i3, hi3, vi3⟩ := success (Usize.mul_spec (x := i2)
      (y := UScalar.cast .Usize param_b) (by rw [vi2, vi1, hu_w]; omega))
    obtain ⟨idx2, hidx2, vidx2⟩ := success (Usize.add_spec (x := i3) (y := di)
      (by rw [vi3, vi2, vi1, hu_w]; omega))
    have hidx1_eq : idx1.val = src_sw.val * param_b.val + g.val := by rw [vidx1, vi0, hu_s, hu_w]
    have hidx2_eq : idx2.val = (ps.val * param_b.val + g.val) * param_b.val + di.val := by
      rw [vidx2, vi3, vi2, vi1, hu_w]
    have hidx1_lt : idx1.val < link_a.length := by rw [hla, hidx1_eq]; exact hb1_lt
    have hidx2_lt : idx2.val < link_b.length := by rw [hlb, hidx2_eq]; exact hb2_lt
    have hni1 : ¬ idx1 >= alloc.vec.Vec.len link_a := vec_not_ge_len _ _ hidx1_lt
    have hni2 : ¬ idx2 >= alloc.vec.Vec.len link_b := vec_not_ge_len _ _ hidx2_lt
    obtain ⟨l1, hl1, vl1⟩ := success (alloc.vec.Vec.index_usize_spec link_a idx1 hidx1_lt)
    obtain ⟨l2, hl2, vl2⟩ := success (alloc.vec.Vec.index_usize_spec link_b idx2 hidx2_lt)
    obtain ⟨o1, ho1, hvo1, hlo1⟩ := vec_push_ok acc (up, some l1) (by omega)
    obtain ⟨o2, ho2, hvo2, hlo2⟩ := vec_push_ok o1 (l1, some l2) (by omega)
    obtain ⟨o3, ho3, hvo3, hlo3⟩ := vec_push_ok o2 (l2, some down) (by omega)
    obtain ⟨g1, hg1, vg1⟩ := success (Usize.add_spec (x := g) (y := 1#usize) (by
      rw [show (1#usize).val = 1 by simp]; omega))
    have vg1' : g1.val = g.val + 1 := by rw [vg1, show (1#usize).val = 1 by simp]
    obtain ⟨acc', hrec, hlen', hsub_acc, hcov⟩ := ih g1 o3 (by omega) (by omega) (by omega)
    refine ⟨acc', ?_, by omega, ?_, ?_⟩
    · simp only [↓reduceIte, hg_lt', hi0, hidx1, hi1, hi2, hi3, hidx2, hni1, hni2,
        alloc.vec.Vec.index_slice_index, hl1, hl2, ho1, ho2, ho3, hg1, bind_ok, hrec]
    · intro h hm0; apply hsub_acc; rw [hvo3, hvo2, hvo1]; simp [hm0]
    · intro g' hg'1 hg'2 h1' h2'
      by_cases hgeq : g' = g.val
      · subst hgeq
        have hl1_eq : link_a.val[src_sw.val * param_b.val + g.val]'h1' = l1 := by
          rw [vl1]; simp only [hidx1_eq]
        have hl2_eq : link_b.val[(ps.val * param_b.val + g.val) * param_b.val + di.val]'h2' = l2 := by
          rw [vl2]; simp only [hidx2_eq]
        dsimp only; rw [hl1_eq, hl2_eq]
        refine ⟨hsub_acc _ (by rw [hvo3, hvo2, hvo1]; simp),
                hsub_acc _ (by rw [hvo3, hvo2, hvo1]; simp),
                hsub_acc _ (by rw [hvo3, hvo2, hvo1]; simp)⟩
      · exact hcov g' (by omega) hg'2 h1' h2'

private theorem loop2_spec
    (link_a link_b : alloc.vec.Vec event.LinkId)
    (up down : event.LinkId)
    (param_a param_b src_sw dst_sw : U32)
    (ha1 : 1 ≤ param_a.val)
    (hab_max : param_a.val * param_b.val ≤ Usize.max)
    (hla : link_a.length = param_a.val * param_b.val)
    (hlb : link_b.length = param_a.val * param_b.val)
    (hs_leaf : src_sw.val < param_a.val)
    (hd_leaf : dst_sw.val < param_a.val) :
    ∀ (n : Nat) (p : Usize) (acc : alloc.vec.Vec (event.LinkId × Option event.LinkId)),
      p.val ≤ param_b.val →
      param_b.val - p.val = n →
      acc.length + 3 * n + 1 ≤ Usize.max →
      ∃ acc',
        spray.collect_pair_forward_hops_loop2 link_a link_b acc up down
          (UScalar.cast .Usize param_a) (UScalar.cast .Usize param_b)
          (UScalar.cast .Usize src_sw) (UScalar.cast .Usize dst_sw) true p = ok (acc', true) ∧
        acc'.length = acc.length + 3 * n ∧
        (∀ h ∈ acc.val, h ∈ acc'.val) ∧
        (∀ p', p.val ≤ p' → p' < param_b.val →
          ∀ (h1' : src_sw.val * param_b.val + p' < link_a.length)
            (h2' : p' * param_a.val + dst_sw.val < link_b.length),
          let l1 := link_a.val[src_sw.val * param_b.val + p']'h1'
          let l2 := link_b.val[p' * param_a.val + dst_sw.val]'h2'
          (up, some l1) ∈ acc'.val ∧ (l1, some l2) ∈ acc'.val ∧ (l2, some down) ∈ acc'.val) := by
  have hu_a := u32_to_usize_val param_a
  have hu_b := u32_to_usize_val param_b
  have hu_s := u32_to_usize_val src_sw
  have hu_d := u32_to_usize_val dst_sw
  have hb_le : param_b.val ≤ param_a.val * param_b.val := Nat.le_mul_of_pos_left _ ha1
  intro n
  induction n with
  | zero =>
    intro p acc hple hsub _
    rw [spray.collect_pair_forward_hops_loop2.eq_def]
    have hge : ¬ p < UScalar.cast .Usize param_b := usize_not_lt_of (by rw [hu_b]; omega)
    refine ⟨acc, by simp [hge], by omega, fun _ h => h, ?_⟩
    intro p' hp1 hp2; omega
  | succ n ih =>
    intro p acc hple hsub hacc_room
    rw [spray.collect_pair_forward_hops_loop2.eq_def]
    have hp_lt : p.val < param_b.val := by omega
    have hp_lt' : p < UScalar.cast .Usize param_b := usize_lt_of (by rw [hu_b]; exact hp_lt)
    have hb1_lt : src_sw.val * param_b.val + p.val < param_a.val * param_b.val :=
      mul_add_lt_mul hs_leaf hp_lt
    have hb2_lt : p.val * param_a.val + dst_sw.val < param_a.val * param_b.val := by
      have := mul_add_lt_mul hp_lt hd_leaf
      rw [Nat.mul_comm param_b.val param_a.val] at this; exact this
    obtain ⟨i0, hi0, vi0⟩ := success (Usize.mul_spec (x := UScalar.cast .Usize src_sw)
      (y := UScalar.cast .Usize param_b) (by rw [hu_s, hu_b]; omega))
    obtain ⟨idx1, hidx1, vidx1⟩ := success (Usize.add_spec (x := i0) (y := p)
      (by rw [vi0, hu_s, hu_b]; omega))
    obtain ⟨i1, hi1, vi1⟩ := success (Usize.mul_spec (x := p)
      (y := UScalar.cast .Usize param_a) (by rw [hu_a]; omega))
    obtain ⟨idx2, hidx2, vidx2⟩ := success (Usize.add_spec (x := i1)
      (y := UScalar.cast .Usize dst_sw) (by rw [vi1, hu_a, hu_d]; omega))
    have hidx1_eq : idx1.val = src_sw.val * param_b.val + p.val := by rw [vidx1, vi0, hu_s, hu_b]
    have hidx2_eq : idx2.val = p.val * param_a.val + dst_sw.val := by rw [vidx2, vi1, hu_a, hu_d]
    have hidx1_lt : idx1.val < link_a.length := by rw [hla, hidx1_eq]; exact hb1_lt
    have hidx2_lt : idx2.val < link_b.length := by rw [hlb, hidx2_eq]; exact hb2_lt
    have hni1 : ¬ idx1 >= alloc.vec.Vec.len link_a := vec_not_ge_len _ _ hidx1_lt
    have hni2 : ¬ idx2 >= alloc.vec.Vec.len link_b := vec_not_ge_len _ _ hidx2_lt
    obtain ⟨l1, hl1, vl1⟩ := success (alloc.vec.Vec.index_usize_spec link_a idx1 hidx1_lt)
    obtain ⟨l2, hl2, vl2⟩ := success (alloc.vec.Vec.index_usize_spec link_b idx2 hidx2_lt)
    obtain ⟨o1, ho1, hvo1, hlo1⟩ := vec_push_ok acc (up, some l1) (by omega)
    obtain ⟨o2, ho2, hvo2, hlo2⟩ := vec_push_ok o1 (l1, some l2) (by omega)
    obtain ⟨o3, ho3, hvo3, hlo3⟩ := vec_push_ok o2 (l2, some down) (by omega)
    obtain ⟨p1, hp1, vp1⟩ := success (Usize.add_spec (x := p) (y := 1#usize) (by
      rw [show (1#usize).val = 1 by simp]; omega))
    have vp1' : p1.val = p.val + 1 := by rw [vp1, show (1#usize).val = 1 by simp]
    obtain ⟨acc', hrec, hlen', hsub_acc, hcov⟩ := ih p1 o3 (by omega) (by omega) (by omega)
    refine ⟨acc', ?_, by omega, ?_, ?_⟩
    · simp only [↓reduceIte, hp_lt', hi0, hidx1, hi1, hidx2, hni1, hni2,
        alloc.vec.Vec.index_slice_index, hl1, hl2, ho1, ho2, ho3, hp1, bind_ok, hrec]
    · intro h hm0; apply hsub_acc; rw [hvo3, hvo2, hvo1]; simp [hm0]
    · intro p' hp'1 hp'2 h1' h2'
      by_cases hpeq : p' = p.val
      · subst hpeq
        have hl1_eq : link_a.val[src_sw.val * param_b.val + p.val]'h1' = l1 := by
          rw [vl1]; simp only [hidx1_eq]
        have hl2_eq : link_b.val[p.val * param_a.val + dst_sw.val]'h2' = l2 := by
          rw [vl2]; simp only [hidx2_eq]
        dsimp only; rw [hl1_eq, hl2_eq]
        refine ⟨hsub_acc _ (by rw [hvo3, hvo2, hvo1]; simp),
                hsub_acc _ (by rw [hvo3, hvo2, hvo1]; simp),
                hsub_acc _ (by rw [hvo3, hvo2, hvo1]; simp)⟩
      · exact hcov p' (by omega) hp'2 h1' h2'

set_option maxHeartbeats 400000 in
/-- `spray::collect_pair_forward_hops` succeeds for every wired host pair and emits every
consecutive physical `(link, next_link_opt)` hop of every canonical candidate path rank
decoded by `spray::decode_path_links`. -/
theorem collect_pair_forward_hops_covers_all_ranks (fabric : SprayFabric)
    (ep : event.LinkId → RailSpec.Node × RailSpec.Node)
    (hw : FabricWired fabric ep)
    (src_slot dst_slot : Usize)
    (hs_slot : src_slot.val < fabric.host_switch.length)
    (hd_slot : dst_slot.val < fabric.host_switch.length)
    (out : alloc.vec.Vec (event.LinkId × Option event.LinkId))
    (hroom : out.length + 3 * fabric.param_b.val * fabric.param_b.val + 2 * fabric.param_b.val + 3 ≤ Usize.max) :
    ∃ out',
      spray.collect_pair_forward_hops fabric src_slot dst_slot out = ok (true, out') ∧
      (∀ h ∈ out.val, h ∈ out'.val) ∧
      (∀ rank : U32, ∀ dp : spray.DecodedPath,
        spray.decode_path_links fabric src_slot dst_slot rank = ok (some dp) →
        ∀ h ∈ pathHops (decodedLinks dp), h ∈ out'.val) := by
  have hup_len : src_slot.val < fabric.host_uplink.length := by rw [hw.host_up_len]; exact hs_slot
  have hdn_len : dst_slot.val < fabric.host_downlink.length := by rw [hw.host_dn_len]; exact hd_slot
  have h1 : ¬ src_slot >= alloc.vec.Vec.len fabric.host_switch := vec_not_ge_len _ _ hs_slot
  have h2 : ¬ dst_slot >= alloc.vec.Vec.len fabric.host_switch := vec_not_ge_len _ _ hd_slot
  have h3 : ¬ src_slot >= alloc.vec.Vec.len fabric.host_uplink := vec_not_ge_len _ _ hup_len
  have h4 : ¬ dst_slot >= alloc.vec.Vec.len fabric.host_downlink := vec_not_ge_len _ _ hdn_len
  obtain ⟨src_sw, hsrc_sw, vsrc_sw⟩ := success (alloc.vec.Vec.index_usize_spec fabric.host_switch src_slot hs_slot)
  obtain ⟨dst_sw, hdst_sw, vdst_sw⟩ := success (alloc.vec.Vec.index_usize_spec fabric.host_switch dst_slot hd_slot)
  obtain ⟨m, hm, vm⟩ := candidate_count_refines fabric.kind fabric.param_a fabric.param_b src_sw dst_sw hw.params_match
  have hsrc_v : (fabric.host_switch.val[src_slot.val]'hs_slot).val = src_sw.val :=
    congrArg UScalar.val vsrc_sw.symm
  have hdst_v : (fabric.host_switch.val[dst_slot.val]'hd_slot).val = dst_sw.val :=
    congrArg UScalar.val vdst_sw.symm
  have hs_leaf : src_sw.val < fabric.param_a.val := by
    rw [← hsrc_v]; exact hw.host_leaves src_slot.val hs_slot
  have hd_leaf : dst_sw.val < fabric.param_a.val := by
    rw [← hdst_v]; exact hw.host_leaves dst_slot.val hd_slot
  have hm_pos : 1 ≤ m.val := by
    rw [vm]
    cases hkind : fabric.kind with
    | FatTree =>
      have hp := hw.params_match; simp [ParamsMatch, hkind] at hp
      have hleaves : ({ k := 2 * fabric.param_b.val } : FatTreeSpec.Tree).leaves = fabric.param_a.val := by
        rw [ft_tree_leaves]; omega
      have hwidth : ({ k := 2 * fabric.param_b.val } : FatTreeSpec.Tree).width = fabric.param_b.val :=
        ft_tree_width fabric.param_b.val
      unfold fabricOf Fabric.candidateCount; dsimp only
      rw [hleaves, hwidth]
      simp only [hs_leaf, hd_leaf, and_self, ↓reduceIte]
      split
      · omega
      · split
        · exact hp.1
        · exact Nat.mul_pos hp.1 hp.1
    | Rail =>
      have hp := hw.params_match; simp [ParamsMatch, hkind] at hp
      unfold fabricOf Fabric.candidateCount; dsimp only
      simp only [hs_leaf, hd_leaf, and_self, ↓reduceIte]
      split <;> omega
  have hm_ne0 : m ≠ 0#u32 := fun h => by have := congrArg UScalar.val h; simp at this; omega
  obtain ⟨up, hup, _⟩ := success (alloc.vec.Vec.index_usize_spec fabric.host_uplink src_slot hup_len)
  obtain ⟨down, hdown, _⟩ := success (alloc.vec.Vec.index_usize_spec fabric.host_downlink dst_slot hdn_len)
  unfold spray.collect_pair_forward_hops
  simp only [h1, h2, h3, h4, ↓reduceIte, alloc.vec.Vec.index_slice_index, hsrc_sw, hdst_sw, hm,
    hm_ne0, hup, hdown, bind_ok]
  by_cases hsame : src_sw.val = dst_sw.val
  · have hsame' : src_sw = dst_sw := (UScalar.eq_equiv _ _).mpr hsame
    simp only [hsame', ↓reduceIte]
    obtain ⟨out1, hp1, hv1, hl1⟩ := vec_push_ok out (up, some down) (by omega)
    obtain ⟨out2, hp2, hv2, _⟩ := vec_push_ok out1 (down, none) (by omega)
    refine ⟨out2, by simp only [hp1, hp2, bind_ok], ?_, ?_⟩
    · intro h hm0; rw [hv2, hv1]; simp [hm0]
    · intro rank dp hdec h hmem
      unfold spray.decode_path_links at hdec
      simp only [h1, h2, h3, h4, ↓reduceIte, alloc.vec.Vec.index_slice_index, hsrc_sw, hdst_sw, hm,
        bind_ok] at hdec
      split at hdec
      · simp at hdec
      · simp only [hup, hdown, bind_ok, ok.injEq, Option.some.injEq] at hdec
        subst hdec
        have hdl : pathHops (decodedLinks
            { links := Array.make 6#usize [up, down, 0#u64, 0#u64, 0#u64, 0#u64], len := 2#u8 }) =
            [(up, some down), (down, none)] := rfl
        rw [hdl] at hmem
        rw [hv2, hv1]
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
        rcases hmem with rfl | rfl <;> simp
  · have hsame' : src_sw ≠ dst_sw := fun h => hsame (congrArg UScalar.val h)
    simp only [hsame', ↓reduceIte]
    cases hkind : fabric.kind with
    | FatTree =>
      have hp := hw.params_match; simp [ParamsMatch, hkind] at hp
      obtain ⟨hb1, haeq, _⟩ := hp
      have haw_max := hw.ft_cap hkind
      have hla := hw.ft_len_a hkind
      have hlb := hw.ft_len_b hkind
      have hlc := hw.ft_len_c hkind
      have hld := hw.ft_len_d hkind
      have hu_w := u32_to_usize_val fabric.param_b
      have hu_s := u32_to_usize_val src_sw
      have hu_d := u32_to_usize_val dst_sw
      have hk_le : fabric.param_b.val * 2 ≤ Usize.max := by
        have h1' : 1 ≤ fabric.param_b.val * fabric.param_b.val := Nat.mul_pos hb1 hb1
        have h2' : 2 * fabric.param_b.val * 1 ≤ 2 * fabric.param_b.val * (fabric.param_b.val * fabric.param_b.val) :=
          Nat.mul_le_mul_left _ h1'
        rw [Nat.mul_one] at h2'
        rw [haeq, Nat.mul_assoc] at haw_max
        omega
      obtain ⟨k_u, hk_u, vk_u⟩ := success (Usize.mul_spec (x := UScalar.cast .Usize fabric.param_b)
        (y := 2#usize) (by rw [hu_w, show (2#usize).val = 2 by simp]; exact hk_le))
      obtain ⟨ps, hps, vps⟩ := success (Usize.div_spec (UScalar.cast .Usize src_sw)
        (y := UScalar.cast .Usize fabric.param_b) (by rw [hu_w]; omega))
      obtain ⟨pd, hpd, vpd⟩ := success (Usize.div_spec (UScalar.cast .Usize dst_sw)
        (y := UScalar.cast .Usize fabric.param_b) (by rw [hu_w]; omega))
      obtain ⟨di, hdi, vdi⟩ := success (Usize.rem_spec (UScalar.cast .Usize dst_sw)
        (y := UScalar.cast .Usize fabric.param_b) (by rw [hu_w]; omega))
      simp only [lift, bind_ok, hk_u, hps, hpd, hdi]
      have vps' : ps.val = src_sw.val / fabric.param_b.val := by rw [vps, hu_s, hu_w]
      have vpd' : pd.val = dst_sw.val / fabric.param_b.val := by rw [vpd, hu_d, hu_w]
      have vdi' : di.val = dst_sw.val % fabric.param_b.val := by rw [vdi, hu_d, hu_w]
      have vk_u' : k_u.val = 2 * fabric.param_b.val := by
        rw [vk_u, hu_w, show (2#usize).val = 2 by simp]; omega
      have hps_lt : ps.val < 2 * fabric.param_b.val := by
        rw [vps']; exact (Nat.div_lt_iff_lt_mul (by omega)).mpr (by omega)
      have hpd_lt : pd.val < 2 * fabric.param_b.val := by
        rw [vpd']; exact (Nat.div_lt_iff_lt_mul (by omega)).mpr (by omega)
      have hdi_lt : di.val < fabric.param_b.val := by
        rw [vdi']; exact Nat.mod_lt _ (by omega)
      have ha_le : fabric.param_a.val ≤ fabric.param_a.val * fabric.param_b.val :=
        Nat.le_mul_of_pos_right _ hb1
      have hww_le : fabric.param_b.val * fabric.param_b.val ≤ fabric.param_a.val * fabric.param_b.val := by
        have : fabric.param_b.val * fabric.param_b.val ≤ fabric.param_a.val := by
          rw [haeq, Nat.mul_assoc]; omega
        omega
      by_cases hpod : ps.val = pd.val
      · have hpod' : ps = pd := (UScalar.eq_equiv _ _).mpr hpod
        have hroom0 : out.length + 3 * fabric.param_b.val + 1 ≤ Usize.max := by
          have : fabric.param_b.val ≤ fabric.param_b.val * fabric.param_b.val :=
            Nat.le_mul_of_pos_right _ hb1
          have h3 : 3 * fabric.param_b.val ≤ 3 * fabric.param_b.val * fabric.param_b.val := by
            rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left 3 this
          omega
        obtain ⟨out1, hrun0, hlen1, hsub1, hcov0⟩ :=
          loop0_spec fabric.link_a fabric.link_b up down fabric.param_a fabric.param_b src_sw ps di
            hb1 haeq haw_max hla hlb hs_leaf hps_lt hdi_lt
            fabric.param_b.val 0#usize out (by simp) (by simp) hroom0
        obtain ⟨out2, hp_dn, hv_dn, _⟩ := vec_push_ok out1 (down, none) (by omega)
        rw [hpod'] at hrun0
        refine ⟨out2, ?_, ?_, ?_⟩
        · simp only [hpod', ↓reduceIte, hrun0, bind_ok]
          change (if true = true then do let out2 ← alloc.vec.Vec.push out1 (down, none); ok (true, out2) else _) = _
          simp [hp_dn]
        · intro h hm0; rw [hv_dn]; simp [hsub1 h hm0]
        · intro rank dp hdec h hmem
          unfold spray.decode_path_links at hdec
          simp only [h1, h2, h3, h4, ↓reduceIte, alloc.vec.Vec.index_slice_index, hsrc_sw, hdst_sw,
            hm, bind_ok] at hdec
          split at hdec
          · simp at hdec
          · rename_i hrank_not_ge
            have hrank_lt : rank.val < m.val := u32_val_lt_of_not_ge hrank_not_ge
            have hr_lt : rank.val < fabric.param_b.val := by
              rw [vm, hkind] at hrank_lt
              unfold fabricOf Fabric.candidateCount at hrank_lt; dsimp only at hrank_lt
              have hleaves : ({ k := 2 * fabric.param_b.val } : FatTreeSpec.Tree).leaves = fabric.param_a.val := by
                rw [ft_tree_leaves]; omega
              have hwidth : ({ k := 2 * fabric.param_b.val } : FatTreeSpec.Tree).width = fabric.param_b.val :=
                ft_tree_width fabric.param_b.val
              have hp1 : ({ k := 2 * fabric.param_b.val } : FatTreeSpec.Tree).pod src_sw.val =
                  ({ k := 2 * fabric.param_b.val } : FatTreeSpec.Tree).pod dst_sw.val := by
                unfold FatTreeSpec.Tree.pod; rw [hwidth]; omega
              rw [hleaves, hwidth] at hrank_lt
              simp [hs_leaf, hd_leaf, hsame, hp1] at hrank_lt; exact hrank_lt
            have hu_r := u32_to_usize_val rank
            have hb1_lt : src_sw.val * fabric.param_b.val + rank.val < fabric.param_a.val * fabric.param_b.val :=
              mul_add_lt_mul hs_leaf hr_lt
            have hmid : ps.val * fabric.param_b.val + rank.val < fabric.param_a.val := by
              rw [haeq]; exact mul_add_lt_mul hps_lt hr_lt
            have hb2_lt : (ps.val * fabric.param_b.val + rank.val) * fabric.param_b.val + di.val <
                fabric.param_a.val * fabric.param_b.val := mul_add_lt_mul hmid hdi_lt
            obtain ⟨i4, hi4, vi4⟩ := success (Usize.mul_spec (x := UScalar.cast .Usize src_sw)
              (y := UScalar.cast .Usize fabric.param_b) (by rw [hu_s, hu_w]; omega))
            obtain ⟨idx1, hidx1, vidx1⟩ := success (Usize.add_spec (x := i4)
              (y := UScalar.cast .Usize rank) (by rw [vi4, hu_s, hu_w, hu_r]; omega))
            obtain ⟨i5, hi5, vi5⟩ := success (Usize.mul_spec (x := ps)
              (y := UScalar.cast .Usize fabric.param_b) (by rw [hu_w]; omega))
            obtain ⟨i6, hi6, vi6⟩ := success (Usize.add_spec (x := i5)
              (y := UScalar.cast .Usize rank) (by rw [vi5, hu_w, hu_r]; omega))
            obtain ⟨i7, hi7, vi7⟩ := success (Usize.mul_spec (x := i6)
              (y := UScalar.cast .Usize fabric.param_b) (by rw [vi6, vi5, hu_w, hu_r]; omega))
            obtain ⟨idx2, hidx2, vidx2⟩ := success (Usize.add_spec (x := i7) (y := di)
              (by rw [vi7, vi6, vi5, hu_w, hu_r]; omega))
            have hidx1_eq : idx1.val = src_sw.val * fabric.param_b.val + rank.val := by
              rw [vidx1, vi4, hu_s, hu_w, hu_r]
            have hidx2_eq : idx2.val = (ps.val * fabric.param_b.val + rank.val) * fabric.param_b.val + di.val := by
              rw [vidx2, vi7, vi6, vi5, hu_w, hu_r]
            have hidx1_lt : idx1.val < fabric.link_a.length := by rw [hla, hidx1_eq]; exact hb1_lt
            have hidx2_lt : idx2.val < fabric.link_b.length := by rw [hlb, hidx2_eq]; exact hb2_lt
            have hni1 : ¬ idx1 >= alloc.vec.Vec.len fabric.link_a := vec_not_ge_len _ _ hidx1_lt
            have hni2 : ¬ idx2 >= alloc.vec.Vec.len fabric.link_b := vec_not_ge_len _ _ hidx2_lt
            obtain ⟨li, hli, vli⟩ := success (alloc.vec.Vec.index_usize_spec fabric.link_a idx1 hidx1_lt)
            obtain ⟨li1, hli1, vli1⟩ := success (alloc.vec.Vec.index_usize_spec fabric.link_b idx2 hidx2_lt)
            rw [hpod'] at hi5
            simp only [hup, hdown, hkind, hpod', ↓reduceIte, lift, bind_ok,
              hk_u, hps, hpd, hdi, hi4, hidx1, hi5, hi6, hi7, hidx2, hni1, hni2, hli, hli1,
              ok.injEq, Option.some.injEq] at hdec
            subst hdec
            have hdl : pathHops (decodedLinks
                { links := Array.make 6#usize [up, li, li1, down, 0#u64, 0#u64], len := 4#u8 }) =
                [(up, some li), (li, some li1), (li1, some down), (down, none)] := rfl
            rw [hdl] at hmem
            obtain ⟨hc1, hc2, hc3⟩ := hcov0 rank.val (by simp) hr_lt (hidx1_eq ▸ hidx1_lt) (hidx2_eq ▸ hidx2_lt)
            have hli_eq : fabric.link_a.val[src_sw.val * fabric.param_b.val + rank.val]'(hidx1_eq ▸ hidx1_lt) = li := by
              rw [vli]; simp only [hidx1_eq]
            have hli1_eq : fabric.link_b.val[(ps.val * fabric.param_b.val + rank.val) * fabric.param_b.val + di.val]'(hidx2_eq ▸ hidx2_lt) = li1 := by
              rw [vli1]; simp only [hidx2_eq]
            simp only [hli_eq, hli1_eq] at hc1 hc2 hc3
            rw [hv_dn]
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
            rcases hmem with rfl | rfl | rfl | rfl <;> simp [hc1, hc2, hc3]
      · have hpod' : ps ≠ pd := fun h => hpod (congrArg UScalar.val h)
        simp only [hpod', ↓reduceIte]
        have hb_le : fabric.param_b.val ≤ fabric.param_a.val * fabric.param_b.val := by
          have : 1 ≤ fabric.param_a.val := by
            have := Nat.mul_pos hb1 hb1; rw [haeq, Nat.mul_assoc]; omega
          exact Nat.le_mul_of_pos_left _ this
        have hgroup : ∀ (g : Usize) (_hg_lt : g.val < fabric.param_b.val) (l1 l4 : event.LinkId)
            (n : Nat) (c : Usize) (acc : alloc.vec.Vec (event.LinkId × Option event.LinkId)),
            c.val ≤ fabric.param_b.val →
            fabric.param_b.val - c.val = n →
            acc.length + 3 * n ≤ Usize.max →
            ∃ acc',
              spray.collect_fattree_cross_pod_group_hops_loop
                { kind := .FatTree, param_a := fabric.param_a, param_b := fabric.param_b,
                  host_switch := fabric.host_switch, host_uplink := fabric.host_uplink,
                  host_downlink := fabric.host_downlink, link_a := fabric.link_a,
                  link_b := fabric.link_b, link_c := fabric.link_c, link_d := fabric.link_d }
                ps pd (UScalar.cast .Usize fabric.param_b) k_u g l1 l4 acc true c = ok (true, acc') ∧
              acc'.length = acc.length + 3 * n ∧
              (∀ h ∈ acc.val, h ∈ acc'.val) ∧
              (∀ c', c.val ≤ c' → c' < fabric.param_b.val →
                ∀ (h2' : (ps.val * fabric.param_b.val + g.val) * fabric.param_b.val + c' < fabric.link_c.length)
                  (h3' : (g.val * fabric.param_b.val + c') * (2 * fabric.param_b.val) + pd.val < fabric.link_d.length),
                let l2 := fabric.link_c.val[(ps.val * fabric.param_b.val + g.val) * fabric.param_b.val + c']'h2'
                let l3 := fabric.link_d.val[(g.val * fabric.param_b.val + c') * (2 * fabric.param_b.val) + pd.val]'h3'
                (l1, some l2) ∈ acc'.val ∧ (l2, some l3) ∈ acc'.val ∧ (l3, some l4) ∈ acc'.val) := by
          intro g hg_lt l1 l4 n
          induction n with
          | zero =>
            intro c acc hcle hsub _
            rw [spray.collect_fattree_cross_pod_group_hops_loop.eq_def]
            have hge : ¬ c < UScalar.cast .Usize fabric.param_b := usize_not_lt_of (by rw [hu_w]; omega)
            refine ⟨acc, by simp [hge], by omega, fun _ h => h, ?_⟩
            intro c' hc1 hc2; omega
          | succ n ih =>
            intro c acc hcle hsub hacc_room
            rw [spray.collect_fattree_cross_pod_group_hops_loop.eq_def]
            have hc_lt : c.val < fabric.param_b.val := by omega
            have hc_lt' : c < UScalar.cast .Usize fabric.param_b := usize_lt_of (by rw [hu_w]; exact hc_lt)
            have hmid_ps : ps.val * fabric.param_b.val + g.val < fabric.param_a.val := by
              rw [haeq]; exact mul_add_lt_mul hps_lt hg_lt
            have hb2_lt : (ps.val * fabric.param_b.val + g.val) * fabric.param_b.val + c.val <
                fabric.param_a.val * fabric.param_b.val := mul_add_lt_mul hmid_ps hc_lt
            have hgc_lt : g.val * fabric.param_b.val + c.val < fabric.param_b.val * fabric.param_b.val :=
              mul_add_lt_mul hg_lt hc_lt
            have hb3_lt : (g.val * fabric.param_b.val + c.val) * (2 * fabric.param_b.val) + pd.val <
                fabric.param_a.val * fabric.param_b.val := by
              have hlt := mul_add_lt_mul hgc_lt hpd_lt
              have heq : fabric.param_b.val * fabric.param_b.val * (2 * fabric.param_b.val) =
                  fabric.param_a.val * fabric.param_b.val := by rw [haeq]; ring
              omega
            obtain ⟨i0, hi0, vi0⟩ := success (Usize.mul_spec (x := ps)
              (y := UScalar.cast .Usize fabric.param_b) (by rw [hu_w]; omega))
            obtain ⟨i1, hi1, vi1⟩ := success (Usize.add_spec (x := i0) (y := g)
              (by rw [vi0, hu_w]; omega))
            obtain ⟨i2, hi2, vi2⟩ := success (Usize.mul_spec (x := i1)
              (y := UScalar.cast .Usize fabric.param_b) (by rw [vi1, vi0, hu_w]; omega))
            obtain ⟨idx2, hidx2, vidx2⟩ := success (Usize.add_spec (x := i2) (y := c)
              (by rw [vi2, vi1, vi0, hu_w]; omega))
            obtain ⟨i3, hi3, vi3⟩ := success (Usize.mul_spec (x := g)
              (y := UScalar.cast .Usize fabric.param_b) (by rw [hu_w]; omega))
            obtain ⟨i4, hi4, vi4⟩ := success (Usize.add_spec (x := i3) (y := c)
              (by rw [vi3, hu_w]; omega))
            obtain ⟨i5, hi5, vi5⟩ := success (Usize.mul_spec (x := i4) (y := k_u)
              (by rw [vi4, vi3, hu_w, vk_u']; omega))
            obtain ⟨idx3, hidx3, vidx3⟩ := success (Usize.add_spec (x := i5) (y := pd)
              (by rw [vi5, vi4, vi3, hu_w, vk_u']; omega))
            have hidx2_eq : idx2.val = (ps.val * fabric.param_b.val + g.val) * fabric.param_b.val + c.val := by
              rw [vidx2, vi2, vi1, vi0, hu_w]
            have hidx3_eq : idx3.val = (g.val * fabric.param_b.val + c.val) * (2 * fabric.param_b.val) + pd.val := by
              rw [vidx3, vi5, vi4, vi3, hu_w, vk_u']
            have hidx2_lt : idx2.val < fabric.link_c.length := by rw [hlc, hidx2_eq]; exact hb2_lt
            have hidx3_lt : idx3.val < fabric.link_d.length := by rw [hld, hidx3_eq]; exact hb3_lt
            have hni2 : ¬ idx2 >= alloc.vec.Vec.len fabric.link_c := vec_not_ge_len _ _ hidx2_lt
            have hni3 : ¬ idx3 >= alloc.vec.Vec.len fabric.link_d := vec_not_ge_len _ _ hidx3_lt
            obtain ⟨l2, hl2, vl2⟩ := success (alloc.vec.Vec.index_usize_spec fabric.link_c idx2 hidx2_lt)
            obtain ⟨l3, hl3, vl3⟩ := success (alloc.vec.Vec.index_usize_spec fabric.link_d idx3 hidx3_lt)
            obtain ⟨o1, ho1, hvo1, hlo1⟩ := vec_push_ok acc (l1, some l2) (by omega)
            obtain ⟨o2, ho2, hvo2, hlo2⟩ := vec_push_ok o1 (l2, some l3) (by omega)
            obtain ⟨o3, ho3, hvo3, hlo3⟩ := vec_push_ok o2 (l3, some l4) (by omega)
            obtain ⟨c1, hc1, vc1⟩ := success (Usize.add_spec (x := c) (y := 1#usize) (by
              rw [show (1#usize).val = 1 by simp]; omega))
            have vc1' : c1.val = c.val + 1 := by rw [vc1, show (1#usize).val = 1 by simp]
            obtain ⟨acc', hrec, hlen', hsub_acc, hcov⟩ := ih c1 o3 (by omega) (by omega) (by omega)
            refine ⟨acc', ?_, by omega, ?_, ?_⟩
            · simp only [↓reduceIte, hc_lt', hi0, hi1, hi2, hidx2, hi3, hi4, hi5, hidx3,
                hni2, hni3, alloc.vec.Vec.index_slice_index, hl2, hl3, ho1, ho2, ho3, hc1,
                bind_ok, hrec]
            · intro h hm0; apply hsub_acc; rw [hvo3, hvo2, hvo1]; simp [hm0]
            · intro c' hc'1 hc'2 h2' h3'
              by_cases hceq : c' = c.val
              · subst hceq
                have hl2_eq : fabric.link_c.val[(ps.val * fabric.param_b.val + g.val) * fabric.param_b.val + c.val]'h2' = l2 := by
                  rw [vl2]; simp only [hidx2_eq]
                have hl3_eq : fabric.link_d.val[(g.val * fabric.param_b.val + c.val) * (2 * fabric.param_b.val) + pd.val]'h3' = l3 := by
                  rw [vl3]; simp only [hidx3_eq]
                dsimp only; rw [hl2_eq, hl3_eq]
                refine ⟨hsub_acc _ (by rw [hvo3, hvo2, hvo1]; simp),
                        hsub_acc _ (by rw [hvo3, hvo2, hvo1]; simp),
                        hsub_acc _ (by rw [hvo3, hvo2, hvo1]; simp)⟩
              · exact hcov c' (by omega) hc'2 h2' h3'
        have hloop1 : ∀ (n : Nat) (g : Usize) (acc : alloc.vec.Vec (event.LinkId × Option event.LinkId)),
            g.val ≤ fabric.param_b.val →
            fabric.param_b.val - g.val = n →
            acc.length + n * (3 * fabric.param_b.val + 2) + 1 ≤ Usize.max →
            ∃ acc',
              spray.collect_pair_forward_hops_loop1 fabric.param_a fabric.param_b
                fabric.host_switch fabric.host_uplink fabric.host_downlink
                fabric.link_a fabric.link_b fabric.link_c fabric.link_d
                acc up down (UScalar.cast .Usize fabric.param_b) k_u (UScalar.cast .Usize src_sw)
                ps pd di true g = ok (acc', true) ∧
              acc'.length = acc.length + n * (3 * fabric.param_b.val + 2) ∧
              (∀ h ∈ acc.val, h ∈ acc'.val) ∧
              (∀ g' c', g.val ≤ g' → g' < fabric.param_b.val → c' < fabric.param_b.val →
                ∀ (h1' : src_sw.val * fabric.param_b.val + g' < fabric.link_a.length)
                  (h2' : (ps.val * fabric.param_b.val + g') * fabric.param_b.val + c' < fabric.link_c.length)
                  (h3' : (g' * fabric.param_b.val + c') * (2 * fabric.param_b.val) + pd.val < fabric.link_d.length)
                  (h4' : (pd.val * fabric.param_b.val + g') * fabric.param_b.val + di.val < fabric.link_b.length),
                let l1 := fabric.link_a.val[src_sw.val * fabric.param_b.val + g']'h1'
                let l2 := fabric.link_c.val[(ps.val * fabric.param_b.val + g') * fabric.param_b.val + c']'h2'
                let l3 := fabric.link_d.val[(g' * fabric.param_b.val + c') * (2 * fabric.param_b.val) + pd.val]'h3'
                let l4 := fabric.link_b.val[(pd.val * fabric.param_b.val + g') * fabric.param_b.val + di.val]'h4'
                (up, some l1) ∈ acc'.val ∧ (l1, some l2) ∈ acc'.val ∧
                (l2, some l3) ∈ acc'.val ∧ (l3, some l4) ∈ acc'.val ∧ (l4, some down) ∈ acc'.val) := by
          intro n
          induction n with
          | zero =>
            intro g acc hgle hsub _
            rw [spray.collect_pair_forward_hops_loop1.eq_def]
            have hge : ¬ g < UScalar.cast .Usize fabric.param_b := usize_not_lt_of (by rw [hu_w]; omega)
            refine ⟨acc, by simp [hge], by simp, fun _ h => h, ?_⟩
            intro g' c' hg1 hg2; omega
          | succ n ih =>
            intro g acc hgle hsub hacc_room
            rw [spray.collect_pair_forward_hops_loop1.eq_def]
            have hg_lt : g.val < fabric.param_b.val := by omega
            have hg_lt' : g < UScalar.cast .Usize fabric.param_b := usize_lt_of (by rw [hu_w]; exact hg_lt)
            have hb1_lt : src_sw.val * fabric.param_b.val + g.val < fabric.param_a.val * fabric.param_b.val :=
              mul_add_lt_mul hs_leaf hg_lt
            have hmid_pd : pd.val * fabric.param_b.val + g.val < fabric.param_a.val := by
              rw [haeq]; exact mul_add_lt_mul hpd_lt hg_lt
            have hb4_lt : (pd.val * fabric.param_b.val + g.val) * fabric.param_b.val + di.val <
                fabric.param_a.val * fabric.param_b.val := mul_add_lt_mul hmid_pd hdi_lt
            obtain ⟨i2, hi2, vi2⟩ := success (Usize.mul_spec (x := UScalar.cast .Usize src_sw)
              (y := UScalar.cast .Usize fabric.param_b) (by rw [hu_s, hu_w]; omega))
            obtain ⟨idx1, hidx1, vidx1⟩ := success (Usize.add_spec (x := i2) (y := g)
              (by rw [vi2, hu_s, hu_w]; omega))
            obtain ⟨i3, hi3, vi3⟩ := success (Usize.mul_spec (x := pd)
              (y := UScalar.cast .Usize fabric.param_b) (by rw [hu_w]; omega))
            obtain ⟨i4, hi4, vi4⟩ := success (Usize.add_spec (x := i3) (y := g)
              (by rw [vi3, hu_w]; omega))
            obtain ⟨i5, hi5, vi5⟩ := success (Usize.mul_spec (x := i4)
              (y := UScalar.cast .Usize fabric.param_b) (by rw [vi4, vi3, hu_w]; omega))
            obtain ⟨idx4, hidx4, vidx4⟩ := success (Usize.add_spec (x := i5) (y := di)
              (by rw [vi5, vi4, vi3, hu_w]; omega))
            have hidx1_eq : idx1.val = src_sw.val * fabric.param_b.val + g.val := by rw [vidx1, vi2, hu_s, hu_w]
            have hidx4_eq : idx4.val = (pd.val * fabric.param_b.val + g.val) * fabric.param_b.val + di.val := by
              rw [vidx4, vi5, vi4, vi3, hu_w]
            have hidx1_lt : idx1.val < fabric.link_a.length := by rw [hla, hidx1_eq]; exact hb1_lt
            have hidx4_lt : idx4.val < fabric.link_b.length := by rw [hlb, hidx4_eq]; exact hb4_lt
            have hni1 : ¬ idx1 >= alloc.vec.Vec.len fabric.link_a := vec_not_ge_len _ _ hidx1_lt
            have hni4 : ¬ idx4 >= alloc.vec.Vec.len fabric.link_b := vec_not_ge_len _ _ hidx4_lt
            obtain ⟨l1, hl1, vl1⟩ := success (alloc.vec.Vec.index_usize_spec fabric.link_a idx1 hidx1_lt)
            obtain ⟨l4, hl4, vl4⟩ := success (alloc.vec.Vec.index_usize_spec fabric.link_b idx4 hidx4_lt)
            have hstep_room : (n + 1) * (3 * fabric.param_b.val + 2) =
                n * (3 * fabric.param_b.val + 2) + 3 * fabric.param_b.val + 2 := by ring
            obtain ⟨o1, ho1, hvo1, hlo1⟩ := vec_push_ok acc (up, some l1) (by omega)
            obtain ⟨o2, ho2, hlo2, hsub_o2, hcov_g⟩ := hgroup g hg_lt l1 l4 fabric.param_b.val 0#usize o1
              (by simp) (by simp) (by omega)
            obtain ⟨o3, ho3, hvo3, hlo3⟩ := vec_push_ok o2 (l4, some down) (by omega)
            obtain ⟨g1, hg1, vg1⟩ := success (Usize.add_spec (x := g) (y := 1#usize) (by
              rw [show (1#usize).val = 1 by simp]; omega))
            have vg1' : g1.val = g.val + 1 := by rw [vg1, show (1#usize).val = 1 by simp]
            obtain ⟨acc', hrec, hlen', hsub_acc, hcov⟩ := ih g1 o3 (by omega) (by omega) (by omega)
            refine ⟨acc', ?_, by omega, ?_, ?_⟩
            · simp only [↓reduceIte, hg_lt', hi2, hidx1, hi3, hi4, hi5, hidx4, hni1, hni4,
                alloc.vec.Vec.index_slice_index, hl1, hl4, ho1,
                spray.collect_fattree_cross_pod_group_hops, ho2, bind_ok]
              change (if true = true then do
                let out3 ← alloc.vec.Vec.push o2 (l4, some down)
                let g1 ← g + 1#usize
                spray.collect_pair_forward_hops_loop1 fabric.param_a fabric.param_b
                  fabric.host_switch fabric.host_uplink fabric.host_downlink
                  fabric.link_a fabric.link_b fabric.link_c fabric.link_d
                  out3 up down (UScalar.cast .Usize fabric.param_b) k_u
                  (UScalar.cast .Usize src_sw) ps pd di true g1
                else _) = _
              simp [ho3, hg1, hrec]
            · intro h hm0
              have hm1 : h ∈ o1.val := by rw [hvo1]; exact List.mem_append_left _ hm0
              have hm2 : h ∈ o2.val := hsub_o2 h hm1
              have hm3 : h ∈ o3.val := by rw [hvo3]; exact List.mem_append_left _ hm2
              exact hsub_acc h hm3
            · intro g' c' hg'1 hg'2 hc'2 h1' h2' h3' h4'
              by_cases hgeq : g' = g.val
              · subst hgeq
                have hl1_eq : fabric.link_a.val[src_sw.val * fabric.param_b.val + g.val]'h1' = l1 := by
                  rw [vl1]; simp only [hidx1_eq]
                have hl4_eq : fabric.link_b.val[(pd.val * fabric.param_b.val + g.val) * fabric.param_b.val + di.val]'h4' = l4 := by
                  rw [vl4]; simp only [hidx4_eq]
                obtain ⟨hg_12, hg_23, hg_34⟩ := hcov_g c' (by simp) hc'2 h2' h3'
                dsimp only at hg_12 hg_23 hg_34 ⊢
                rw [hl1_eq, hl4_eq]
                have ho1_up : (up, some l1) ∈ o1.val := by
                  rw [hvo1]; exact List.mem_append_right _ (List.mem_singleton_self _)
                have ho2_up : (up, some l1) ∈ o2.val := hsub_o2 _ ho1_up
                refine ⟨hsub_acc _ (by rw [hvo3]; exact List.mem_append_left _ ho2_up),
                        hsub_acc _ (by rw [hvo3]; exact List.mem_append_left _ hg_12),
                        hsub_acc _ (by rw [hvo3]; exact List.mem_append_left _ hg_23),
                        hsub_acc _ (by rw [hvo3]; exact List.mem_append_left _ hg_34),
                        hsub_acc _ (by rw [hvo3]; exact List.mem_append_right _ (List.mem_singleton_self _))⟩
              · exact hcov g' c' (by omega) hg'2 hc'2 h1' h2' h3' h4'
        have hroom1 : out.length + fabric.param_b.val * (3 * fabric.param_b.val + 2) + 1 ≤ Usize.max := by
          have : fabric.param_b.val * (3 * fabric.param_b.val + 2) =
              3 * fabric.param_b.val * fabric.param_b.val + 2 * fabric.param_b.val := by ring
          omega
        obtain ⟨out1, hrun1, hlen1, hsub1, hcov1⟩ := hloop1 fabric.param_b.val 0#usize out
          (by simp) (by simp) hroom1
        obtain ⟨out2, hp_dn, hv_dn, _⟩ := vec_push_ok out1 (down, none) (by omega)
        refine ⟨out2, ?_, ?_, ?_⟩
        · simp only [hrun1, bind_ok]
          change (if true = true then do let out2 ← alloc.vec.Vec.push out1 (down, none); ok (true, out2) else _) = _
          simp [hp_dn]
        · intro h hm0; rw [hv_dn]; simp [hsub1 h hm0]
        · intro rank dp hdec h hmem
          unfold spray.decode_path_links at hdec
          simp only [h1, h2, h3, h4, ↓reduceIte, alloc.vec.Vec.index_slice_index, hsrc_sw, hdst_sw,
            hm, bind_ok] at hdec
          split at hdec
          · simp at hdec
          · rename_i hrank_not_ge
            have hrank_lt : rank.val < m.val := u32_val_lt_of_not_ge hrank_not_ge
            have hr_lt : rank.val < fabric.param_b.val * fabric.param_b.val := by
              rw [vm, hkind] at hrank_lt
              unfold fabricOf Fabric.candidateCount at hrank_lt; dsimp only at hrank_lt
              have hleaves : ({ k := 2 * fabric.param_b.val } : FatTreeSpec.Tree).leaves = fabric.param_a.val := by
                rw [ft_tree_leaves]; omega
              have hwidth : ({ k := 2 * fabric.param_b.val } : FatTreeSpec.Tree).width = fabric.param_b.val :=
                ft_tree_width fabric.param_b.val
              have hp_ne : ({ k := 2 * fabric.param_b.val } : FatTreeSpec.Tree).pod src_sw.val ≠
                  ({ k := 2 * fabric.param_b.val } : FatTreeSpec.Tree).pod dst_sw.val := by
                unfold FatTreeSpec.Tree.pod; rw [hwidth]; omega
              rw [hleaves, hwidth] at hrank_lt
              simp [hs_leaf, hd_leaf, hsame, hp_ne] at hrank_lt; exact hrank_lt
            have hu_r := u32_to_usize_val rank
            obtain ⟨g, hg, vg⟩ := success (Usize.div_spec (UScalar.cast .Usize rank)
              (y := UScalar.cast .Usize fabric.param_b) (by rw [hu_w]; omega))
            obtain ⟨c, hc, vc⟩ := success (Usize.rem_spec (UScalar.cast .Usize rank)
              (y := UScalar.cast .Usize fabric.param_b) (by rw [hu_w]; omega))
            have vg' : g.val = rank.val / fabric.param_b.val := by rw [vg, hu_r, hu_w]
            have vc' : c.val = rank.val % fabric.param_b.val := by rw [vc, hu_r, hu_w]
            have hg_lt : g.val < fabric.param_b.val := by
              rw [vg']; exact (Nat.div_lt_iff_lt_mul (by omega)).mpr hr_lt
            have hc_lt : c.val < fabric.param_b.val := by
              rw [vc']; exact Nat.mod_lt _ (by omega)
            have hb1_lt : src_sw.val * fabric.param_b.val + g.val < fabric.param_a.val * fabric.param_b.val :=
              mul_add_lt_mul hs_leaf hg_lt
            have hmid_ps : ps.val * fabric.param_b.val + g.val < fabric.param_a.val := by
              rw [haeq]; exact mul_add_lt_mul hps_lt hg_lt
            have hb2_lt : (ps.val * fabric.param_b.val + g.val) * fabric.param_b.val + c.val <
                fabric.param_a.val * fabric.param_b.val := mul_add_lt_mul hmid_ps hc_lt
            have hgc_lt : g.val * fabric.param_b.val + c.val < fabric.param_b.val * fabric.param_b.val :=
              mul_add_lt_mul hg_lt hc_lt
            have hb3_lt : (g.val * fabric.param_b.val + c.val) * (2 * fabric.param_b.val) + pd.val <
                fabric.param_a.val * fabric.param_b.val := by
              have hlt := mul_add_lt_mul hgc_lt hpd_lt
              have heq : fabric.param_b.val * fabric.param_b.val * (2 * fabric.param_b.val) =
                  fabric.param_a.val * fabric.param_b.val := by rw [haeq]; ring
              omega
            have hmid_pd : pd.val * fabric.param_b.val + g.val < fabric.param_a.val := by
              rw [haeq]; exact mul_add_lt_mul hpd_lt hg_lt
            have hb4_lt : (pd.val * fabric.param_b.val + g.val) * fabric.param_b.val + di.val <
                fabric.param_a.val * fabric.param_b.val := mul_add_lt_mul hmid_pd hdi_lt
            obtain ⟨i4, hi4, vi4⟩ := success (Usize.mul_spec (x := UScalar.cast .Usize src_sw)
              (y := UScalar.cast .Usize fabric.param_b) (by rw [hu_s, hu_w]; omega))
            obtain ⟨idx1, hidx1, vidx1⟩ := success (Usize.add_spec (x := i4) (y := g)
              (by rw [vi4, hu_s, hu_w]; omega))
            obtain ⟨i5, hi5, vi5⟩ := success (Usize.mul_spec (x := ps)
              (y := UScalar.cast .Usize fabric.param_b) (by rw [hu_w]; omega))
            obtain ⟨i6, hi6, vi6⟩ := success (Usize.add_spec (x := i5) (y := g)
              (by rw [vi5, hu_w]; omega))
            obtain ⟨i7, hi7, vi7⟩ := success (Usize.mul_spec (x := i6)
              (y := UScalar.cast .Usize fabric.param_b) (by rw [vi6, vi5, hu_w]; omega))
            obtain ⟨idx2, hidx2, vidx2⟩ := success (Usize.add_spec (x := i7) (y := c)
              (by rw [vi7, vi6, vi5, hu_w]; omega))
            obtain ⟨i8, hi8, vi8⟩ := success (Usize.mul_spec (x := g)
              (y := UScalar.cast .Usize fabric.param_b) (by rw [hu_w]; omega))
            obtain ⟨i9, hi9, vi9⟩ := success (Usize.add_spec (x := i8) (y := c)
              (by rw [vi8, hu_w]; omega))
            obtain ⟨i10, hi10, vi10⟩ := success (Usize.mul_spec (x := i9) (y := k_u)
              (by rw [vi9, vi8, hu_w, vk_u']; omega))
            obtain ⟨idx3, hidx3, vidx3⟩ := success (Usize.add_spec (x := i10) (y := pd)
              (by rw [vi10, vi9, vi8, hu_w, vk_u']; omega))
            obtain ⟨i11, hi11, vi11⟩ := success (Usize.mul_spec (x := pd)
              (y := UScalar.cast .Usize fabric.param_b) (by rw [hu_w]; omega))
            obtain ⟨i12, hi12, vi12⟩ := success (Usize.add_spec (x := i11) (y := g)
              (by rw [vi11, hu_w]; omega))
            obtain ⟨i13, hi13, vi13⟩ := success (Usize.mul_spec (x := i12)
              (y := UScalar.cast .Usize fabric.param_b) (by rw [vi12, vi11, hu_w]; omega))
            obtain ⟨idx4, hidx4, vidx4⟩ := success (Usize.add_spec (x := i13) (y := di)
              (by rw [vi13, vi12, vi11, hu_w]; omega))
            have hidx1_eq : idx1.val = src_sw.val * fabric.param_b.val + g.val := by rw [vidx1, vi4, hu_s, hu_w]
            have hidx2_eq : idx2.val = (ps.val * fabric.param_b.val + g.val) * fabric.param_b.val + c.val := by
              rw [vidx2, vi7, vi6, vi5, hu_w]
            have hidx3_eq : idx3.val = (g.val * fabric.param_b.val + c.val) * (2 * fabric.param_b.val) + pd.val := by
              rw [vidx3, vi10, vi9, vi8, hu_w, vk_u']
            have hidx4_eq : idx4.val = (pd.val * fabric.param_b.val + g.val) * fabric.param_b.val + di.val := by
              rw [vidx4, vi13, vi12, vi11, hu_w]
            have hidx1_lt : idx1.val < fabric.link_a.length := by rw [hla, hidx1_eq]; exact hb1_lt
            have hidx2_lt : idx2.val < fabric.link_c.length := by rw [hlc, hidx2_eq]; exact hb2_lt
            have hidx3_lt : idx3.val < fabric.link_d.length := by rw [hld, hidx3_eq]; exact hb3_lt
            have hidx4_lt : idx4.val < fabric.link_b.length := by rw [hlb, hidx4_eq]; exact hb4_lt
            have hni1 : ¬ idx1 >= alloc.vec.Vec.len fabric.link_a := vec_not_ge_len _ _ hidx1_lt
            have hni2 : ¬ idx2 >= alloc.vec.Vec.len fabric.link_c := vec_not_ge_len _ _ hidx2_lt
            have hni3 : ¬ idx3 >= alloc.vec.Vec.len fabric.link_d := vec_not_ge_len _ _ hidx3_lt
            have hni4 : ¬ idx4 >= alloc.vec.Vec.len fabric.link_b := vec_not_ge_len _ _ hidx4_lt
            obtain ⟨li, hli, vli⟩ := success (alloc.vec.Vec.index_usize_spec fabric.link_a idx1 hidx1_lt)
            obtain ⟨li1, hli1, vli1⟩ := success (alloc.vec.Vec.index_usize_spec fabric.link_c idx2 hidx2_lt)
            obtain ⟨li2, hli2, vli2⟩ := success (alloc.vec.Vec.index_usize_spec fabric.link_d idx3 hidx3_lt)
            obtain ⟨li3, hli3, vli3⟩ := success (alloc.vec.Vec.index_usize_spec fabric.link_b idx4 hidx4_lt)
            simp only [hup, hdown, hkind, hpod', ↓reduceIte, lift, bind_ok,
              hk_u, hps, hpd, hdi, hg, hc, hi4, hidx1, hi5, hi6, hi7, hidx2, hi8, hi9, hi10, hidx3,
              hi11, hi12, hi13, hidx4, hni1, hni2, hni3, hni4, hli, hli1, hli2, hli3,
              ok.injEq, Option.some.injEq] at hdec
            subst hdec
            have hdl : pathHops (decodedLinks
                { links := Array.make 6#usize [up, li, li1, li2, li3, down], len := 6#u8 }) =
                [(up, some li), (li, some li1), (li1, some li2), (li2, some li3), (li3, some down),
                 (down, none)] := rfl
            rw [hdl] at hmem
            obtain ⟨hc1, hc2, hc3, hc4, hc5⟩ := hcov1 g.val c.val (by simp) hg_lt hc_lt
              (hidx1_eq ▸ hidx1_lt) (hidx2_eq ▸ hidx2_lt) (hidx3_eq ▸ hidx3_lt) (hidx4_eq ▸ hidx4_lt)
            have hli_eq : fabric.link_a.val[src_sw.val * fabric.param_b.val + g.val]'(hidx1_eq ▸ hidx1_lt) = li := by
              rw [vli]; simp only [hidx1_eq]
            have hli1_eq : fabric.link_c.val[(ps.val * fabric.param_b.val + g.val) * fabric.param_b.val + c.val]'(hidx2_eq ▸ hidx2_lt) = li1 := by
              rw [vli1]; simp only [hidx2_eq]
            have hli2_eq : fabric.link_d.val[(g.val * fabric.param_b.val + c.val) * (2 * fabric.param_b.val) + pd.val]'(hidx3_eq ▸ hidx3_lt) = li2 := by
              rw [vli2]; simp only [hidx3_eq]
            have hli3_eq : fabric.link_b.val[(pd.val * fabric.param_b.val + g.val) * fabric.param_b.val + di.val]'(hidx4_eq ▸ hidx4_lt) = li3 := by
              rw [vli3]; simp only [hidx4_eq]
            simp only [hli_eq, hli1_eq, hli2_eq, hli3_eq] at hc1 hc2 hc3 hc4 hc5
            rw [hv_dn]
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
            rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [hc1, hc2, hc3, hc4, hc5]
    | Rail =>
      have hp := hw.params_match; simp [ParamsMatch, hkind] at hp
      obtain ⟨ha1, hb1⟩ := hp
      have hab_max := hw.rail_cap hkind
      have hla := hw.rail_len_a hkind
      have hlb := hw.rail_len_b hkind
      have hu_a := u32_to_usize_val fabric.param_a
      have hu_b := u32_to_usize_val fabric.param_b
      have hu_s := u32_to_usize_val src_sw
      have hu_d := u32_to_usize_val dst_sw
      simp only [lift, bind_ok]
      have hroom2 : out.length + 3 * fabric.param_b.val + 1 ≤ Usize.max := by
        have : fabric.param_b.val ≤ fabric.param_b.val * fabric.param_b.val :=
          Nat.le_mul_of_pos_right _ hb1
        have h3 : 3 * fabric.param_b.val ≤ 3 * fabric.param_b.val * fabric.param_b.val := by
          rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left 3 this
        omega
      obtain ⟨out1, hrun2, hlen1, hsub1, hcov2⟩ :=
        loop2_spec fabric.link_a fabric.link_b up down fabric.param_a fabric.param_b src_sw dst_sw
          ha1 hab_max hla hlb hs_leaf hd_leaf
          fabric.param_b.val 0#usize out (by simp) (by simp) hroom2
      obtain ⟨out2, hp_dn, hv_dn, _⟩ := vec_push_ok out1 (down, none) (by omega)
      refine ⟨out2, ?_, ?_, ?_⟩
      · simp only [hrun2, bind_ok]
        change (if true = true then do let out2 ← alloc.vec.Vec.push out1 (down, none); ok (true, out2) else _) = _
        simp [hp_dn]
      · intro h hm0; rw [hv_dn]; simp [hsub1 h hm0]
      · intro rank dp hdec h hmem
        unfold spray.decode_path_links at hdec
        simp only [h1, h2, h3, h4, ↓reduceIte, alloc.vec.Vec.index_slice_index, hsrc_sw, hdst_sw,
          hm, bind_ok] at hdec
        split at hdec
        · simp at hdec
        · rename_i hrank_not_ge
          have hrank_lt : rank.val < m.val := u32_val_lt_of_not_ge hrank_not_ge
          have hr_lt : rank.val < fabric.param_b.val := by
            rw [vm, hkind] at hrank_lt
            unfold fabricOf Fabric.candidateCount at hrank_lt; dsimp only at hrank_lt
            simp [hs_leaf, hd_leaf, hsame] at hrank_lt; exact hrank_lt
          have hu_p := u32_to_usize_val rank
          have hb1_lt : src_sw.val * fabric.param_b.val + rank.val < fabric.param_a.val * fabric.param_b.val :=
            mul_add_lt_mul hs_leaf hr_lt
          have hb2_lt : rank.val * fabric.param_a.val + dst_sw.val < fabric.param_a.val * fabric.param_b.val := by
            have := mul_add_lt_mul hr_lt hd_leaf
            rw [Nat.mul_comm fabric.param_b.val fabric.param_a.val] at this; exact this
          obtain ⟨i4, hi4, vi4⟩ := success (Usize.mul_spec (x := UScalar.cast .Usize src_sw)
            (y := UScalar.cast .Usize fabric.param_b) (by rw [hu_s, hu_b]; omega))
          obtain ⟨idx1, hidx1, vidx1⟩ := success (Usize.add_spec (x := i4)
            (y := UScalar.cast .Usize rank) (by rw [vi4, hu_s, hu_b, hu_p]; omega))
          obtain ⟨i5, hi5, vi5⟩ := success (Usize.mul_spec (x := UScalar.cast .Usize rank)
            (y := UScalar.cast .Usize fabric.param_a) (by rw [hu_p, hu_a]; omega))
          obtain ⟨idx2, hidx2, vidx2⟩ := success (Usize.add_spec (x := i5)
            (y := UScalar.cast .Usize dst_sw) (by rw [vi5, hu_p, hu_a, hu_d]; omega))
          have hidx1_eq : idx1.val = src_sw.val * fabric.param_b.val + rank.val := by rw [vidx1, vi4, hu_s, hu_b, hu_p]
          have hidx2_eq : idx2.val = rank.val * fabric.param_a.val + dst_sw.val := by rw [vidx2, vi5, hu_p, hu_a, hu_d]
          have hidx1_lt : idx1.val < fabric.link_a.length := by rw [hla, hidx1_eq]; exact hb1_lt
          have hidx2_lt : idx2.val < fabric.link_b.length := by rw [hlb, hidx2_eq]; exact hb2_lt
          have hni1 : ¬ idx1 >= alloc.vec.Vec.len fabric.link_a := vec_not_ge_len _ _ hidx1_lt
          have hni2 : ¬ idx2 >= alloc.vec.Vec.len fabric.link_b := vec_not_ge_len _ _ hidx2_lt
          obtain ⟨li, hli, vli⟩ := success (alloc.vec.Vec.index_usize_spec fabric.link_a idx1 hidx1_lt)
          obtain ⟨li1, hli1, vli1⟩ := success (alloc.vec.Vec.index_usize_spec fabric.link_b idx2 hidx2_lt)
          simp only [hup, hdown, hkind, ↓reduceIte, lift, bind_ok,
            hi4, hidx1, hi5, hidx2, hni1, hni2, hli, hli1, ok.injEq, Option.some.injEq] at hdec
          subst hdec
          have hdl : pathHops (decodedLinks
              { links := Array.make 6#usize [up, li, li1, down, 0#u64, 0#u64], len := 4#u8 }) =
              [(up, some li), (li, some li1), (li1, some down), (down, none)] := rfl
          rw [hdl] at hmem
          obtain ⟨hc1, hc2, hc3⟩ := hcov2 rank.val (by simp) hr_lt (hidx1_eq ▸ hidx1_lt) (hidx2_eq ▸ hidx2_lt)
          have hli_eq : fabric.link_a.val[src_sw.val * fabric.param_b.val + rank.val]'(hidx1_eq ▸ hidx1_lt) = li := by
            rw [vli]; simp only [hidx1_eq]
          have hli1_eq : fabric.link_b.val[rank.val * fabric.param_a.val + dst_sw.val]'(hidx2_eq ▸ hidx2_lt) = li1 := by
            rw [vli1]; simp only [hidx2_eq]
          simp only [hli_eq, hli1_eq] at hc1 hc2 hc3
          rw [hv_dn]
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
          rcases hmem with rfl | rfl | rfl | rfl <;> simp [hc1, hc2, hc3]

/-- The collector runs once for the ordered host pair of the replies. Its
union covers the physical hops of every reply to a valid data choice. -/
theorem collect_reply_hops (fabric : SprayFabric)
    (ep : event.LinkId → RailSpec.Node × RailSpec.Node) (hw : FabricWired fabric ep)
    (src dst : Usize) (hs : src.val < fabric.host_switch.length)
    (hd : dst.val < fabric.host_switch.length)
    (out : alloc.vec.Vec (event.LinkId × Option event.LinkId))
    (room : out.length + 3 * fabric.param_b.val * fabric.param_b.val + 2 * fabric.param_b.val + 3 ≤ Usize.max) :
    ∃ edges, spray.collect_pair_forward_hops fabric dst src out = ok (true, edges) ∧
      ∀ rank : U32, ∀ mode seed key choice,
        (fabricOf fabric.kind fabric.param_a.val fabric.param_b.val).choiceToRank mode seed key
          (fabric.host_switch.val[src.val]'hs).val (fabric.host_switch.val[dst.val]'hd).val choice =
            some rank.val →
        ∃ res, spray.decode_path_links fabric dst src rank = ok res ∧
          res.map (fun dp => (decodedLinks dp).map ep) =
            (fabricOf fabric.kind fabric.param_a.val fabric.param_b.val).feedbackLinks
              mode seed key src.val dst.val (fabric.host_switch.val[src.val]'hs).val
              (fabric.host_switch.val[dst.val]'hd).val choice ∧
          ∀ dp ∈ res, ∀ hop ∈ pathHops (decodedLinks dp), hop ∈ edges.val := by
  obtain ⟨edges, run, -, covers⟩ :=
    collect_pair_forward_hops_covers_all_ranks fabric ep hw dst src hd hs out room
  refine ⟨edges, run, ?_⟩
  intro rank mode seed key choice hr
  obtain ⟨res, path, links⟩ := decode_reply_refines fabric ep hw src dst rank hs hd hr
  refine ⟨res, path, links, ?_⟩
  intro dp mem
  exact covers rank dp (path.trans (congrArg ok mem))

end SprayProof
