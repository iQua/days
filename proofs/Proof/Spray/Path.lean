import Proof.Spray.Permute

/-!
# Structured fabric candidate counts, ECMP hop hashing, and O(1) path decoding

Proves `candidate_count`, `choice_domain`, `ecmp_rank`, `choice_to_rank`, and
`decode_path_links` in `RustTime.spray` refine `SpraySpec.Fabric` for both
canonical k-ary FatTree and SpectrumX Rail topologies.
-/

namespace SprayProof

open Aeneas Aeneas.Std Result Protocols RustTime RustTime.spray SpraySpec

theorem u32_to_usize_val (l : U32) : (UScalar.cast .Usize l).val = l.val := by
  apply UScalar.cast_val_mod_pow_of_inBounds_eq
  scalar_tac

/-- The pair used to decode a reply exchanges the two host slots. -/
theorem slots_refines (flow : spray.SprayFlowState) (reply : Bool) :
    flow.slots reply = ok (if reply then
      (UScalar.cast .Usize flow.dst_slot, UScalar.cast .Usize flow.src_slot)
    else (UScalar.cast .Usize flow.src_slot, UScalar.cast .Usize flow.dst_slot)) := by
  cases reply <;> simp [spray.SprayFlowState.slots, lift, bind_ok]

/-- A path row connects distinct host slots. In particular the empty row has no path. -/
theorem routed_iff (flow : spray.SprayFlowState) :
    flow.routed = ok true ↔ flow.src_slot ≠ flow.dst_slot := by
  simp [spray.SprayFlowState.routed]

theorem vec_not_ge_len {α : Type} (v : alloc.vec.Vec α) (i : Usize) (h : i.val < v.length) :
    ¬ i >= alloc.vec.Vec.len v := by
  intro hge
  scalar_tac

/-- Static tables have the same zero configuration fields as Random. The choice
theorems require a spray mode. A static table never supplies a spray choice. -/
def modeToSpec : spray.SprayMode → SpraySpec.SprayMode
  | .Random | .Static => .random
  | .Permute => .permute
  | .Ecmp => .ecmp
  | .Feedback => .feedback

def cfgToSpec (cfg : spray.SprayConfig) : SpraySpec.Config :=
  { mode := modeToSpec cfg.mode
    entropyCount := cfg.entropy_count.val
    holdNs := cfg.hold_ns.val
    saturatedPct := cfg.saturated_pct.val }

def fabricOf (kind : spray.SprayFabricKind) (param_a param_b : Nat) : SpraySpec.Fabric :=
  match kind with
  | .FatTree => .fatTree { k := 2 * param_b }
  | .Rail => .rail param_a param_b

/-- Shape predicate relating `(kind, param_a, param_b)` to `fabricOf` with no `u32` overflow. -/
def ParamsMatch (kind : spray.SprayFabricKind) (param_a param_b : U32) : Prop :=
  match kind with
  | .FatTree =>
      1 ≤ param_b.val ∧
      param_a.val = 2 * param_b.val * param_b.val ∧
      2 * param_a.val ≤ U32.max + 1
  | .Rail =>
      1 ≤ param_a.val ∧ 1 ≤ param_b.val

theorem choice_domain_refines (cfg : spray.SprayConfig) (m : U32) (active : cfg.mode ≠ .Static) :
    ∃ r, spray.choice_domain cfg m = ok r ∧
      r.val = SpraySpec.choiceDomain (cfgToSpec cfg) m.val := by
  cases hm : cfg.mode
  · exact ⟨m, by simp [spray.choice_domain, hm], by simp [SpraySpec.choiceDomain, cfgToSpec, modeToSpec, hm]⟩
  · exact ⟨m, by simp [spray.choice_domain, hm], by simp [SpraySpec.choiceDomain, cfgToSpec, modeToSpec, hm]⟩
  · exact ⟨cfg.entropy_count, by simp [spray.choice_domain, hm],
      by simp [SpraySpec.choiceDomain, cfgToSpec, modeToSpec, hm]⟩
  · exact ⟨cfg.entropy_count, by simp [spray.choice_domain, hm],
      by simp [SpraySpec.choiceDomain, cfgToSpec, modeToSpec, hm]⟩
  · exact False.elim (active hm)

theorem ft_tree_width (w : Nat) : ({ k := 2 * w } : FatTreeSpec.Tree).width = w := by
  unfold FatTreeSpec.Tree.width; dsimp only; omega

theorem ft_tree_leaves (w : Nat) : ({ k := 2 * w } : FatTreeSpec.Tree).leaves = 2 * w * w := by
  unfold FatTreeSpec.Tree.leaves; rw [ft_tree_width]

theorem u32_checked_mul_some {x y : U32} (h : x.val * y.val ≤ U32.max) :
    ∃ z, U32.checked_mul x y = some z ∧ z.val = x.val * y.val := by
  have hspec := U32.checked_mul_bv_spec x y
  cases hcm : U32.checked_mul x y with
  | none => simp only [hcm] at hspec; omega
  | some z => simp only [hcm] at hspec; exact ⟨z, rfl, hspec.2.1⟩

/-- Helper: `a * b + c < N * b` when `a < N` and `c < b`. -/
theorem mul_add_lt_mul {a b c N : Nat} (ha : a < N) (hc : c < b) : a * b + c < N * b := by
  have h1 : (a + 1) * b ≤ N * b := Nat.mul_le_mul_right b ha
  rw [Nat.add_mul, Nat.one_mul] at h1
  omega

/-- `spray::candidate_count` refines `SpraySpec.Fabric.candidateCount`. -/
theorem candidate_count_refines (kind : spray.SprayFabricKind) (param_a param_b src_sw dst_sw : U32)
    (hp : ParamsMatch kind param_a param_b) :
    ∃ r, spray.candidate_count kind param_a param_b src_sw dst_sw = ok r ∧
      r.val = (fabricOf kind param_a.val param_b.val).candidateCount src_sw.val dst_sw.val := by
  cases kind with
  | FatTree =>
    obtain ⟨hb1, haeq, ha2⟩ := hp
    have hleaves : ({ k := 2 * param_b.val } : FatTreeSpec.Tree).leaves = param_a.val := by
      rw [ft_tree_leaves]; omega
    have hwidth : ({ k := 2 * param_b.val } : FatTreeSpec.Tree).width = param_b.val :=
      ft_tree_width param_b.val
    have ha_pos : 0 < param_a.val := by
      have : 1 ≤ param_b.val * param_b.val := Nat.mul_pos hb1 hb1
      rw [haeq, Nat.mul_assoc]; omega
    have ha_ne : param_a ≠ 0#u32 := fun h => by
      have := congrArg UScalar.val h; simp at this; omega
    have hb_ne : param_b ≠ 0#u32 := fun h => by
      have := congrArg UScalar.val h; simp at this; omega
    unfold spray.candidate_count fabricOf SpraySpec.Fabric.candidateCount
    dsimp only
    rw [hleaves, hwidth]
    simp only [ha_ne, hb_ne, ↓reduceIte]
    by_cases hs : src_sw.val < param_a.val
    · have hs' : ¬ src_sw >= param_a := by scalar_tac
      simp only [hs', ↓reduceIte]
      by_cases hd : dst_sw.val < param_a.val
      · have hd' : ¬ dst_sw >= param_a := by scalar_tac
        simp only [hd', hs, hd, and_self, ↓reduceIte]
        by_cases heq : src_sw.val = dst_sw.val
        · have heq' : src_sw = dst_sw := (UScalar.eq_equiv _ _).mpr heq
          simp only [heq', ↓reduceIte]; exact ⟨1#u32, rfl, rfl⟩
        · have heq' : src_sw ≠ dst_sw := fun h => heq (congrArg UScalar.val h)
          simp only [heq, heq', ↓reduceIte]
          obtain ⟨ps, hps, vps⟩ := success (U32.div_spec src_sw (y := param_b) (by omega))
          obtain ⟨pd, hpd, vpd⟩ := success (U32.div_spec dst_sw (y := param_b) (by omega))
          simp only [hps, hpd, bind_ok]
          have hpod_s : ({ k := 2 * param_b.val } : FatTreeSpec.Tree).pod src_sw.val = ps.val := by
            unfold FatTreeSpec.Tree.pod; rw [hwidth, vps]
          have hpod_d : ({ k := 2 * param_b.val } : FatTreeSpec.Tree).pod dst_sw.val = pd.val := by
            unfold FatTreeSpec.Tree.pod; rw [hwidth, vpd]
          rw [hpod_s, hpod_d]
          by_cases hpeq : ps.val = pd.val
          · have hpeq' : ps = pd := (UScalar.eq_equiv _ _).mpr hpeq
            simp only [hpeq', ↓reduceIte]; exact ⟨param_b, rfl, rfl⟩
          · have hpeq' : ps ≠ pd := fun h => hpeq (congrArg UScalar.val h)
            simp only [hpeq, hpeq', ↓reduceIte]
            have hsq_le : param_b.val * param_b.val ≤ U32.max := by
              have hpa : param_a.val ≤ U32.max := by scalar_tac
              have : param_a.val = 2 * (param_b.val * param_b.val) := by rw [haeq, Nat.mul_assoc]
              omega
            obtain ⟨sq, hsq, vsq⟩ := u32_checked_mul_some hsq_le
            simp only [lift, bind_ok, hsq]
            exact ⟨sq, rfl, vsq⟩
      · have hd' : dst_sw >= param_a := by scalar_tac
        have hnot : ¬ (src_sw.val < param_a.val ∧ dst_sw.val < param_a.val) := by omega
        simp only [hd', hnot, ↓reduceIte]; exact ⟨0#u32, rfl, rfl⟩
    · have hs' : src_sw >= param_a := by scalar_tac
      have hnot : ¬ (src_sw.val < param_a.val ∧ dst_sw.val < param_a.val) := by omega
      simp only [hs', hnot, ↓reduceIte]; exact ⟨0#u32, rfl, rfl⟩
  | Rail =>
    obtain ⟨ha1, hb1⟩ := hp
    have ha_ne : param_a ≠ 0#u32 := fun h => by
      have := congrArg UScalar.val h; simp at this; omega
    have hb_ne : param_b ≠ 0#u32 := fun h => by
      have := congrArg UScalar.val h; simp at this; omega
    unfold spray.candidate_count fabricOf SpraySpec.Fabric.candidateCount
    dsimp only
    simp only [ha_ne, hb_ne, ↓reduceIte]
    by_cases hs : src_sw.val < param_a.val
    · have hs' : ¬ src_sw >= param_a := by scalar_tac
      simp only [hs', ↓reduceIte]
      by_cases hd : dst_sw.val < param_a.val
      · have hd' : ¬ dst_sw >= param_a := by scalar_tac
        simp only [hd', hs, hd, and_self, ↓reduceIte]
        by_cases heq : src_sw.val = dst_sw.val
        · have heq' : src_sw = dst_sw := (UScalar.eq_equiv _ _).mpr heq
          simp only [heq', ↓reduceIte]; exact ⟨1#u32, rfl, rfl⟩
        · have heq' : src_sw ≠ dst_sw := fun h => heq (congrArg UScalar.val h)
          simp only [heq, heq', ↓reduceIte]; exact ⟨param_b, rfl, rfl⟩
      · have hd' : dst_sw >= param_a := by scalar_tac
        have hnot : ¬ (src_sw.val < param_a.val ∧ dst_sw.val < param_a.val) := by omega
        simp only [hd', hnot, ↓reduceIte]; exact ⟨0#u32, rfl, rfl⟩
    · have hs' : src_sw >= param_a := by scalar_tac
      have hnot : ¬ (src_sw.val < param_a.val ∧ dst_sw.val < param_a.val) := by omega
      simp only [hs', hnot, ↓reduceIte]; exact ⟨0#u32, rfl, rfl⟩

/-- `spray::ecmp_rank` refines `SpraySpec.Fabric.ecmpRank`. -/
theorem ecmp_rank_refines (kind : spray.SprayFabricKind) (param_a param_b : U32)
    (seed key : U64) (src_sw dst_sw ev : U32)
    (hp : ParamsMatch kind param_a param_b) :
    ∃ r, spray.ecmp_rank kind param_a param_b seed key src_sw dst_sw ev = ok r ∧
      r.map (·.val) = (fabricOf kind param_a.val param_b.val).ecmpRank
        seed.val key.val src_sw.val dst_sw.val ev.val := by
  cases kind with
  | FatTree =>
    obtain ⟨hb1, haeq, ha2⟩ := hp
    have hleaves : ({ k := 2 * param_b.val } : FatTreeSpec.Tree).leaves = param_a.val := by
      rw [ft_tree_leaves]; omega
    have hwidth : ({ k := 2 * param_b.val } : FatTreeSpec.Tree).width = param_b.val :=
      ft_tree_width param_b.val
    have ha_pos : 0 < param_a.val := by
      have : 1 ≤ param_b.val * param_b.val := Nat.mul_pos hb1 hb1
      rw [haeq, Nat.mul_assoc]; omega
    have ha_ne : param_a ≠ 0#u32 := fun h => by
      have := congrArg UScalar.val h; simp at this; omega
    have hb_ne : param_b ≠ 0#u32 := fun h => by
      have := congrArg UScalar.val h; simp at this; omega
    unfold spray.ecmp_rank fabricOf SpraySpec.Fabric.ecmpRank
    dsimp only
    rw [hleaves, hwidth]
    simp only [ha_ne, hb_ne, ↓reduceIte]
    by_cases hs : src_sw.val < param_a.val
    · have hs' : ¬ src_sw >= param_a := by scalar_tac
      simp only [hs', ↓reduceIte]
      by_cases hd : dst_sw.val < param_a.val
      · have hd' : ¬ dst_sw >= param_a := by scalar_tac
        simp only [hd', hs, hd, and_self, ↓reduceIte]
        by_cases heq : src_sw.val = dst_sw.val
        · have heq' : src_sw = dst_sw := (UScalar.eq_equiv _ _).mpr heq
          simp only [heq', ↓reduceIte]; exact ⟨some 0#u32, rfl, rfl⟩
        · have heq' : src_sw ≠ dst_sw := fun h => heq (congrArg UScalar.val h)
          simp only [heq, heq', ↓reduceIte]
          obtain ⟨ps, hps, vps⟩ := success (U32.div_spec src_sw (y := param_b) (by omega))
          obtain ⟨pd, hpd, vpd⟩ := success (U32.div_spec dst_sw (y := param_b) (by omega))
          simp only [hps, hpd, bind_ok]
          have hpod_s : ({ k := 2 * param_b.val } : FatTreeSpec.Tree).pod src_sw.val = ps.val := by
            unfold FatTreeSpec.Tree.pod; rw [hwidth, vps]
          have hpod_d : ({ k := 2 * param_b.val } : FatTreeSpec.Tree).pod dst_sw.val = pd.val := by
            unfold FatTreeSpec.Tree.pod; rw [hwidth, vpd]
          rw [hpod_s, hpod_d]
          have hb_ne64 : (UScalar.cast .U64 param_b).val ≠ 0 := by rw [u32_to_u64_val]; omega
          have hb0 : ¬ param_b.val = 0 := by omega
          obtain ⟨h1, hh1, vh1⟩ := hash4_refines seed TAG_HOP key (UScalar.cast .U64 ev)
            (UScalar.cast .U64 src_sw) 0#u64
          obtain ⟨r1, hr1, vr1⟩ := success (U64.rem_spec h1 (y := UScalar.cast .U64 param_b) hb_ne64)
          have hr1_lt : r1.val < param_b.val := by
            rw [vr1, u32_to_u64_val]; exact Nat.mod_lt _ (by omega)
          have hr1_u32 : r1.val < 2 ^ 32 := by
            have := param_b.hBounds; simp only [UScalarTy.U32_numBits_eq] at this; omega
          have hgv : (UScalar.cast .U32 r1).val =
              hashWords seed.val tagHop [key.val, ev.val, src_sw.val, 0] % param_b.val := by
            rw [u64_to_u32_val hr1_u32, vr1, u32_to_u64_val, vh1, tag_hop_val,
              u32_to_u64_val, u32_to_u64_val]; rfl
          by_cases hpeq : ps.val = pd.val
          · have hpeq' : ps = pd := (UScalar.eq_equiv _ _).mpr hpeq
            simp only [hpeq', hb0, ↓reduceIte, lift, bind_ok, hh1, hr1]
            exact ⟨some (UScalar.cast .U32 r1), rfl, by simp [hgv]⟩
          · have hpeq' : ps ≠ pd := fun h => hpeq (congrArg UScalar.val h)
            simp only [hpeq, hpeq', hb0, ↓reduceIte, lift, bind_ok, hh1, hr1]
            have hps_mul : ps.val * param_b.val ≤ src_sw.val := by
              rw [vps]; exact Nat.div_mul_le_self _ _
            obtain ⟨m1, hm1, vm1⟩ := success (U32.mul_spec (x := ps) (y := param_b) (by omega))
            obtain ⟨a1, ha1, va1⟩ := success (U32.add_spec (x := param_a) (y := m1) (by omega))
            let g := UScalar.cast .U32 r1
            have hg_lt : g.val < param_b.val := by
              dsimp only [g]; rw [u64_to_u32_val hr1_u32]; exact hr1_lt
            have hps_lt : ps.val < 2 * param_b.val := by
              rw [vps]; exact (Nat.div_lt_iff_lt_mul (by omega)).mpr (by omega)
            have hsrc_bound : ps.val * param_b.val + g.val < param_a.val := by
              rw [haeq]; exact mul_add_lt_mul hps_lt hg_lt
            obtain ⟨asrc, hasrc, vasrc⟩ := success (U32.add_spec (x := a1) (y := g) (by omega))
            obtain ⟨h2, hh2, vh2⟩ := hash4_refines seed TAG_HOP key (UScalar.cast .U64 ev)
              (UScalar.cast .U64 asrc) 1#u64
            obtain ⟨r2, hr2, vr2⟩ := success (U64.rem_spec h2 (y := UScalar.cast .U64 param_b) hb_ne64)
            have hr2_lt : r2.val < param_b.val := by
              rw [vr2, u32_to_u64_val]; exact Nat.mod_lt _ (by omega)
            have hr2_u32 : r2.val < 2 ^ 32 := by
              have := param_b.hBounds; simp only [UScalarTy.U32_numBits_eq] at this; omega
            let c := UScalar.cast .U32 r2
            have hc_lt : c.val < param_b.val := by
              dsimp only [c]; rw [u64_to_u32_val hr2_u32]; exact hr2_lt
            have hgw_bound : g.val * param_b.val + c.val < param_b.val * param_b.val :=
              mul_add_lt_mul hg_lt hc_lt
            have hsq_le : param_b.val * param_b.val ≤ U32.max := by
              have : param_a.val = 2 * (param_b.val * param_b.val) := by rw [haeq, Nat.mul_assoc]
              omega
            obtain ⟨gw, hgw, vgw⟩ := success (U32.mul_spec (x := g) (y := param_b) (by omega))
            obtain ⟨rank, hrank, vrank⟩ := success (U32.add_spec (x := gw) (y := c) (by omega))
            refine ⟨some rank, ?_, ?_⟩
            · simp only [hm1, ha1, hasrc, bind_ok, hh2, hr2, hgw, hrank, g, c]
            · simp only [Option.map_some, Option.some.injEq]
              have hasrc_eq : asrc.val = ({ k := 2 * param_b.val } : FatTreeSpec.Tree).agg ps.val g.val := by
                unfold FatTreeSpec.Tree.agg; rw [hleaves, hwidth, vasrc, va1, vm1]
              have hcv : c.val =
                  hashWords seed.val tagHop [key.val, ev.val,
                    ({ k := 2 * param_b.val } : FatTreeSpec.Tree).agg ps.val g.val, 1] % param_b.val := by
                dsimp only [c]
                rw [u64_to_u32_val hr2_u32, vr2, u32_to_u64_val, vh2, tag_hop_val,
                  u32_to_u64_val, u32_to_u64_val, hasrc_eq]; rfl
              rw [vrank, vgw, hcv, hgv]
      · have hd' : dst_sw >= param_a := by scalar_tac
        have hnot : ¬ (src_sw.val < param_a.val ∧ dst_sw.val < param_a.val) := by omega
        simp only [hd', hnot, ↓reduceIte]; exact ⟨none, rfl, rfl⟩
    · have hs' : src_sw >= param_a := by scalar_tac
      have hnot : ¬ (src_sw.val < param_a.val ∧ dst_sw.val < param_a.val) := by omega
      simp only [hs', hnot, ↓reduceIte]; exact ⟨none, rfl, rfl⟩
  | Rail =>
    obtain ⟨ha1, hb1⟩ := hp
    have ha_ne : param_a ≠ 0#u32 := fun h => by
      have := congrArg UScalar.val h; simp at this; omega
    have hb_ne : param_b ≠ 0#u32 := fun h => by
      have := congrArg UScalar.val h; simp at this; omega
    have hb0 : ¬ param_b.val = 0 := by omega
    unfold spray.ecmp_rank fabricOf SpraySpec.Fabric.ecmpRank
    dsimp only
    simp only [ha_ne, hb_ne, ↓reduceIte]
    by_cases hs : src_sw.val < param_a.val
    · have hs' : ¬ src_sw >= param_a := by scalar_tac
      simp only [hs', ↓reduceIte]
      by_cases hd : dst_sw.val < param_a.val
      · have hd' : ¬ dst_sw >= param_a := by scalar_tac
        simp only [hd', hs, hd, and_self, ↓reduceIte]
        by_cases heq : src_sw.val = dst_sw.val
        · have heq' : src_sw = dst_sw := (UScalar.eq_equiv _ _).mpr heq
          simp only [heq', ↓reduceIte]; exact ⟨some 0#u32, rfl, rfl⟩
        · have heq' : src_sw ≠ dst_sw := fun h => heq (congrArg UScalar.val h)
          simp only [heq, heq', hb0, ↓reduceIte]
          obtain ⟨h1, hh1, vh1⟩ := hash4_refines seed TAG_HOP key (UScalar.cast .U64 ev)
            (UScalar.cast .U64 src_sw) 0#u64
          have hb_ne64 : (UScalar.cast .U64 param_b).val ≠ 0 := by rw [u32_to_u64_val]; omega
          obtain ⟨r1, hr1, vr1⟩ := success (U64.rem_spec h1 (y := UScalar.cast .U64 param_b) hb_ne64)
          have hr1_u32 : r1.val < 2 ^ 32 := by
            have := Nat.mod_lt h1.val (show 0 < param_b.val by omega)
            have hb := param_b.hBounds; simp only [UScalarTy.U32_numBits_eq] at hb
            rw [vr1, u32_to_u64_val]; omega
          refine ⟨some (UScalar.cast .U32 r1), by simp only [lift, bind_ok, hh1, hr1], ?_⟩
          simp only [Option.map_some, Option.some.injEq]
          rw [u64_to_u32_val hr1_u32, vr1, u32_to_u64_val, vh1, tag_hop_val,
            u32_to_u64_val, u32_to_u64_val]; rfl
      · have hd' : dst_sw >= param_a := by scalar_tac
        have hnot : ¬ (src_sw.val < param_a.val ∧ dst_sw.val < param_a.val) := by omega
        simp only [hd', hnot, ↓reduceIte]; exact ⟨none, rfl, rfl⟩
    · have hs' : src_sw >= param_a := by scalar_tac
      have hnot : ¬ (src_sw.val < param_a.val ∧ dst_sw.val < param_a.val) := by omega
      simp only [hs', hnot, ↓reduceIte]; exact ⟨none, rfl, rfl⟩

/-- `spray::choice_to_rank` refines `SpraySpec.Fabric.choiceToRank`. -/
theorem choice_to_rank_refines (kind : spray.SprayFabricKind) (param_a param_b : U32)
    (mode : spray.SprayMode) (seed key : U64) (src_sw dst_sw choice : U32)
    (hp : ParamsMatch kind param_a param_b) (active : mode ≠ .Static) :
    ∃ r, spray.choice_to_rank kind param_a param_b mode seed key src_sw dst_sw choice = ok r ∧
      r.map (·.val) = (fabricOf kind param_a.val param_b.val).choiceToRank
        (modeToSpec mode) seed.val key.val src_sw.val dst_sw.val choice.val := by
  cases mode
  · obtain ⟨m, hm, vm⟩ := candidate_count_refines kind param_a param_b src_sw dst_sw hp
    unfold spray.choice_to_rank modeToSpec SpraySpec.Fabric.choiceToRank
    simp only [hm, bind_ok]
    by_cases hlt : choice.val < m.val
    · have hlt' : choice < m := by scalar_tac
      simp only [hlt', vm ▸ hlt, ↓reduceIte]; exact ⟨some choice, rfl, rfl⟩
    · have hge' : ¬ choice < m := by scalar_tac
      simp only [hge', vm ▸ hlt, ↓reduceIte]; exact ⟨none, rfl, rfl⟩
  · obtain ⟨m, hm, vm⟩ := candidate_count_refines kind param_a param_b src_sw dst_sw hp
    unfold spray.choice_to_rank modeToSpec SpraySpec.Fabric.choiceToRank
    simp only [hm, bind_ok]
    by_cases hlt : choice.val < m.val
    · have hlt' : choice < m := by scalar_tac
      simp only [hlt', vm ▸ hlt, ↓reduceIte]; exact ⟨some choice, rfl, rfl⟩
    · have hge' : ¬ choice < m := by scalar_tac
      simp only [hge', vm ▸ hlt, ↓reduceIte]; exact ⟨none, rfl, rfl⟩
  · exact ecmp_rank_refines kind param_a param_b seed key src_sw dst_sw choice hp
  · exact ecmp_rank_refines kind param_a param_b seed key src_sw dst_sw choice hp
  · exact False.elim (active rfl)

theorem static_no_spray (cfg : spray.SprayConfig) (static : cfg.mode = .Static)
    (kind : spray.SprayFabricKind) (a b m : U32) (seed key : U64) (src dst choice : U32) :
    spray.choice_domain cfg m = ok 0#u32 ∧
    spray.choice_to_rank kind a b cfg.mode seed key src dst choice = ok none := by
  simp [spray.choice_domain, spray.choice_to_rank, static]

/-- Physical link-table wiring predicate verified by `validate_fabric_links` for a `SprayFabric`:
maps every stored `LinkId` back to its directed `(Node × Node)` physical endpoint pair. -/
structure FabricWired (fabric : SprayFabric) (ep : event.LinkId → RailSpec.Node × RailSpec.Node) : Prop where
  params_match : ParamsMatch fabric.kind fabric.param_a fabric.param_b
  host_up_len : fabric.host_uplink.length = fabric.host_switch.length
  host_dn_len : fabric.host_downlink.length = fabric.host_switch.length
  host_leaves : ∀ h (hh : h < fabric.host_switch.length),
    (fabric.host_switch.val[h]'hh).val < fabric.param_a.val
  host_up_ep : ∀ h (hh : h < fabric.host_switch.length) (hu : h < fabric.host_uplink.length),
    ep (fabric.host_uplink.val[h]'hu) =
      (.host h, .switch (fabric.host_switch.val[h]'hh).val)
  host_down_ep : ∀ h (hh : h < fabric.host_switch.length) (hd : h < fabric.host_downlink.length),
    ep (fabric.host_downlink.val[h]'hd) =
      (.switch (fabric.host_switch.val[h]'hh).val, .host h)
  ft_cap : fabric.kind = .FatTree → fabric.param_a.val * fabric.param_b.val ≤ Usize.max
  ft_len_a : fabric.kind = .FatTree → fabric.link_a.length = fabric.param_a.val * fabric.param_b.val
  ft_len_b : fabric.kind = .FatTree → fabric.link_b.length = fabric.param_a.val * fabric.param_b.val
  ft_len_c : fabric.kind = .FatTree → fabric.link_c.length = fabric.param_a.val * fabric.param_b.val
  ft_len_d : fabric.kind = .FatTree → fabric.link_d.length = fabric.param_a.val * fabric.param_b.val
  ft_ep_a : fabric.kind = .FatTree → ∀ e g, e < fabric.param_a.val → g < fabric.param_b.val →
    ∀ (hi : e * fabric.param_b.val + g < fabric.link_a.length),
    ep (fabric.link_a.val[e * fabric.param_b.val + g]'hi) =
      (.switch e, .switch (fabric.param_a.val + (e / fabric.param_b.val) * fabric.param_b.val + g))
  ft_ep_b : fabric.kind = .FatTree → ∀ p g i,
    p < 2 * fabric.param_b.val → g < fabric.param_b.val → i < fabric.param_b.val →
    ∀ (hi : (p * fabric.param_b.val + g) * fabric.param_b.val + i < fabric.link_b.length),
    ep (fabric.link_b.val[(p * fabric.param_b.val + g) * fabric.param_b.val + i]'hi) =
      (.switch (fabric.param_a.val + p * fabric.param_b.val + g), .switch (p * fabric.param_b.val + i))
  ft_ep_c : fabric.kind = .FatTree → ∀ p g c,
    p < 2 * fabric.param_b.val → g < fabric.param_b.val → c < fabric.param_b.val →
    ∀ (hi : (p * fabric.param_b.val + g) * fabric.param_b.val + c < fabric.link_c.length),
    ep (fabric.link_c.val[(p * fabric.param_b.val + g) * fabric.param_b.val + c]'hi) =
      (.switch (fabric.param_a.val + p * fabric.param_b.val + g),
       .switch (2 * fabric.param_a.val + g * fabric.param_b.val + c))
  ft_ep_d : fabric.kind = .FatTree → ∀ g c p,
    g < fabric.param_b.val → c < fabric.param_b.val → p < 2 * fabric.param_b.val →
    ∀ (hi : (g * fabric.param_b.val + c) * (2 * fabric.param_b.val) + p < fabric.link_d.length),
    ep (fabric.link_d.val[(g * fabric.param_b.val + c) * (2 * fabric.param_b.val) + p]'hi) =
      (.switch (2 * fabric.param_a.val + g * fabric.param_b.val + c),
       .switch (fabric.param_a.val + p * fabric.param_b.val + g))
  rail_cap : fabric.kind = .Rail → fabric.param_a.val * fabric.param_b.val ≤ Usize.max
  rail_len_a : fabric.kind = .Rail → fabric.link_a.length = fabric.param_a.val * fabric.param_b.val
  rail_len_b : fabric.kind = .Rail → fabric.link_b.length = fabric.param_a.val * fabric.param_b.val
  rail_ep_a : fabric.kind = .Rail → ∀ s p,
    s < fabric.param_a.val → p < fabric.param_b.val →
    ∀ (hi : s * fabric.param_b.val + p < fabric.link_a.length),
    ep (fabric.link_a.val[s * fabric.param_b.val + p]'hi) =
      (.switch s, .switch (fabric.param_a.val + p))
  rail_ep_b : fabric.kind = .Rail → ∀ p d,
    p < fabric.param_b.val → d < fabric.param_a.val →
    ∀ (hi : p * fabric.param_a.val + d < fabric.link_b.length),
    ep (fabric.link_b.val[p * fabric.param_a.val + d]'hi) =
      (.switch (fabric.param_a.val + p), .switch d)

/-- Decoded physical link list of a `DecodedPath` (first `dp.len` entries). -/
def decodedLinks (dp : spray.DecodedPath) : List event.LinkId :=
  dp.links.val.take dp.len.val

private theorem decodedLinks_2 (a b c d e f : event.LinkId) :
    decodedLinks { links := Array.make 6#usize [a, b, c, d, e, f], len := 2#u8 } = [a, b] := rfl

private theorem decodedLinks_4 (a b c d e f : event.LinkId) :
    decodedLinks { links := Array.make 6#usize [a, b, c, d, e, f], len := 4#u8 } = [a, b, c, d] := rfl

private theorem decodedLinks_6 (a b c d e f : event.LinkId) :
    decodedLinks { links := Array.make 6#usize [a, b, c, d, e, f], len := 6#u8 } = [a, b, c, d, e, f] := rfl

private theorem ft_k_le_aw {a w : Nat} (hb1 : 1 ≤ w) (haeq : a = 2 * w * w) :
    2 * w ≤ a * w := by
  have h1 : 1 ≤ w * w := Nat.mul_pos hb1 hb1
  have h2 : 2 * w * 1 ≤ 2 * w * (w * w) := Nat.mul_le_mul_left (2 * w) h1
  rw [Nat.mul_one] at h2
  rw [haeq, Nat.mul_assoc]
  exact h2

/-- `spray::decode_path_links` refines `SpraySpec.Fabric.routeLinks` for every canonical rank. -/
theorem decode_path_links_refines (fabric : SprayFabric)
    (ep : event.LinkId → RailSpec.Node × RailSpec.Node)
    (hw : FabricWired fabric ep)
    (src_slot dst_slot : Usize) (rank : U32)
    (hs_slot : src_slot.val < fabric.host_switch.length)
    (hd_slot : dst_slot.val < fabric.host_switch.length) :
    ∃ res, spray.decode_path_links fabric src_slot dst_slot rank = ok res ∧
      res.map (fun dp => (decodedLinks dp).map ep) =
        (fabricOf fabric.kind fabric.param_a.val fabric.param_b.val).routeLinks
          src_slot.val dst_slot.val
          (fabric.host_switch.val[src_slot.val]'hs_slot).val
          (fabric.host_switch.val[dst_slot.val]'hd_slot).val
          rank.val := by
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
  unfold spray.decode_path_links
  simp only [h1, h2, h3, h4, ↓reduceIte, alloc.vec.Vec.index_slice_index, hsrc_sw, hdst_sw, hm, bind_ok]
  rw [hsrc_v, hdst_v]
  by_cases hrank : rank.val < m.val
  · have hrank' : ¬ rank >= m := by intro h; exact Nat.not_le.mpr hrank h
    obtain ⟨up, hup, vup⟩ := success (alloc.vec.Vec.index_usize_spec fabric.host_uplink src_slot hup_len)
    obtain ⟨down, hdown, vdown⟩ := success (alloc.vec.Vec.index_usize_spec fabric.host_downlink dst_slot hdn_len)
    simp only [hrank', ↓reduceIte, hup, hdown, bind_ok]
    have hep_up : ep up = (.host src_slot.val, .switch src_sw.val) := by
      rw [vup, ← hsrc_v]; exact hw.host_up_ep src_slot.val hs_slot hup_len
    have hep_down : ep down = (.switch dst_sw.val, .host dst_slot.val) := by
      rw [vdown, ← hdst_v]; exact hw.host_down_ep dst_slot.val hd_slot hdn_len
    by_cases hsame : src_sw.val = dst_sw.val
    · have hsame' : src_sw = dst_sw := (UScalar.eq_equiv _ _).mpr hsame
      simp only [hsame', ↓reduceIte]
      refine ⟨some _, rfl, ?_⟩
      unfold Fabric.routeLinks Fabric.switchPath fabricOf
      cases hkind : fabric.kind with
      | FatTree =>
        have hparams := hw.params_match; simp [ParamsMatch, hkind] at hparams
        have hleaves : ({ k := 2 * fabric.param_b.val } : FatTreeSpec.Tree).leaves = fabric.param_a.val := by
          rw [ft_tree_leaves]; omega
        have hrank0 : rank.val = 0 := by
          rw [vm, hkind] at hrank
          unfold fabricOf Fabric.candidateCount at hrank
          dsimp only at hrank
          rw [hleaves] at hrank
          simp [hd_leaf, hsame] at hrank; omega
        dsimp only
        simp only [hleaves, hd_leaf, and_self, hsame, hrank0, ↓reduceIte,
          Option.map_some, decodedLinks_2, List.map, RailSpec.links,
          RailSpec.hops, hep_up, hep_down, List.head?, List.getLast?, List.getLast_singleton,
          List.cons_append, List.nil_append]
      | Rail =>
        have hrank0 : rank.val = 0 := by
          rw [vm, hkind] at hrank
          unfold fabricOf Fabric.candidateCount at hrank
          dsimp only at hrank
          simp [hd_leaf, hsame] at hrank; omega
        dsimp only
        simp only [hd_leaf, and_self, hsame, hrank0, ↓reduceIte,
          Option.map_some, decodedLinks_2, List.map, RailSpec.links,
          RailSpec.hops, hep_up, hep_down, List.head?, List.getLast?, List.getLast_singleton,
          List.cons_append, List.nil_append]
    · have hsame' : src_sw ≠ dst_sw := fun h => hsame (congrArg UScalar.val h)
      simp only [hsame', ↓reduceIte]
      cases hkind : fabric.kind with
      | FatTree =>
        have hparams := hw.params_match; simp [ParamsMatch, hkind] at hparams
        obtain ⟨hb1, haeq, _⟩ := hparams
        have haw_max := hw.ft_cap hkind
        have hla := hw.ft_len_a hkind
        have hlb := hw.ft_len_b hkind
        have hlc := hw.ft_len_c hkind
        have hld := hw.ft_len_d hkind
        have hleaves : ({ k := 2 * fabric.param_b.val } : FatTreeSpec.Tree).leaves = fabric.param_a.val := by
          rw [ft_tree_leaves]; omega
        have hwidth : ({ k := 2 * fabric.param_b.val } : FatTreeSpec.Tree).width = fabric.param_b.val :=
          ft_tree_width fabric.param_b.val
        have hu_w := u32_to_usize_val fabric.param_b
        have hu_s := u32_to_usize_val src_sw
        have hu_d := u32_to_usize_val dst_sw
        have hu_r := u32_to_usize_val rank
        have hk_le : fabric.param_b.val * 2 ≤ Usize.max := by
          have := ft_k_le_aw hb1 haeq; omega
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
        have hd_recon : pd.val * fabric.param_b.val + di.val = dst_sw.val := by
          rw [vpd', vdi', Nat.mul_comm]; exact Nat.div_add_mod dst_sw.val fabric.param_b.val
        by_cases hpod : ps.val = pd.val
        · have hpod' : ps = pd := (UScalar.eq_equiv _ _).mpr hpod
          have hr_lt : rank.val < fabric.param_b.val := by
            rw [vm, hkind] at hrank
            unfold fabricOf Fabric.candidateCount at hrank
            dsimp only at hrank
            rw [hleaves, hwidth] at hrank
            have hp1 : ({ k := 2 * fabric.param_b.val } : FatTreeSpec.Tree).pod src_sw.val =
                ({ k := 2 * fabric.param_b.val } : FatTreeSpec.Tree).pod dst_sw.val := by
              unfold FatTreeSpec.Tree.pod; rw [hwidth]; omega
            simp [hs_leaf, hd_leaf, hsame, hp1] at hrank; exact hrank
          have hb1_lt : src_sw.val * fabric.param_b.val + rank.val < fabric.param_a.val * fabric.param_b.val :=
            mul_add_lt_mul hs_leaf hr_lt
          have hmid : ps.val * fabric.param_b.val + rank.val < fabric.param_a.val := by
            rw [haeq]; exact mul_add_lt_mul hps_lt hr_lt
          have hb2_lt : (ps.val * fabric.param_b.val + rank.val) * fabric.param_b.val + di.val <
              fabric.param_a.val * fabric.param_b.val := mul_add_lt_mul hmid hdi_lt
          have ha_le : fabric.param_a.val ≤ fabric.param_a.val * fabric.param_b.val :=
            Nat.le_mul_of_pos_right _ hb1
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
          obtain ⟨idx2, hidx2, vidx2⟩ := success (Usize.add_spec (x := i7) (y := di) (by
            rw [vi7, vi6, vi5, hu_w, hu_r]; omega))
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
          refine ⟨some { links := Array.make 6#usize [up, li, li1, down, 0#u64, 0#u64], len := 4#u8 }, ?_, ?_⟩
          · rw [hpod'] at hi5
            simp only [hpod', ↓reduceIte, bind_ok, hi4, hidx1, hi5, hi6, hi7, hidx2,
              hni1, hni2, hli, hli1]
          · unfold Fabric.routeLinks Fabric.switchPath fabricOf
            dsimp only
            have hp_eq : ({ k := 2 * fabric.param_b.val } : FatTreeSpec.Tree).pod src_sw.val =
                ({ k := 2 * fabric.param_b.val } : FatTreeSpec.Tree).pod dst_sw.val := by
              unfold FatTreeSpec.Tree.pod; rw [hwidth]; omega
            simp only [hleaves, hwidth, hs_leaf, hd_leaf, and_self, hsame,
              hp_eq, hr_lt, ↓reduceIte, Option.map_some, Option.some.injEq]
            have hep1 : ep li = (.switch src_sw.val, .switch (fabric.param_a.val + ps.val * fabric.param_b.val + rank.val)) := by
              rw [vli]
              have := hw.ft_ep_a hkind src_sw.val rank.val hs_leaf hr_lt (hidx1_eq ▸ hidx1_lt)
              simp only [hidx1_eq, vps'] at this ⊢; exact this
            have hep2 : ep li1 = (.switch (fabric.param_a.val + ps.val * fabric.param_b.val + rank.val), .switch dst_sw.val) := by
              rw [vli1]
              have := hw.ft_ep_b hkind ps.val rank.val di.val hps_lt hr_lt hdi_lt (hidx2_eq ▸ hidx2_lt)
              simp only [hidx2_eq, hpod, hd_recon] at this ⊢; exact this
            have hdiv_eq : src_sw.val / fabric.param_b.val = dst_sw.val / fabric.param_b.val := by omega
            simp only [decodedLinks_4, List.map, RailSpec.links, RailSpec.hops,
              FatTreeSpec.Tree.agg, FatTreeSpec.Tree.pod, hleaves, hwidth, hep_up, hep_down,
              hep1, hep2, vps', hdiv_eq, List.head?, List.getLast?, List.getLast_cons_cons,
              List.getLast_singleton, List.cons_append, List.nil_append]
        · have hpod' : ps ≠ pd := fun h => hpod (congrArg UScalar.val h)
          have hr_lt : rank.val < fabric.param_b.val * fabric.param_b.val := by
            rw [vm, hkind] at hrank
            unfold fabricOf Fabric.candidateCount at hrank
            dsimp only at hrank
            rw [hleaves, hwidth] at hrank
            have hp_ne : ({ k := 2 * fabric.param_b.val } : FatTreeSpec.Tree).pod src_sw.val ≠
                ({ k := 2 * fabric.param_b.val } : FatTreeSpec.Tree).pod dst_sw.val := by
              unfold FatTreeSpec.Tree.pod; rw [hwidth]; omega
            simp [hs_leaf, hd_leaf, hsame, hp_ne] at hrank; exact hrank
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
                fabric.param_a.val * fabric.param_b.val := by
              rw [haeq]; ring
            omega
          have hmid_pd : pd.val * fabric.param_b.val + g.val < fabric.param_a.val := by
            rw [haeq]; exact mul_add_lt_mul hpd_lt hg_lt
          have hb4_lt : (pd.val * fabric.param_b.val + g.val) * fabric.param_b.val + di.val <
              fabric.param_a.val * fabric.param_b.val := mul_add_lt_mul hmid_pd hdi_lt
          have ha_le : fabric.param_a.val ≤ fabric.param_a.val * fabric.param_b.val :=
            Nat.le_mul_of_pos_right _ hb1
          have hww_le : fabric.param_b.val * fabric.param_b.val ≤ fabric.param_a.val * fabric.param_b.val := by
            have : fabric.param_b.val * fabric.param_b.val ≤ fabric.param_a.val := by
              rw [haeq, Nat.mul_assoc]; omega
            omega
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
          refine ⟨some { links := Array.make 6#usize [up, li, li1, li2, li3, down], len := 6#u8 }, ?_, ?_⟩
          · simp only [hpod', ↓reduceIte, bind_ok, hg, hc, hi4, hidx1, hi5, hi6, hi7, hidx2,
              hi8, hi9, hi10, hidx3, hi11, hi12, hi13, hidx4, hni1, hni2, hni3, hni4,
              hli, hli1, hli2, hli3]
          · unfold Fabric.routeLinks Fabric.switchPath fabricOf
            dsimp only
            have hp_ne : ({ k := 2 * fabric.param_b.val } : FatTreeSpec.Tree).pod src_sw.val ≠
                ({ k := 2 * fabric.param_b.val } : FatTreeSpec.Tree).pod dst_sw.val := by
              unfold FatTreeSpec.Tree.pod; rw [hwidth]; omega
            simp only [hleaves, hwidth, hs_leaf, hd_leaf, and_self, hsame,
              hp_ne, hr_lt, ↓reduceIte, Option.map_some, Option.some.injEq]
            have hep1 : ep li = (.switch src_sw.val, .switch (fabric.param_a.val + ps.val * fabric.param_b.val + g.val)) := by
              rw [vli]
              have := hw.ft_ep_a hkind src_sw.val g.val hs_leaf hg_lt (hidx1_eq ▸ hidx1_lt)
              simp only [hidx1_eq, vps'] at this ⊢; exact this
            have hep2 : ep li1 = (.switch (fabric.param_a.val + ps.val * fabric.param_b.val + g.val),
                .switch (2 * fabric.param_a.val + g.val * fabric.param_b.val + c.val)) := by
              rw [vli1]
              have := hw.ft_ep_c hkind ps.val g.val c.val hps_lt hg_lt hc_lt (hidx2_eq ▸ hidx2_lt)
              simp only [hidx2_eq] at this ⊢; exact this
            have hep3 : ep li2 = (.switch (2 * fabric.param_a.val + g.val * fabric.param_b.val + c.val),
                .switch (fabric.param_a.val + pd.val * fabric.param_b.val + g.val)) := by
              rw [vli2]
              have := hw.ft_ep_d hkind g.val c.val pd.val hg_lt hc_lt hpd_lt (hidx3_eq ▸ hidx3_lt)
              simp only [hidx3_eq] at this ⊢; exact this
            have hep4 : ep li3 = (.switch (fabric.param_a.val + pd.val * fabric.param_b.val + g.val),
                .switch dst_sw.val) := by
              rw [vli3]
              have := hw.ft_ep_b hkind pd.val g.val di.val hpd_lt hg_lt hdi_lt (hidx4_eq ▸ hidx4_lt)
              simp only [hidx4_eq, hd_recon] at this ⊢; exact this
            simp only [decodedLinks_6, List.map, RailSpec.links, RailSpec.hops,
              FatTreeSpec.Tree.agg, FatTreeSpec.Tree.core, FatTreeSpec.Tree.pod, hleaves, hwidth,
              hep_up, hep_down, hep1, hep2, hep3, hep4, vps', vpd', vg', vc',
              List.head?, List.getLast?, List.getLast_cons_cons, List.getLast_singleton,
              List.cons_append, List.nil_append]
      | Rail =>
        have hparams := hw.params_match; simp [ParamsMatch, hkind] at hparams
        obtain ⟨ha1, hb1⟩ := hparams
        have hab_max := hw.rail_cap hkind
        have hla := hw.rail_len_a hkind
        have hlb := hw.rail_len_b hkind
        have hr_lt : rank.val < fabric.param_b.val := by
          rw [vm, hkind] at hrank
          unfold fabricOf Fabric.candidateCount at hrank
          dsimp only at hrank
          simp [hs_leaf, hd_leaf, hsame] at hrank; exact hrank
        have hu_a := u32_to_usize_val fabric.param_a
        have hu_b := u32_to_usize_val fabric.param_b
        have hu_s := u32_to_usize_val src_sw
        have hu_d := u32_to_usize_val dst_sw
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
        refine ⟨some { links := Array.make 6#usize [up, li, li1, down, 0#u64, 0#u64], len := 4#u8 }, ?_, ?_⟩
        · simp only [lift, bind_ok, ↓reduceIte, hi4, hidx1, hi5, hidx2, hni1, hni2, hli, hli1]
        · unfold Fabric.routeLinks Fabric.switchPath fabricOf
          dsimp only
          simp only [hs_leaf, hd_leaf, and_self, hsame, hr_lt, ↓reduceIte,
            Option.map_some, Option.some.injEq]
          have hep1 : ep li = (.switch src_sw.val, .switch (fabric.param_a.val + rank.val)) := by
            rw [vli]
            have := hw.rail_ep_a hkind src_sw.val rank.val hs_leaf hr_lt (hidx1_eq ▸ hidx1_lt)
            simp only [hidx1_eq] at this ⊢; exact this
          have hep2 : ep li1 = (.switch (fabric.param_a.val + rank.val), .switch dst_sw.val) := by
            rw [vli1]
            have := hw.rail_ep_b hkind rank.val dst_sw.val hr_lt hd_leaf (hidx2_eq ▸ hidx2_lt)
            simp only [hidx2_eq] at this ⊢; exact this
          simp only [decodedLinks_4, List.map, RailSpec.links, RailSpec.hops,
            hep_up, hep_down, hep1, hep2, List.head?, List.getLast?, List.getLast_cons_cons,
            List.getLast_singleton, List.cons_append, List.nil_append]
  · have hrank' : rank >= m := Nat.le_of_not_lt hrank
    simp only [hrank', ↓reduceIte]
    refine ⟨none, rfl, ?_⟩
    unfold Fabric.routeLinks Fabric.switchPath fabricOf
    cases hkind : fabric.kind with
    | FatTree =>
      have hparams := hw.params_match; simp [ParamsMatch, hkind] at hparams
      have hleaves : ({ k := 2 * fabric.param_b.val } : FatTreeSpec.Tree).leaves = fabric.param_a.val := by
        rw [ft_tree_leaves]; omega
      have hwidth : ({ k := 2 * fabric.param_b.val } : FatTreeSpec.Tree).width = fabric.param_b.val :=
        ft_tree_width fabric.param_b.val
      rw [vm, hkind] at hrank
      unfold fabricOf Fabric.candidateCount at hrank
      dsimp only at hrank ⊢
      rw [hleaves, hwidth] at hrank
      simp only [hleaves, hwidth, hs_leaf, hd_leaf, and_self, ↓reduceIte] at hrank ⊢
      split at hrank <;> rename_i hc1
      · simp only [hc1, ↓reduceIte]; split <;> [omega; rfl]
      · simp only [hc1, ↓reduceIte]
        split at hrank <;> rename_i hc2
        · simp only [hc2, ↓reduceIte]; split <;> [omega; rfl]
        · simp only [hc2, ↓reduceIte]; split <;> [omega; rfl]
    | Rail =>
      rw [vm, hkind] at hrank
      unfold fabricOf Fabric.candidateCount at hrank
      dsimp only at hrank ⊢
      simp only [hs_leaf, hd_leaf, and_self, ↓reduceIte] at hrank ⊢
      split at hrank <;> rename_i hc1
      · simp only [hc1, ↓reduceIte]; split <;> [omega; rfl]
      · simp only [hc1, ↓reduceIte]; split <;> [omega; rfl]

/-- Given the rank of the original choice, the extracted decoder takes exactly
the links of its feedback. The hash still sees the original endpoints. -/
theorem decode_reply_refines (fabric : SprayFabric)
    (ep : event.LinkId → RailSpec.Node × RailSpec.Node) (hw : FabricWired fabric ep)
    (src dst : Usize) (rank : U32)
    (hs : src.val < fabric.host_switch.length) (hd : dst.val < fabric.host_switch.length)
    {mode : SpraySpec.SprayMode} {seed key choice : Nat}
    (hr : (fabricOf fabric.kind fabric.param_a.val fabric.param_b.val).choiceToRank mode seed key
      (fabric.host_switch.val[src.val]'hs).val (fabric.host_switch.val[dst.val]'hd).val choice =
        some rank.val) :
    ∃ res, spray.decode_path_links fabric dst src rank = ok res ∧
      res.map (fun dp => (decodedLinks dp).map ep) =
        (fabricOf fabric.kind fabric.param_a.val fabric.param_b.val).feedbackLinks
          mode seed key src.val dst.val (fabric.host_switch.val[src.val]'hs).val
          (fabric.host_switch.val[dst.val]'hd).val choice := by
  rw [feedbackLinks_of_rank src.val dst.val hr]
  exact decode_path_links_refines fabric ep hw dst src rank hd hs

end SprayProof
