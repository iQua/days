import Proof.DcqcnHost.New
import Proof.DcqcnHost.Materialize
import Proof.DcqcnHost.Validity

namespace DcqcnHostProof

open Aeneas Aeneas.Std Result RustDcqcnHost.dcqcn LeanGuard.Days.Dcqcn

theorem rate_floor_refines (c : DcqcnControllerConfig) :
    ∃ f, dcqcn_rate_floor_bps c.minimum_rate_bps = ok f ∧ f.val = rateFloor (cfg c) := by
  let x := core.num.U64.saturating_sub c.minimum_rate_bps 1#u64
  have h : x.val = c.minimum_rate_bps.val - 1 := by
    have := U64.le_max c.minimum_rate_bps
    simp only [x, core.num.U64.saturating_sub, UScalar.saturating_sub, UScalar.val,
      BitVec.toNat_ofNat, UScalarTy.U64_numBits_eq, Nat.zero_max]
    exact Nat.mod_eq_of_lt (by omega)
  obtain ⟨d, ed, vd⟩ := UScalar.div_spec x (y := 2#u64) (by decide)
  change d.val = x.val / 2 at vd
  have bound : (2#u64).val * d.val ≤ U64.max := by
    have := U64.le_max x
    rw [U64.max_eq]
    change 2 * d.val ≤ _
    omega
  obtain ⟨f, ef, vf⟩ := success (U64.mul_spec bound)
  refine ⟨f, ?_, ?_⟩
  · simp only [dcqcn_rate_floor_bps, lift, bind_ok, ed, ef, x]
  · rw [vf, vd, h]; rfl

private theorem ne_spec (s t : DcqcnController) (hc : t.config = s.config) :
    core.cmp.PartialEq.ne.trait_default DcqcnController.Insts.CoreCmpPartialEqDcqcnController s t =
      ok (decide (state s ≠ state t)) := by
  simp [core.cmp.PartialEq.ne.trait_default, core.cmp.PartialEq.ne.default,
    DcqcnController.Insts.CoreCmpPartialEqDcqcnController.eq,
    DcqcnControllerConfig.Insts.CoreCmpPartialEqDcqcnControllerConfig.eq, hc,
    state, State.mk.injEq, UScalar.eq_equiv]
  split_ifs <;> simp_all

theorem applied_rate_change_refines (a : DcqcnAdvance) :
    a.applied_rate_change = ok (decide (0 < (counts a).increaseFires + (counts a).decreaseCuts)) := by
  simp only [show 0 < (counts a).increaseFires + (counts a).decreaseCuts ↔
    (counts a).increaseFires ≠ 0 ∨ (counts a).decreaseCuts ≠ 0 by omega]
  simp [DcqcnAdvance.applied_rate_change, counts, UScalar.eq_equiv]
  split <;> simp_all
  apply Bool.eq_iff_iff.mpr
  simp [UScalar.eq_equiv]

/-- The method itself omits the two rate checks made by the caller. -/
private def headerValid (s : DcqcnController) : Prop :=
  validConfig (cfg s.config) = true ∧ s.alpha_q63.val ≤ alphaOne ∧
  s.stage.val ≤ s.config.fast_recovery_steps.val + 1 ∧
  (s.armed = true ∨ state s = pristine (cfg s.config))

private theorem validate_state_ok (s : DcqcnController) :
    s.validate_state = ok (.Ok ()) ↔ headerValid s := by
  have h := validate_refines s.config
  unfold headerValid DcqcnController.validate_state
  by_cases hv : validConfig (cfg s.config) = true
  case neg =>
    rw [ite_eq_right hv] at h
    obtain ⟨e, he⟩ := h
    simp [he, hv, core.result.Result.map_err, core.result.Result.Insts.CoreOpsTry.branch,
      DcqcnController.validate_state.closure.Insts.CoreOpsFunctionFnOnceTupleDcqcnArithmeticErrorShared1Str.call_once,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from]
  rw [ite_eq_left hv] at h
  obtain ⟨p, hp, hc, hs⟩ := pristine_refines s.config
  obtain ⟨_, _, _, _, hstep⟩ := config_bounds hv
  have bound : s.config.fast_recovery_steps.val + (1#u32).val ≤ U32.max := by
    rw [U32.max_eq]
    change _ + 1 ≤ _
    omega
  obtain ⟨n, hn, vn⟩ := success (U32.add_spec bound)
  simp [h, hv, core.result.Result.map_err, core.result.Result.Insts.CoreOpsTry.branch,
    alpha_one_eq, hn, hp, ne_spec s p hc, hs, gt_iff_lt, UScalar.lt_equiv, vn, alphaOne]
  split_ifs <;> simp_all

/-- The tests in executor/src/validate.rs:2581–2591. The method and rate
    floor are extracted. The pair of inclusive ranges is stated here. -/
def imageAccepted (s : DcqcnController) : Prop :=
  s.validate_state = ok (.Ok ()) ∧
  ∃ f, dcqcn_rate_floor_bps s.config.minimum_rate_bps = ok f ∧
    f ≤ s.current_rate_bps ∧ s.current_rate_bps ≤ s.config.maximum_rate_bps ∧
    f ≤ s.target_rate_bps ∧ s.target_rate_bps ≤ s.config.maximum_rate_bps

theorem image_accepted_iff (s : DcqcnController) :
    imageAccepted s ↔ validConfig (cfg s.config) = true ∧
      validState (cfg s.config) (state s) = true := by
  obtain ⟨f, hf, hv⟩ := rate_floor_refines s.config
  simp only [imageAccepted, validate_state_ok, headerValid, hf, validState, Bool.and_eq_true,
    Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq, UScalar.le_equiv]
  simp [hv, cfg, state, u64_le]
  grind only

theorem fixed_rate_valid (r : U64) (h : 3 ≤ r.val) :
    ∃ s, DcqcnController.fixed_rate r = ok s ∧ s.current_rate_bps = r ∧
      imageAccepted s ∧ s.due_ns = ok core.num.U64.MAX := by
  simp only [DcqcnController.fixed_rate, DcqcnController.pristine, alpha_one_eq, bind_ok]
  refine ⟨_, rfl, rfl, (image_accepted_iff _).mpr ?_, ?_⟩
  · have init (c : Config) (hc : validConfig c = true) := And.intro hc (pristine_valid hc)
    apply init
    simp only [validConfig, Bool.and_eq_true, decide_eq_true_eq]
    simp only [cfg, max_val]
    simp [h, u64_le]
    decide
  · simp [DcqcnController.due_ns]

end DcqcnHostProof
