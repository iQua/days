import Proof.Dcqcn.Materialize

/-! A queue pair's controller passes image validation only if its configuration and
state satisfy the controller specification, including both rate bounds. -/

namespace DcqcnProof

open Aeneas Aeneas.Std Result RustTime RustTime.dcqcn RustTime.image LeanGuard.Days.Dcqcn

theorem validate_refines (c : DcqcnControllerConfig) :
    if validConfig (cfg c) then c.validate = ok (.Ok ())
    else ∃ e, c.validate = ok (.Err e) := by
  have hmax : core.num.U32.MAX.val = 2 ^ 32 - 1 := rfl
  have hsteps := U32.le_max c.fast_recovery_steps
  simp [validConfig, cfg, u64_le, alphaOne, DcqcnControllerConfig.validate,
    DcqcnArithmeticError.InvalidConfiguration.constructor, alpha_one_eq, gt_iff_lt,
    UScalar.eq_equiv, hmax]
  split_ifs <;> first | rfl | exact ⟨_, rfl⟩ | grind only

theorem pristine_refines (c : DcqcnControllerConfig) :
    ∃ s, DcqcnController.pristine c = ok s ∧ s.config = c ∧ state s = pristine (cfg c) := by
  simp only [DcqcnController.pristine, alpha_one_eq, bind_ok]
  exact ⟨_, rfl, rfl, rfl⟩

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

theorem controller_state_ok (s : DcqcnController)
    (h : validate.dcqcn.controller_state s = ok (.Ok ())) :
    validConfig (cfg s.config) = true ∧ validState (cfg s.config) (state s) = true := by
  unfold validate.dcqcn.controller_state at h
  cases e : s.validate_state with
  | div | vis => simp [e] at h
  | ret r =>
  replace e : s.validate_state = ok r := e
  cases r with
  | Err _ =>
    simp [e, core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from] at h
  | Ok u =>
  have hv := (validate_state_ok s).mp e
  obtain ⟨f, hf, vf⟩ := rate_floor_refines s.config
  simp only [e, core.result.Result.Insts.CoreOpsTry.branch, bind_ok, hf,
    gt_iff_lt, UScalar.lt_equiv, vf] at h
  simp only [validState, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq,
    decide_eq_true_eq]
  split_ifs at h <;> simp at h
  simp [headerValid, state, u64_le] at hv ⊢
  simp only [cfg] at *
  grind only

end DcqcnProof
