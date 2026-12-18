import Proof.RoceState.Funs
import Proof.Words
import LeanGuard.Days.Dcqcn.Semantics

namespace RoceStateProof

open Aeneas Aeneas.Std Result Protocols RustRoceState RustRoceState.dcqcn
open LeanGuard.Days.Dcqcn

/- Reuse the DCQCN spike's word projections and local lemmas on the
   types extracted through the validator. Here the inclusive range
   tests and their enclosing Rust function are also extracted. -/
def cfg (c : DcqcnControllerConfig) : Config where
  initialRateBps := c.initial_rate_bps.val
  minimumRateBps := c.minimum_rate_bps.val
  maximumRateBps := c.maximum_rate_bps.val
  additiveRateBps := c.additive_rate_bps.val
  hyperRateBps := c.hyper_rate_bps.val
  gQ63 := c.g_q63.val
  alphaIntervalNs := c.alpha_interval_ns.val
  decreaseIntervalNs := c.decrease_interval_ns.val
  increaseIntervalNs := c.increase_interval_ns.val
  fastRecoverySteps := c.fast_recovery_steps.val
  clampTargetRate := c.clamp_target_rate

def state (s : DcqcnController) : State where
  alphaQ63 := s.alpha_q63.val
  currentRateBps := s.current_rate_bps.val
  targetRateBps := s.target_rate_bps.val
  nextAlphaNs := s.next_alpha_ns.val
  nextDecreaseNs := s.next_decrease_ns.val
  nextIncreaseNs := s.next_increase_ns.val
  stage := s.stage.val
  armed := s.armed
  alphaPending := s.alpha_pending
  decreasePending := s.decrease_pending
  increaseArmed := s.increase_armed

private theorem u64_le (x : U64) : x.val ≤ maxU64 := U64.le_max x

private theorem alpha_one_eq : DCQCN_ALPHA_ONE = ok (9223372036854775808#u64) := by
  unfold DCQCN_ALPHA_ONE
  rfl

private theorem validate_refines (c : DcqcnControllerConfig) :
    if validConfig (cfg c) then c.validate = ok (.Ok ())
    else ∃ e, c.validate = ok (.Err e) := by
  have hmax : core.num.U32.MAX.val = 2 ^ 32 - 1 := rfl
  have hsteps := U32.le_max c.fast_recovery_steps
  simp [validConfig, cfg, u64_le, alphaOne, DcqcnControllerConfig.validate,
    DcqcnArithmeticError.InvalidConfiguration.constructor, alpha_one_eq, gt_iff_lt,
    UScalar.eq_equiv, hmax]
  split_ifs <;> first | rfl | exact ⟨_, rfl⟩ | grind only

private theorem pristine_refines (c : DcqcnControllerConfig) :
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
  obtain ⟨d, ed, vd⟩ := success (U64.div_spec x (y := 2#u64) (by decide))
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

theorem contains_refines (lo hi x : U64) (exhausted : Bool) :
    core.ops.range.RangeInclusive.contains core.cmp.PartialOrdU64 core.cmp.PartialOrdU64
      core.cmp.PartialOrdU64 ⟨lo, hi, exhausted⟩ x =
      ok (!exhausted && lo.val ≤ x.val && x.val ≤ hi.val) := by
  simp [core.ops.range.RangeInclusive.contains, core.ops.range.RangeBounds.contains.default,
    core.ops.range.RangeInclusive.Insts.CoreOpsRangeRangeBounds.start_bound,
    core.ops.range.RangeInclusive.Insts.CoreOpsRangeRangeBounds.end_bound,
    liftFun2, core.cmp.impls.PartialOrdU64.le, core.cmp.impls.PartialOrdU64.lt]
  cases exhausted <;> split_ifs <;> simp_all

/-- The controller method checks its header before its caller checks
    the two rates. Preserve the exact order and text of the diagnostics. -/
def header (c : Config) (s : State) : core.result.Result Unit Str :=
  if validConfig c then
    if s.alphaQ63 > alphaOne then .Err (toStr "has a DCQCN alpha above one")
    else if s.stage > c.fastRecoverySteps + 1 then
      .Err (toStr "has a DCQCN stage above fast_recovery_times + 1")
    else if s.armed ∨ s = pristine c then .Ok ()
    else .Err (toStr "has a DCQCN controller that moved before its first feedback")
  else .Err (toStr "has an invalid DCQCN configuration")

def controllerCheck (c : Config) (s : State) : core.result.Result Unit Str :=
  match header c s with
  | .Err e => .Err e
  | .Ok _ =>
    if rateFloor c ≤ s.currentRateBps ∧ s.currentRateBps ≤ c.maximumRateBps ∧
        rateFloor c ≤ s.targetRateBps ∧ s.targetRateBps ≤ c.maximumRateBps then .Ok ()
    else .Err (toStr "has a DCQCN rate outside the controller's reachable range")

theorem header_refines (s : DcqcnController) :
    s.validate_state = ok (header (cfg s.config) (state s)) := by
  have h := validate_refines s.config
  unfold header DcqcnController.validate_state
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
  have hstep : s.config.fast_recovery_steps.val < 2 ^ 32 - 1 := by
    simp only [validConfig, Bool.and_eq_true, decide_eq_true_eq] at hv
    exact hv.2
  have bound : s.config.fast_recovery_steps.val + (1#u32).val ≤ U32.max := by
    rw [U32.max_eq]
    change _ + 1 ≤ _
    omega
  obtain ⟨n, hn, vn⟩ := success (U32.add_spec bound)
  simp [h, hv, core.result.Result.map_err, core.result.Result.Insts.CoreOpsTry.branch,
    alpha_one_eq, hn, hp, ne_spec s p hc, hs, gt_iff_lt, UScalar.lt_equiv, vn, alphaOne,
    show (state s).alphaQ63 = s.alpha_q63.val by rfl, show (state s).stage = s.stage.val by rfl,
    show (cfg s.config).fastRecoverySteps = s.config.fast_recovery_steps.val by rfl,
    show (state s).armed = s.armed by rfl]
  split_ifs <;> simp_all

theorem controller_check_refines (s : DcqcnController) :
    validate.validate_dcqcn_controller_state s =
      ok (controllerCheck (cfg s.config) (state s)) := by
  obtain ⟨floor, hf, vf⟩ := rate_floor_refines s.config
  simp only [validate.validate_dcqcn_controller_state, header_refines, controllerCheck, bind_ok]
  cases header (cfg s.config) (state s) with
  | Err e =>
    simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, core.convert.FromSame.from]
  | Ok u =>
    simp [core.result.Result.Insts.CoreOpsTry.branch, hf, core.ops.range.RangeInclusive.new,
      contains_refines, vf, cfg, state]
    split_ifs <;> grind only

/-- The validator as called on RoCE and DCQCN generator images accepts
    exactly LeanGuard's valid controller configurations and states. -/
theorem controller_accepted_iff (s : DcqcnController) :
    validate.validate_dcqcn_controller_state s = ok (.Ok ()) ↔
      validConfig (cfg s.config) = true ∧ validState (cfg s.config) (state s) = true := by
  rw [controller_check_refines]
  simp only [controllerCheck, header, validState, Bool.and_eq_true, Bool.or_eq_true,
    beq_iff_eq, decide_eq_true_eq]
  simp [state, u64_le]
  split_ifs <;> grind only

theorem controller_rejected_iff (s : DcqcnController) :
    (∃ e, validate.validate_dcqcn_controller_state s = ok (.Err e)) ↔
      validConfig (cfg s.config) = false ∨ validState (cfg s.config) (state s) = false := by
  have h := not_congr (controller_accepted_iff s)
  rw [controller_check_refines] at h ⊢
  simp only [not_and_or, Bool.not_eq_true] at h
  rw [← h]
  cases controllerCheck (cfg s.config) (state s) <;> simp

/-- The inert controller created for a fixed-rate queue pair passes
    the image validator exactly from three bits per second onward. -/
theorem fixed_rate_image (rate : U64) :
    ∃ s, DcqcnController.fixed_rate rate = ok s ∧
      validate.validate_dcqcn_controller_state s =
        if 3 ≤ rate.val then ok (.Ok ())
        else ok (.Err (toStr "has an invalid DCQCN configuration")) := by
  simp only [DcqcnController.fixed_rate, DcqcnController.pristine, alpha_one_eq, bind_ok]
  refine ⟨_, rfl, ?_⟩
  rw [controller_check_refines]
  have floor : 2 * ((rate.val - 1) / 2) ≤ rate.val := by omega
  have top : 0 < U64.rMax ∧ U64.rMax ≤ maxU64 := by decide
  simp [controllerCheck, header, validConfig, cfg, state, pristine, rateFloor, floor,
    u64_le, alphaOne, top.1, top.2]
  by_cases hr : 3 ≤ rate.val <;> simp [hr]

end RoceStateProof
