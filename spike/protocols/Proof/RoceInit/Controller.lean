import Proof.RoceInit.Funs
import LeanGuard.Days.Dcqcn.Semantics
import LeanGuard.Days.Roce.Semantics

namespace RoceInitProof

open Aeneas Aeneas.Std Result RustRoceInit.scenario.compile
open RustRoceInit.days_executor RustRoceInit.days_executor.dcqcn
open LeanGuard.Days.Dcqcn

/- Same projections as the DCQCN spike, on the controller types
   reached through the scenario compiler in this extraction. -/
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

/-- Validation accepts exactly the reference configurations. On success the
    generated constructor stores the input unchanged and starts pristine. -/
private theorem new_refines (c : DcqcnControllerConfig) :
    if validConfig (cfg c) then
      ∃ s, DcqcnController.new c = ok (.Ok s) ∧ s.config = c ∧ state s = pristine (cfg c)
    else ∃ e, DcqcnController.new c = ok (.Err e) := by
  have h := validate_refines c
  split
  · rename_i hc
    rw [ite_eq_left hc] at h
    obtain ⟨s, hp, hs, he⟩ := pristine_refines c
    refine ⟨s, ?_, hs, he⟩
    simp [DcqcnController.new, h, hp, core.result.Result.Insts.CoreOpsTry.branch]
  · rename_i hc
    rw [ite_eq_right hc] at h
    obtain ⟨e, he⟩ := h
    simp [DcqcnController.new, he, core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from]

def keyConfig (k : DcqcnTrafficKey) : DcqcnControllerConfig :=
  ⟨k.initial_rate_bps, k.minimum_rate_bps, k.maximum_rate_bps, k.additive_rate_bps,
    k.hyper_rate_bps, k.g_q63, k.alpha_interval_ns, k.decrease_interval_ns,
    k.increase_interval_ns, k.fast_recovery_steps, k.clamp_target_rate⟩

def fixedConfig (rate : U64) : DcqcnControllerConfig :=
  ⟨rate, rate, rate, 0#u64, 0#u64, 0#u64, core.num.U64.MAX, core.num.U64.MAX,
    core.num.U64.MAX, 0#u32, false⟩

theorem fixed_rate_refines (rate : U64) :
    ∃ c, DcqcnController.fixed_rate rate = ok c ∧
      c.config = fixedConfig rate ∧ state c = pristine (cfg c.config) ∧
      (c.config.validate = ok (.Ok ()) ↔ 3 ≤ rate.val) := by
  obtain ⟨c, hc, hcfg, hs⟩ := pristine_refines (fixedConfig rate)
  refine ⟨c, hc, hcfg, by rw [hs, hcfg], ?_⟩
  rw [hcfg]
  have hv : validConfig (cfg (fixedConfig rate)) = true ↔ 3 ≤ rate.val := by
    simp [validConfig, cfg, fixedConfig, u64_le, alphaOne]
    intro _
    decide
  have h := validate_refines (fixedConfig rate)
  rw [← hv]
  split at h
  · simp [*]
  · obtain ⟨e, he⟩ := h
    simp [*]

/-- The DCQCN arm forwards its configured interval. The caller's validation
    is precisely what keeps the expect call from panicking. -/
theorem dcqcn_pacer_refines (r : RoceTrafficKey) (t : TrafficKey) (rate : U64)
    (k : DcqcnTrafficKey) (h : r.control = .Dcqcn k) :
    if validConfig (cfg (keyConfig k)) then
      ∃ p, roce_pacer r t rate = ok (.Ok p) ∧ p.controller.config = keyConfig k ∧
        state p.controller = pristine (cfg (keyConfig k)) ∧
        p.interval_ns = k.pacing_interval_ns ∧ p.congestion_control = .Dcqcn
    else roce_pacer r t rate = fail .panic := by
  have hnew := new_refines (keyConfig k)
  have lowered : dcqcn_controller_config k = ok (keyConfig k) := rfl
  split
  · rename_i hv
    rw [ite_eq_left hv] at hnew
    obtain ⟨s, hs, hc, hp⟩ := hnew
    simp [roce_pacer, h, lowered_dcqcn_controller, lowered, hs, core.result.Result.expect, hc, hp]
  · rename_i hv
    rw [ite_eq_right hv] at hnew
    obtain ⟨e, he⟩ := hnew
    simp [roce_pacer, h, lowered_dcqcn_controller, lowered, he, core.result.Result.expect]

end RoceInitProof
