import Proof.Dcqcn.Bridge
import Proof.Roce.Cadence
import Proof.Roce.Rate

/-!
# The controller in the first state of a run

The validator checks the configuration and the state of each controller. A sender without congestion control has the inert
controller of its fixed rate, and a sender of a stage that has not started has a fresh one.
-/

namespace RoceProof

open Aeneas Aeneas.Std Result RustTime RustTime.image RustTime.validate RustTime.dcqcn
open LeanGuard.Days LeanGuard.Days.Roce
open DcqcnProof LeanGuard.Days.Dcqcn

theorem rejectL {α ε : Type} (p : Prop) [Decidable p] (e : ε)
    (m : Result (core.result.Result α ε)) (v : α) :
    (if p then ok (core.result.Result.Err e) else m) = ok (.Ok v) ↔
      ¬p ∧ m = ok (.Ok v) := by
  split <;> simp_all

theorem rejectR {α ε : Type} (p : Prop) [Decidable p] (e : ε)
    (m : Result (core.result.Result α ε)) (v : α) :
    (if p then m else ok (core.result.Result.Err e)) = ok (.Ok v) ↔
      p ∧ m = ok (.Ok v) := by
  split <;> simp_all

private theorem config_eq (x y : DcqcnControllerConfig) :
    ∃ b, DcqcnControllerConfig.Insts.CoreCmpPartialEqDcqcnControllerConfig.eq x y = ok b ∧
      (b = true ↔ cfg x = cfg y) := by
  simp only [DcqcnControllerConfig.Insts.CoreCmpPartialEqDcqcnControllerConfig.eq, RoceProof.branch]
  refine ⟨_, rfl, ?_⟩
  simp [cfg, UScalar.eq_equiv]

theorem controller_diff (x y : DcqcnController) :
    ∃ b, core.cmp.PartialEq.ne.trait_default DcqcnController.Insts.CoreCmpPartialEqDcqcnController
      x y = ok b ∧ (b = false ↔ state x = state y ∧ cfg x.config = cfg y.config) := by
  obtain ⟨b, hb, vb⟩ := config_eq x.config y.config
  simp only [core.cmp.PartialEq.ne.trait_default, core.cmp.PartialEq.ne.default,
    DcqcnController.Insts.CoreCmpPartialEqDcqcnController.eq, hb, RoceProof.branch, bind_tc_ok]
  refine ⟨_, rfl, ?_⟩
  simp [vb, state, UScalar.eq_equiv, and_assoc]

theorem pristine_refines (c : DcqcnControllerConfig) :
    ∃ d, DcqcnController.pristine c = ok d ∧ d.config = c ∧ state d = pristine (cfg c) := by
  simp only [DcqcnController.pristine, alpha_one_eq, bind_ok]
  exact ⟨_, rfl, rfl, rfl⟩

theorem fixed_refines (rate : U64) :
    ∃ d, DcqcnController.fixed_rate rate = ok d ∧ cfg d.config = RoceSpec.inert rate.val ∧
      state d = pristine (RoceSpec.inert rate.val) := by
  simp only [DcqcnController.fixed_rate, DcqcnController.pristine, alpha_one_eq, bind_ok]
  exact ⟨_, rfl, rfl, rfl⟩

/-- A sender without DCQCN has the inert controller of its rate, and no variable window. With NSCC it has no other window at all. -/
theorem mode_refines (r : RoceGenerator) :
    qp.mode r = ok (.Ok ()) ↔
      (r.congestion_control ≠ .Dcqcn →
        state r.controller = pristine (RoceSpec.inert r.controller.config.initial_rate_bps.val) ∧
        cfg r.controller.config = RoceSpec.inert r.controller.config.initial_rate_bps.val ∧
        r.variable_window = false) ∧
      (r.congestion_control = .Nscc → r.window_bytes = 0#u64) := by
  obtain ⟨d, hd, config, value⟩ := fixed_refines r.controller.config.initial_rate_bps
  obtain ⟨b, hb, vb⟩ := controller_diff r.controller d
  cases control : r.congestion_control <;>
    simp [qp.mode, control, RoceCongestionControl.Insts.CoreCmpPartialEqRoceCongestionControl.eq,
      RoceCongestionControl.read_discriminant, hd, hb, rejectL, vb, config, value, and_assoc]
  intros
  rw [UScalar.eq_equiv, show (0#u64).val = 0 by simp]

private theorem u64_le (x : U64) : x.val ≤ Dcqcn.maxU64 := U64.le_max x

theorem checked_config (c : DcqcnControllerConfig) :
    c.validate = ok (.Ok ()) ↔ validConfig (cfg c) = true := by
  have hmax : core.num.U32.MAX.val = 2 ^ 32 - 1 := rfl
  have hsteps := U32.le_max c.fast_recovery_steps
  simp [validConfig, cfg, u64_le, alphaOne, DcqcnControllerConfig.validate,
    DcqcnArithmeticError.InvalidConfiguration.constructor, alpha_one_eq, gt_iff_lt,
    UScalar.eq_equiv, hmax]
  split_ifs <;> simp <;> grind

theorem checked_state (c : DcqcnController)
    (config : c.config.validate = ok (.Ok ())) (check : c.validate_state = ok (.Ok ())) :
    c.alpha_q63.val ≤ alphaOne ∧ c.stage.val ≤ c.config.fast_recovery_steps.val + 1 ∧
    (c.armed = false → state c = pristine (cfg c.config)) := by
  have steps := of_decide_eq_true (Bool.and_eq_true_iff.mp ((checked_config _).mp config)).2
  change c.config.fast_recovery_steps.val < 2 ^ 32 - 1 at steps
  have room : c.config.fast_recovery_steps.val + (1#u32).val ≤ U32.max := by
    simp [U32.max_eq]
    omega
  obtain ⟨stage, add, value⟩ := Protocols.success (U32.add_spec room)
  obtain ⟨d, initial, same, start⟩ := pristine_refines c.config
  obtain ⟨different, compare, eq⟩ := controller_diff c d
  simp only [DcqcnController.validate_state, config, core.result.Result.map_err,
    core.result.Result.Insts.CoreOpsTry.branch, bind_ok, alpha_one_eq, add, initial, compare,
    rejectL, gt_iff_lt, UScalar.lt_equiv, value] at check
  cases armed : c.armed <;> simp [armed, eq, start, same, alphaOne] at check ⊢ <;> grind

/-- **The controller of every sender in an accepted image is valid.** -/
theorem controller_ready {r : RoceGenerator} (mode : qp.mode r = ok (.Ok ()))
    (config : r.controller.config.validate = ok (.Ok ())) (check : r.controller.validate_state = ok (.Ok ())) :
    Ready r := by
  obtain ⟨alpha, _, dormant⟩ := checked_state r.controller config check
  refine ⟨(checked_config _).mp config, alpha, dormant, fun off => ?_⟩
  have fixed : r.congestion_control ≠ .Dcqcn := by
    cases hr : r.congestion_control <;> simp [enabled, senderConfig, hr] at off ⊢
  exact congrArg State.armed (((mode_refines r).mp mode).1 fixed).1

end RoceProof
