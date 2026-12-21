import Proof.Roce.Stability
import Proof.Roce.Admission

/-! Actual controller checks preceding the sender decision. The rates
check in the shared image validator can only narrow this domain.
Transport needs a positive maximum, a legal alpha, and a pristine
reaction point until the first CE echo. -/

namespace RoceProof

open Aeneas Aeneas.Std Result Protocols RustTime RustTime.image RustTime.validate RustTime.dcqcn
open DcqcnProof LeanGuard.Days.Dcqcn
open PfcControl.Grid (senderConfig senderState)

private theorem u64_le (x : U64) : x.val ≤ maxU64 := U64.le_max x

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

theorem controller_ready (r : RoceGenerator)
    (mode : qp.mode r = ok (.Ok ())) (config : r.controller.config.validate = ok (.Ok ()))
    (check : r.controller.validate_state = ok (.Ok ())) : Ready r := by
  obtain ⟨alpha, _, dormant⟩ := checked_state r.controller config check
  refine ⟨(checked_config _).mp config, alpha, dormant, ?_⟩
  intro off
  have fixed : r.congestion_control = .None := by
    cases hr : r.congestion_control <;> simp [enabled, senderConfig, hr] at off ⊢
  have state := ((mode_refines r).mp mode fixed).1
  exact congrArg State.armed state

/-- The complete set of local successful validation calls, for arbitrary
table implementations returning the inventory of this owner. -/
theorem validated_pair {T B R P : Type}
    (ft : core.ops.function.FnOnce T (Option U64) Usize) (fb : core.ops.function.FnOnce B Unit Bool)
    (fr : core.ops.function.Fn R (Option U64) U64)
    (fp : core.ops.function.FnOnce P Unit (Option RoceReceiverState))
    (g : FlowGeneratorState) (r : RoceGenerator) (i : Inventory) (ticks : T) (block : B)
    (timers : R) (peer : P)
    (clock : ft.call_once ticks (Inventory.departure g r) = ok (i.ticks (Inventory.departure g r)))
    (link : fb.call_once block () = ok i.blocked)
    (rt : ∀ t, fr.call timers t = ok (i.timers t))
    (other : fp.call_once peer () = ok i.peer)
    (mode : qp.mode r = ok (.Ok ())) (config : r.controller.config.validate = ok (.Ok ()))
    (check : r.controller.validate_state = ok (.Ok ()))
    (h : qp.validate_sender ft fb fr fp g r i.gated i.stop i.first i.resident ticks block timers
      i.reverse peer = ok (.Ok ())) : Ready r ∧ Admitted g r i := by
  have v := controller_ready r mode config check
  exact ⟨v, admission_refines ft fb fr fp g r i ticks block timers peer clock link rt other
    v.maximum v.rates.2 h⟩

end RoceProof
