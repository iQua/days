import Proof.DcqcnHost.Bridge

namespace DcqcnHostProof

open Aeneas Aeneas.Std Result RustDcqcnHost.dcqcn LeanGuard.Days.Dcqcn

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

/-- Validation accepts exactly the reference configurations. On success the
    generated constructor stores the input unchanged and starts pristine. -/
theorem new_refines (c : DcqcnControllerConfig) :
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

end DcqcnHostProof
