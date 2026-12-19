import Proof.Time.Funs
import LeanGuard.Days.TailDropEventLog

namespace TailDropProof

open Aeneas Aeneas.Std Result RustTime.scalar

/-- The packet-limit branch of TailDropEventLog.checkRows, including the
    earlier error on an unrepresentable waiting-packet count. -/
theorem taildrop_action_refines (cap waiting depth bytes node : U64) :
    taildrop_action cap waiting depth bytes node = ok
      (if 2^64 ≤ waiting.val + 1 then .Err (.CounterOverflow node)
       else if 2^64 ≤ depth.val + bytes.val then .Ok .Drop
       else if cap.val ≠ 0 ∧ cap.val < waiting.val + 1 then .Ok .Drop
       else .Ok .Enqueue) := by
  unfold taildrop_action
  have hc := U64.checked_add_bv_spec waiting 1#u64
  rw [U64.max_eq, show (1#u64).val = 1 from rfl] at hc
  cases counted : U64.checked_add waiting 1#u64 with
  | none =>
    rw [counted] at hc
    rw [ite_eq_left (by omega)]
    simp only [lift, bind_ok, core.option.Option.ok_or, core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from]
    simp only [bind_tc_ok]
  | some count =>
    rw [counted] at hc
    rw [ite_eq_right (by omega)]
    simp only [lift, bind_ok, core.option.Option.ok_or, core.result.Result.Insts.CoreOpsTry.branch]
    have hd := U64.checked_add_bv_spec depth bytes
    rw [U64.max_eq] at hd
    cases summed : U64.checked_add depth bytes with
    | none =>
      rw [summed] at hd
      rw [ite_eq_left (show 2^64 ≤ depth.val + bytes.val by omega)]
      rfl
    | some total =>
      rw [summed] at hd
      rw [ite_eq_right (show ¬2^64 ≤ depth.val + bytes.val by omega)]
      simp only [core.option.Option.is_none, Option.isNone_some, Bool.false_eq_true,
        ite_false, bne_iff_ne, ne_eq, UScalar.eq_equiv, show (0#u64).val = 0 from rfl,
        gt_iff_lt, UScalar.lt_equiv]
      split_ifs <;> first | rfl | omega

end TailDropProof
