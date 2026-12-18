import Proof.FlowLimit.Funs
import Proof.FlowLimit.Cost

namespace FlowLimitProof
open Aeneas Aeneas.Std Result RustFlowLimit
open RustFlowLimit.num_bigint.biguint.BigUint.Insts

theorem nonzero (x : Nat) :
    core.cmp.PartialEq.ne.trait_default CoreCmpPartialEqBigUint x 0 = ok (decide (x ≠ 0)) := by
  simp [core.cmp.PartialEq.ne.trait_default, core.cmp.PartialEq.ne.default,
    CoreCmpPartialEqBigUint.eq]
  exact Bool.eq_iff_iff.mpr (by simp)

theorem above (x y : Nat) :
    core.cmp.PartialOrd.gt.trait_default CoreCmpPartialOrdBigUint x y = ok (decide (y < x)) := by
  change core.cmp.PartialOrd.gt_body CoreCmpPartialOrdBigUint.partial_cmp x y = _
  simp [core.cmp.PartialOrd.gt_body, CoreCmpPartialOrdBigUint.partial_cmp, Nat.compare_eq_gt]

theorem greater (x y : Nat) :
    core.cmp.Ord.max.trait_default CoreCmpOrd x y = ok (max x y) := by
  change core.cmp.Ord.max_body (core.cmp.PartialOrd.lt_body CoreCmpPartialOrdBigUint.partial_cmp)
    x y = _
  simp only [core.cmp.Ord.max_body, core.cmp.PartialOrd.lt_body, CoreCmpPartialOrdBigUint.partial_cmp,
    bind_tc_ok, bind_ok, Option.some.injEq, Nat.compare_eq_lt, decide_eq_true_eq]
  split
  · rw [Nat.max_eq_left (by omega)]
  · rw [Nat.max_eq_right (by omega)]

theorem ceiling (x y : Nat) : validate.divide_rounding_up x y =
    if x = 0 then ok 0 else if y = 0 then fail .divisionByZero else ok ((x + y - 1) / y) := by
  simp only [validate.divide_rounding_up, CoreConvertFromU8.from, CoreCmpPartialEqBigUint.eq,
    Shared1BigUint.Insts.CoreOpsArithAddShared0BigUintBigUint.add,
    CoreOpsArithAddAssignBigUint.add_assign, CoreOpsArithSubU8BigUint.sub,
    CoreOpsArithSubAssignBigUint.sub_assign, CoreOpsArithDivShared0BigUintBigUint.div,
    show (0#u8).val = 0 from rfl, show (1#u8).val = 1 from rfl, bind_ok, beq_iff_eq]
  split
  · rfl
  · rw [ite_eq_left (by omega)]
    simp only [bind_ok]

def timeNeeded (cost balance gain : Nat) : Result Nat :=
  if decide (balance < cost) then do
    let d ← CoreOpsArithSubAssignBigUint.sub_assign cost balance
    validate.divide_rounding_up d gain
  else ok 0

theorem time_ok {cost balance gain : Nat} (pay : funded cost balance gain) :
    timeNeeded cost balance gain = ok (wait cost balance gain) := by
  unfold timeNeeded wait
  simp only [decide_eq_true_eq]
  split
  · unfold funded at pay
    rw [CoreOpsArithSubAssignBigUint.sub_assign, ite_eq_left (by omega), bind_ok, ceiling,
      ite_eq_right (by omega), ite_eq_right (by omega)]
  · rfl

theorem time_error {cost balance gain : Nat} (pay : ¬funded cost balance gain) :
    timeNeeded cost balance gain = fail .divisionByZero := by
  unfold funded at pay
  unfold timeNeeded
  simp only [decide_eq_true_eq]
  rw [ite_eq_left (by omega), CoreOpsArithSubAssignBigUint.sub_assign,
    ite_eq_left (by omega), bind_ok, ceiling, ite_eq_right (by omega), ite_eq_left (by omega)]

end FlowLimitProof
