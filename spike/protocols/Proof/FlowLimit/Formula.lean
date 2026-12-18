import Proof.FlowLimit.Big

namespace FlowLimitProof
open Aeneas Aeneas.Std Result RustFlowLimit
open RustFlowLimit.num_bigint.biguint.BigUint.Insts

def first (n price balance gain : Nat) : Result (Nat × Nat) :=
  if n ≠ 0 then do
    let t ← timeNeeded (n * price) balance gain
    let f := max n t
    let c ← CoreOpsArithSubAssignBigUint.sub_assign (balance + f * gain) (n * price)
    ok (c, f)
  else ok (balance, 0)

def formula (n tail price last balance gain : Nat) :
    Result (core.result.Result Nat validate.ValidationError) := do
  let pair ← first n price balance gain
  let c := pair.1
  let t := pair.2
  if tail ≠ 0 then
    let d ← timeNeeded last c gain
    ok (.Ok (t + max d 1))
  else ok (.Ok t)

theorem first_ok {n price balance gain : Nat} (pay : funded (n * price) balance gain) :
    first n price balance gain =
      let f := fullTicks n price balance gain
      ok (balance + f * gain - n * price, f) := by
  unfold first
  split
  · have h := full_bound pay
    unfold fullTicks at *
    simp only [time_ok pay, bind_ok, CoreOpsArithSubAssignBigUint.sub_assign, h, ite_true]
  next h =>
    rw [not_ne_iff.mp h]
    simp [full_zero]

theorem first_error {n price balance gain : Nat} (pay : ¬funded (n * price) balance gain) :
    first n price balance gain = fail .divisionByZero := by
  have h : n ≠ 0 := by
    intro hn
    simp [funded, hn] at pay
  simp only [first, ite_eq_left h, time_error pay, bind_fail]

theorem formula_ok {n tail price last balance gain : Nat}
    (pay : funded (n * price + last) balance gain) :
    formula n tail price last balance gain = ok (.Ok (rounds n tail price last balance gain)) := by
  have enough : funded (n * price) balance gain := by unfold funded at *; omega
  have final : funded last (balance + fullTicks n price balance gain * gain - n * price) gain := by
    unfold funded at *
    omega
  by_cases p : tail = 0 <;> simp only [formula, first_ok enough, bind_ok, p, ne_eq, not_true,
    not_false_eq_true, ite_true, ite_false, time_ok final, rounds]

theorem formula_error {n tail price last balance gain : Nat}
    (zero : tail = 0 → last = 0) (pay : ¬funded (n * price + last) balance gain) :
    formula n tail price last balance gain = fail .divisionByZero := by
  by_cases enough : funded (n * price) balance gain
  · have final : ¬funded last (balance + fullTicks n price balance gain * gain - n * price) gain := by
      unfold funded at *
      have h : gain = 0 := by omega
      rw [h, Nat.mul_zero]
      omega
    have p : tail ≠ 0 := by unfold funded at *; omega
    simp only [formula, first_ok enough, bind_ok, ite_eq_left p, time_error final, bind_fail]
  · simp only [formula, first_error enough, bind_fail]

end FlowLimitProof
