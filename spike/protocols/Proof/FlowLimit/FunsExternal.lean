module
public import Proof.FlowLimit.Types
@[expose] public section

namespace RustFlowLimit
open Aeneas Aeneas.Std Result

/- num-bigint 0.4.8. Owned and borrowed operators have the same
   mathematical result. The proofs discharge every failure branch. -/
namespace num_bigint.biguint.BigUint.Insts

def CoreConvertFromU8.from (n : U8) : Result Nat := ok n.val
def CoreConvertFromU64.from (n : U64) : Result Nat := ok n.val
def CoreConvertFromU128.from (n : U128) : Result Nat := ok n.val
def CoreCloneClone.clone (x : Nat) : Result Nat := ok x
def CoreOpsArithAddAssignBigUint.add_assign (x y : Nat) : Result Nat := ok (x + y)
def CoreOpsArithMulBigUintBigUint.mul (x y : Nat) : Result Nat := ok (x * y)
def CoreOpsArithMulShared0BigUintBigUint.mul := CoreOpsArithMulBigUintBigUint.mul
def CoreOpsArithSubAssignBigUint.sub_assign (x y : Nat) : Result Nat :=
  if y ≤ x then ok (x - y) else fail .panic
def CoreOpsArithSubU8BigUint.sub (x : Nat) (y : U8) : Result Nat :=
  CoreOpsArithSubAssignBigUint.sub_assign x y.val
def CoreOpsArithDivShared0BigUintBigUint.div (x y : Nat) : Result Nat :=
  if y = 0 then fail .divisionByZero else ok (x / y)
def CoreCmpPartialEqBigUint.eq (x y : Nat) : Result Bool := ok (x == y)
def CoreCmpPartialOrdBigUint.partial_cmp (x y : Nat) : Result (Option Ordering) :=
  ok (some (compare x y))
def CoreCmpOrd.cmp (x y : Nat) : Result Ordering := ok (compare x y)

end num_bigint.biguint.BigUint.Insts

open num_bigint.biguint.BigUint.Insts

def Shared0BigUint.Insts.CoreOpsArithMulBigUintBigUint.mul := num_bigint.biguint.BigUint.Insts.CoreOpsArithMulBigUintBigUint.mul

namespace Shared1BigUint.Insts

def CoreOpsArithAddShared0BigUintBigUint.add := CoreOpsArithAddAssignBigUint.add_assign
def CoreOpsArithSubShared0BigUintBigUint.sub := CoreOpsArithSubAssignBigUint.sub_assign
def CoreOpsArithMulShared0BigUintBigUint.mul := CoreOpsArithMulBigUintBigUint.mul
def CoreOpsArithDivShared0BigUintBigUint.div := num_bigint.biguint.BigUint.Insts.CoreOpsArithDivShared0BigUintBigUint.div
def CoreOpsArithRemShared0BigUintBigUint.rem (x y : Nat) : Result Nat :=
  if y = 0 then fail .divisionByZero else ok (x % y)

end Shared1BigUint.Insts
end RustFlowLimit
