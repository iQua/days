module
public import Proof.QueueInit.Types
@[expose] public section

namespace RustQueueInit
open Aeneas Aeneas.Std Result

def alloc.collections.btree.map.BTreeMapKVGlobal.new (K V : Type) :
    Result (alloc.collections.btree.map.BTreeMap K V alloc.alloc.Global) := ok []

/-- Preserve the device rejection message, including its UTF-8 bytes. -/
def alloc.string.String.Insts.CoreConvertFromShared0Str.from (s : Str) : Result String :=
  match String.fromUTF8? ⟨(s.val.map (fun b => UInt8.ofNat b.val)).toArray⟩ with
  | some t => ok t
  | none => fail .undef

namespace num_bigint.biguint.BigUint.Insts

/- Ratio::from_integer, Ratio::new_raw and Ratio::clone are extracted from
   num-rational. The only BigUint operations reached by the constructors
   and record projection are conversion from u8, one and clone. -/
def CoreConvertFromU8.from (n : U8) : Result Nat := ok n.val
def Num_traitsIdentitiesOne.one : Result Nat := ok 1
def CoreCloneClone.clone (x : Nat) : Result Nat := ok x

/- The integer trait also requires these unused operations. -/
def Num_traitsIdentitiesZero.zero : Result Nat := ok 0
def Num_traitsIdentitiesZero.is_zero (x : Nat) : Result Bool := ok (x == 0)
def CoreOpsArithAddBigUintBigUint.add (x y : Nat) : Result Nat := ok (x + y)
def CoreOpsArithMulBigUintBigUint.mul (x y : Nat) : Result Nat := ok (x * y)
def CoreOpsArithSubBigUintBigUint.sub (x y : Nat) : Result Nat :=
  if y ≤ x then ok (x - y) else fail .panic
def CoreOpsArithRemBigUintBigUint.rem (x y : Nat) : Result Nat :=
  if y = 0 then fail .divisionByZero else ok (x % y)
def CoreOpsArithDivBigUintBigUint.div (x y : Nat) : Result Nat :=
  if y = 0 then fail .divisionByZero else ok (x / y)
def CoreCmpPartialEqBigUint.eq (x y : Nat) : Result Bool := ok (x == y)
def CoreCmpPartialOrdBigUint.partial_cmp (x y : Nat) : Result (Option Ordering) :=
  ok (some (compare x y))
def CoreCmpOrd.cmp (x y : Nat) : Result Ordering := ok (compare x y)

namespace Num_integerIntegerParseBigIntError
def is_odd (x : Nat) : Result Bool := ok (x % 2 == 1)
def is_even (x : Nat) : Result Bool := ok (x % 2 == 0)
def is_multiple_of (x y : Nat) : Result Bool := ok (x % y == 0)
def lcm (x y : Nat) : Result Nat := ok (Nat.lcm x y)
def gcd (x y : Nat) : Result Nat := ok (Nat.gcd x y)
def mod_floor := CoreOpsArithRemBigUintBigUint.rem
def div_floor := CoreOpsArithDivBigUintBigUint.div
def div_rem (x y : Nat) : Result (Nat × Nat) :=
  if y = 0 then fail .divisionByZero else ok (x / y, x % y)
end Num_integerIntegerParseBigIntError

/-- Radix parsing is present only because it is a required Num method. -/
def Num_traitsNumParseBigIntError.from_str_radix (s : Str) (radix : U32) :
    Result (core.result.Result Nat num_bigint.ParseBigIntError) :=
  if radix.val < 2 ∨ 36 < radix.val then fail .assertionFailure else
  let bytes := s.val.map (·.val)
  let digits := if bytes.head? == some 43 then bytes.tail else bytes
  if digits.isEmpty then ok (.Err .empty) else
  if digits.head? == some 95 then ok (.Err .invalid) else
  let value := digits.foldlM (m := Option) (fun n b =>
    if b = 95 then some n else
    let d := if 48 ≤ b ∧ b ≤ 57 then b - 48 else
      if 65 ≤ b ∧ b ≤ 90 then b - 55 else if 97 ≤ b ∧ b ≤ 122 then b - 87 else 255
    if d < radix.val then some (n * radix.val + d) else none) 0
  match value with
  | some x => ok (.Ok x)
  | none => ok (.Err .invalid)

end num_bigint.biguint.BigUint.Insts
end RustQueueInit
