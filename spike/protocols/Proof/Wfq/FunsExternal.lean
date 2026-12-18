module
public import Proof.Wfq.Types
@[expose] public section

namespace RustWfq
open Aeneas.Std Result

instance : Discriminant (Option Never) Isize where
  read_discriminant
    | none => 0#isize
    | some x => nomatch x

def core.intrinsics.assume (b : Bool) : Result Unit := massert b

def core.result.Result.ok {T E : Type} : core.result.Result T E → Result (Option T)
  | .Ok x => Aeneas.Std.Result.ok (some x)
  | .Err _ => Aeneas.Std.Result.ok none

/-- Iterator::all consumes through the first false value, carrying the
    predicate and iterator across each successful iteration. -/
def core.iter.traits.iterator.Iterator.all.default {I P X : Type}
    (it : core.iter.traits.iterator.Iterator I X) (test : core.ops.function.FnMut P X Bool)
    (s : I) (p : P) : Result (Bool × I) := do
  let (x, rest) ← it.next s
  match x with
  | none => ok (true, rest)
  | some x =>
    let (b, p') ← test.call_mut p x
    if b then core.iter.traits.iterator.Iterator.all.default it test rest p'
    else ok (false, rest)
partial_fixpoint

def core.slice.iter.Iter.Insts.CoreIterTraitsIteratorIteratorSharedAT.all {T F : Type}
    (test : core.ops.function.FnMut F T Bool) :
    core.slice.iter.Iter T → F → Result (Bool × core.slice.iter.Iter T) :=
  core.iter.traits.iterator.Iterator.all.default (core.iter.traits.iterator.IteratorSliceIter T) test

def SharedAVec.Insts.CoreIterTraitsCollectIntoIteratorSharedATIter.into_iter {T : Type} (_A : Type)
    (v : alloc.vec.Vec T) : Result (core.slice.iter.Iter T) :=
  core.slice.Slice.iter (alloc.vec.Vec.deref v)

namespace alloc.collections.btree.map
variable {K V Q A : Type}

/-- BTreeMap::remove by the borrowed key. Each key occurs at most once. -/
def erase (borrow : core.borrow.Borrow K Q) (order : core.cmp.Ord Q) (q : Q) :
    List (K × V) → Result (Option V × List (K × V))
  | [] => ok (none, [])
  | (k, v) :: xs => do
    let u ← borrow.borrow k
    let c ← order.cmp u q
    if c == .eq then ok (some v, xs)
    else
      let (hit, tail) ← erase borrow order q xs
      ok (hit, (k, v) :: tail)

def BTreeMap.remove (_ : core.alloc.AllocatorClone A) (borrow : core.borrow.Borrow K Q)
    (_ : core.cmp.Ord K) (order : core.cmp.Ord Q) (t : BTreeMap K V A) (q : Q) :
    Result (Option V × BTreeMap K V A) :=
  erase borrow order q t

end alloc.collections.btree.map

/- num-bigint public unsigned arithmetic. Guard subtraction and zero
   divisors. No operation allocates a bounded-width host integer. -/
namespace num_bigint.biguint.BigUint.Insts

def CoreConvertFromU8.from (v : U8) : Result Nat := ok v.val
def CoreConvertFromU64.from (v : U64) : Result Nat := ok v.val
def CoreCloneClone.clone (v : Nat) : Result Nat := ok v
def CoreCloneClone.clone_from (_ v : Nat) : Result Nat := ok v
def CoreCmpPartialEqBigUint.eq (a b : Nat) := ok (a == b)
def CoreCmpPartialOrdBigUint.partial_cmp (a b : Nat) := ok (some (compare a b))
def CoreCmpOrd.cmp (a b : Nat) := ok (compare a b)
def CoreOpsArithAddBigUintBigUint.add (a b : Nat) := ok (a + b)
def CoreOpsArithAddAssignBigUint.add_assign := CoreOpsArithAddBigUintBigUint.add
def CoreOpsArithAddAssignU64.add_assign (a : Nat) (b : U64) := ok (a + b.val)
def CoreOpsArithSubBigUintBigUint.sub (a b : Nat) : Result Nat :=
  if b ≤ a then ok (a - b) else fail .panic
def CoreOpsArithSubAssignBigUint.sub_assign := CoreOpsArithSubBigUintBigUint.sub
def CoreOpsArithMulBigUintBigUint.mul (a b : Nat) := ok (a * b)
def CoreOpsArithMulAssignBigUint.mul_assign := CoreOpsArithMulBigUintBigUint.mul
def CoreOpsArithDivBigUintBigUint.div (a b : Nat) : Result Nat :=
  if b = 0 then fail .panic else ok (a / b)
def CoreOpsArithDivAssignBigUint.div_assign := CoreOpsArithDivBigUintBigUint.div
def CoreOpsArithRemBigUintBigUint.rem (a b : Nat) : Result Nat :=
  if b = 0 then fail .panic else ok (a % b)
def CoreOpsArithRemAssignBigUint.rem_assign := CoreOpsArithRemBigUintBigUint.rem
def Num_traitsIdentitiesZero.zero : Result Nat := ok 0
def Num_traitsIdentitiesZero.is_zero (v : Nat) := ok (v == 0)
def Num_traitsIdentitiesOne.one : Result Nat := ok 1

/-- Unused supertrait operation. Parsing is outside this model. -/
def Num_traitsNumParseBigIntError.from_str_radix (_ : Str) (_ : U32) :
    Result (core.result.Result Nat num_bigint.ParseBigIntError) := fail .undef

namespace Num_integerIntegerParseBigIntError
def is_odd (v : Nat) := ok (v % 2 == 1)
def is_even (v : Nat) := ok (v % 2 == 0)
def is_multiple_of (a b : Nat) := ok (a % b == 0)
def lcm (a b : Nat) := ok (Nat.lcm a b)
def gcd (a b : Nat) := ok (Nat.gcd a b)
def div_floor := CoreOpsArithDivBigUintBigUint.div
def mod_floor := CoreOpsArithRemBigUintBigUint.rem
def div_rem (a b : Nat) : Result (Nat × Nat) :=
  if b = 0 then fail .panic else ok (a / b, a % b)
end Num_integerIntegerParseBigIntError
end num_bigint.biguint.BigUint.Insts

/- Ratio<BigUint> is the only concrete instantiation. Its scalar-taking
   operations are specialized to BigUint. Invalid unsigned subtraction
   and zero denominators are checked before evaluating the result. -/
namespace num_rational.Ratio
variable {T : Type} {E : Type u} {F : Type v}

def new (_ : core.clone.Clone Nat) (_ : num_integer.Integer Nat E) (n d : Nat) : Result Rat :=
  if d = 0 then fail .panic else ok ((n : Rat) / d)

def from_integer (_ : core.clone.Clone Nat) (_ : num_integer.Integer Nat E) (n : Nat) :
    Result Rat := ok (n : Rat)

namespace Insts
def CoreCloneClone.clone (_ : core.clone.Clone T) (q : Rat) := ok q
def CoreCmpPartialEqRatio.eq (_ : core.clone.Clone T) (_ : num_integer.Integer T E)
    (a b : Rat) := ok (decide (a = b))
def CoreCmpPartialOrdRatio.partial_cmp (_ : core.clone.Clone T) (_ : num_integer.Integer T E)
    (a b : Rat) := ok (some (compare a b))
def CoreOpsArithAddAssignRatio.add_assign (_ : core.clone.Clone T) (_ : num_integer.Integer T E)
    (_ : num_traits.NumAssign T F) (a b : Rat) := ok (a + b)
def CoreOpsArithSubAssignRatio.sub_assign (_ : core.clone.Clone T) (_ : num_integer.Integer T E)
    (_ : num_traits.NumAssign T F) (a b : Rat) : Result Rat :=
  if b ≤ a then ok (a - b) else fail .panic
def CoreOpsArithMulSharedATRatio.mul (_ : core.clone.Clone Nat) (_ : num_integer.Integer Nat E)
    (a : Rat) (b : Nat) := ok (a * (b : Rat))
def CoreOpsArithDivTRatio.div (_ : core.clone.Clone Nat) (_ : num_integer.Integer Nat E)
    (a : Rat) (b : Nat) : Result Rat :=
  if b = 0 then fail .panic else ok (a / (b : Rat))
end Insts
end num_rational.Ratio

def SharedARatio.Insts.CoreOpsArithSubSharedBRatioRatio.sub {T E : Type}
    (_ : core.clone.Clone T) (_ : num_integer.Integer T E) (a b : Rat) : Result Rat :=
  if b ≤ a then ok (a - b) else fail .panic

/-- Sole private extraction gap at scalar.rs:8655. The closure captures
    finish and returns earliest.min(finish). Only the value is observed. -/
def scalar.wfq_advance_virtual_time.closure.Insts.CoreOpsFunctionFnOnceTupleShared1RatioBigUintShared2RatioBigUint.call_once
    (finish : scalar.wfq_advance_virtual_time.closure) (earliest : Rat) :
    Result Rat := ok (min earliest finish)

end RustWfq
