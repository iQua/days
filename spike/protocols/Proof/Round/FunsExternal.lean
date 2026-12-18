module
public import Proof.Round.Types
@[expose] public section

namespace RustRound
open Aeneas Aeneas.Std Result

/-- Logical tag read by MIR for Option::eq and Option<!> residuals.
    These declaration-order discriminants do not specify a storage layout. -/
scoped instance {T : Type} : Discriminant (Option T) Isize where
  read_discriminant
    | none => 0#isize
    | some _ => 1#isize

/-- The unreachable residual path checks the sole possible discriminant
    of an Option containing the uninhabited Never type. -/
def core.intrinsics.assume (b : Bool) : Result Unit := massert b

/-- Rust core/src/result.rs, Result::ok. Aeneas rejects the drop of a
    generic error. The two uses here specialize to TryFromIntError. -/
def core.result.Result.ok {T E : Type} : Aeneas.Std.core.result.Result T E → Result (Option T)
  | .Ok x => Aeneas.Std.Result.ok (some x)
  | .Err _ => Aeneas.Std.Result.ok none

/-- Model the slice override of Iterator::position at
    core/src/slice/iter/macros.rs:372–389. Carry the updated predicate to
    the next call and stop at the first hit, including when it is last. -/
def scan {T P : Type} (f : core.ops.function.FnMut P T Bool) :
    List T → P → Result (Option Nat)
  | [], _ => ok none
  | x :: xs, state => do
    let (hit, next) ← f.call_mut state x
    if hit then ok (some 0) else
      let found ← scan f xs next
      ok (found.map Nat.succ)

def core.slice.iter.Iter.Insts.CoreIterTraitsIteratorIteratorSharedAT.position
    {T P : Type} (f : core.ops.function.FnMut P T Bool)
    (it : core.slice.iter.Iter T) (state : P) :
    Result (Option Usize × core.slice.iter.Iter T) := do
  let found ← scan f (it.slice.val.drop it.i) state
  match found with
  | none => ok (none, {it with i := it.slice.val.length})
  | some n =>
    if h : n < it.slice.val.length - it.i then
      let bound : n < 2 ^ UScalarTy.Usize.numBits := by
        have cap := BitVec.isLt it.slice.len.bv
        change it.slice.len.val < 2 ^ UScalarTy.Usize.numBits at cap
        rw [Slice.len_val] at cap
        unfold Slice.length at cap
        omega
      ok (some (Usize.ofNatCore n bound), {it with i := it.i + n + 1})
    else fail .undef

end RustRound
