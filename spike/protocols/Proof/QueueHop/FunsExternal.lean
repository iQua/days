module
public import Proof.QueueHop.Types
@[expose] public section

namespace RustQueueHop
open Aeneas Aeneas.Std
/-- Rust assigns the discriminant zero to None. The alternative would
    contain a value of the uninhabited Never type. -/
instance : Discriminant (Option Never) Isize where
  read_discriminant
    | none => 0#isize
    | some x => nomatch x

/-- The unreachable residual path checks the sole possible discriminant
    of an Option containing the uninhabited Never type. -/
def core.intrinsics.assume (b : Bool) : Result Unit := massert b

/-- Rust core/src/result.rs, Result::ok. Aeneas rejects the drop of a
    generic error. The use here specializes to TryFromIntError. -/
def core.result.Result.ok {T E : Type} : Aeneas.Std.core.result.Result T E → Result (Option T)
  | .Ok x => Aeneas.Std.Result.ok (some x)
  | .Err _ => Aeneas.Std.Result.ok none

/-- Slice iterator position follows the standard library contract. Each
    test consumes an element and advances its predicate, including a hit.
    The slice bounds the checked count, even for a completely missed search. -/
def findPosition {T P : Type} (test : core.ops.function.FnMut P T Bool) (pred : P)
    (start : Usize) (xs : List T) : Result (Option Usize) := do
  match xs with
  | [] => Result.ok none
  | x :: rest =>
    let (b, next) ← test.call_mut pred x
    if b then Result.ok (some start)
    else
      let i ← start + 1#usize
      findPosition test next i rest

def core.slice.iter.Iter.Insts.CoreIterTraitsIteratorIteratorSharedAT.position {T P : Type}
    (test : core.ops.function.FnMut P T Bool) (it : core.slice.iter.Iter T) (pred : P) :
    Result (Option Usize × core.slice.iter.Iter T) := do
  let xs := it.slice.val.drop it.i
  let answer ← findPosition test pred 0#usize xs
  let consumed := (answer.map (fun i => i.val + 1)).getD xs.length
  Result.ok (answer, {it with i := it.i + consumed})

end RustQueueHop
