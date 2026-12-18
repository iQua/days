module
public import Proof.QueueValidate.Types
@[expose] public section

namespace RustQueueValidate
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
    generic error. Errors here are TryFromIntError or an insertion index. -/
def core.result.Result.ok {T E : Type} : Aeneas.Std.core.result.Result T E → Result (Option T)
  | .Ok x => Aeneas.Std.Result.ok (some x)
  | .Err _ => Aeneas.Std.Result.ok none

/-- Model Rust's binary_search_by_key by its sorted-slice contract. Only
    strictly increasing packet IDs with a pure key projection are covered.
    Return a match or the insertion index, without modeling probe order. -/
def lowerBound {T K F : Type} (key : core.ops.function.FnMut F T K) (ord : core.cmp.Ord K)
    (needle : K) (f : F) (i : Usize) (xs : List T) :
    Result (core.result.Result Usize Usize) := do
  match xs with
  | [] => Result.ok (.Err i)
  | x :: tail =>
    let (k, f') ← key.call_mut f x
    let cmp ← ord.cmp k needle
    match cmp with
    | .eq => Result.ok (.Ok i)
    | .gt => Result.ok (.Err i)
    | .lt =>
      let j ← i + 1#usize
      lowerBound key ord needle f' j tail

def core.slice.Slice.binary_search_by_key {T K F : Type}
    (key : core.ops.function.FnMut F T K) (ord : core.cmp.Ord K)
    (xs : Slice T) (needle : K) (f : F) : Result (core.result.Result Usize Usize) :=
  lowerBound key ord needle f 0#usize xs.val

end RustQueueValidate
