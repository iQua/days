module
public import Proof.Scheduler.Types
@[expose] public section

namespace RustScheduler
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
    generic error. The two uses here specialize to TryFromIntError. -/
def core.result.Result.ok {T E : Type} : Aeneas.Std.core.result.Result T E → Result (Option T)
  | .Ok x => Aeneas.Std.Result.ok (some x)
  | .Err _ => Aeneas.Std.Result.ok none

/-- A BTreeSet is empty exactly when the sequence of elements is empty. -/
def alloc.collections.btree.set.BTreeSet.is_empty {T A : Type} (_ : core.alloc.AllocatorClone A)
    (s : alloc.collections.btree.set.BTreeSet T A) : Result Bool := Result.ok s.isEmpty

end RustScheduler
