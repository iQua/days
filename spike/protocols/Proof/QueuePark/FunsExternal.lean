module
public import Proof.QueuePark.Types
@[expose] public section

namespace RustQueuePark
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

/-- A BTreeSet is empty exactly when the sequence of elements is empty. -/
def alloc.collections.btree.set.BTreeSet.is_empty {T A : Type} (_ : core.alloc.AllocatorClone A)
    (s : alloc.collections.btree.set.BTreeSet T A) : Result Bool := Result.ok s.isEmpty

/-- Inserting into an ordered set returns false precisely when the value
    was already present. Allocator failure and tree shape are abstracted. -/
def alloc.collections.btree.set.BTreeSet.insert {T A : Type} (allocator : core.alloc.AllocatorClone A)
    (ord : core.cmp.Ord T) (xs : alloc.collections.btree.set.BTreeSet T A) (x : T) :
    Result (Bool × alloc.collections.btree.set.BTreeSet T A) := do
  match xs with
  | [] => Result.ok (true, [x])
  | first :: rest => do
    let comparison ← ord.cmp x first
    match comparison with
    | .lt => Result.ok (true, x :: xs)
    | .eq => Result.ok (false, xs)
    | .gt => do
      let (added, tail) ← insert allocator ord rest x
      Result.ok (added, first :: tail)

/-- A default BTreeSet contains no keys. -/
def alloc.collections.btree.set.BTreeSetTGlobal.Insts.CoreDefaultDefault.default (T : Type) :
    Result (alloc.collections.btree.set.BTreeSet T alloc.alloc.Global) := Result.ok []

end RustQueuePark
