module
public import Proof.QueueLeave.Types
@[expose] public section

namespace RustQueueLeave
open Aeneas Aeneas.Std Result

/-- The original Option tag survives the mutable borrow. Only the value
    inside Some may be replaced and regenerated calls preserve its tag. -/
def core.option.Option.as_deref_mut {T U : Type} (deref : core.ops.deref.DerefMut T U)
    (x : Option T) : Result (Option U × (Option U → Option T)) := do
  match x with
  | none => ok (none, fun _ => none)
  | some value =>
    let (v, back) ← deref.deref_mut value
    ok (some v, fun updated => some (back (updated.getD v)))

/-- The borrowed key identifies the entry to remove. As a set has at
    most one such entry, the order of all remaining entries is unchanged. -/
def alloc.collections.btree.set.BTreeSet.remove {T A Q : Type}
    (allocator : core.alloc.AllocatorClone A) (borrower : core.borrow.Borrow T Q)
    (keys : core.cmp.Ord T) (ord : core.cmp.Ord Q)
    (xs : alloc.collections.btree.set.BTreeSet T A) (q : Q) :
    Result (Bool × alloc.collections.btree.set.BTreeSet T A) := do
  match xs with
  | [] => ok (false, [])
  | x :: rest =>
    let key ← borrower.borrow x
    let cmp ← ord.cmp key q
    if cmp = .eq then ok (true, rest) else
      let (found, tail) ← remove allocator borrower keys ord rest q
      ok (found, x :: tail)

end RustQueueLeave
