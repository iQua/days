module
public import Proof.QueuePfc.Types
@[expose] public section

namespace RustQueuePfc

open Aeneas Aeneas.Std

/-- A mutable reference to the inner value cannot change the outer
    discriminant. A missing write leaves the previous value intact. -/
def core.option.Option.as_mut {T : Type} (v : Option T) :
    Result (Option T × (Option T → Option T)) :=
  Result.ok (v, fun next => v.map (fun old => next.getD old))

def alloc.collections.btree.set.BTreeSet.is_empty {T A : Type} (_ : core.alloc.AllocatorClone A)
    (s : alloc.collections.btree.set.BTreeSet T A) : Result Bool := Result.ok s.isEmpty

end RustQueuePfc
