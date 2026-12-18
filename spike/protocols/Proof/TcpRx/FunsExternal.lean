module
public import Proof.TcpRx.Types
@[expose] public section

namespace RustTcpRx

open Aeneas.Std Result

/-- Only drain(..) is called. It transfers the full sequence in order and
    leaves the source vector empty. See alloc/src/vec/mod.rs:3085. -/
def alloc.vec.Vec.drain {T A : Type} (_ : core.alloc.AllocatorNightly A)
    (_ : core.ops.range.RangeBounds core.ops.range.RangeFull Usize)
    (v : alloc.vec.Vec T) (_ : core.ops.range.RangeFull) :
    Result (alloc.vec.drain.Drain T A × alloc.vec.Vec T) :=
  ok (v, alloc.vec.Vec.new T)

/-- The caller consumes every element via next, including the final None. -/
def alloc.vec.drain.Drain.Insts.CoreIterTraitsIteratorIterator.next {T A : Type}
    (it : alloc.vec.drain.Drain T A) :
    Result (Option T × alloc.vec.drain.Drain T A) :=
  alloc.vec.into_iter.IteratorIntoIter.next it

/-- The Aeneas backward function writes the updated final element in place.
    On an empty slice there is no element to update (core/src/slice/mod.rs:326). -/
def core.slice.Slice.last_mut {T : Type} (s : Slice T) :
    Result (Option T × (Option T → Slice T)) :=
  ok (s.val.getLast?, fun o => match o with
    | none => s
    | some x => .from (s.val.set (s.val.length - 1) x) (by simp))

/-- Use the extracted, stateless key function and comparison instance. -/
def compareKeys {T K : Type} (f : core.ops.function.FnMut Unit T K)
    (ord : core.cmp.Ord K) (a b : T) : Result Ordering := do
  let x ← f.call_mut () a
  let y ← f.call_mut () b
  ord.cmp x.1 y.1

def keyLE {T K : Type} (f : core.ops.function.FnMut Unit T K)
    (ord : core.cmp.Ord K) (a b : T) : Bool :=
  (Option.ofResult (compareKeys f ord a b)).any Ordering.isLE

/-- Sorted permutation contract for pure, total, stateless keys, specialized
    to the signature used here. The proof establishes totality and uniqueness
    for the extracted key, so the choice of an unstable sort cannot matter.
    See core/src/slice/mod.rs:3271. -/
def core.slice.Slice.sort_unstable_by_key {T K : Type} (f : core.ops.function.FnMut Unit T K)
    (ord : core.cmp.Ord K) (s : Slice T) (_ : Unit) : Result (Slice T) :=
  ok (.from (s.val.mergeSort (keyLE f ord)) (by simp))

end RustTcpRx
