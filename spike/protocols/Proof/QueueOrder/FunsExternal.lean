module
public import Proof.QueueOrder.Types
@[expose] public section

namespace RustQueueOrder

open Aeneas Aeneas.Std Result
open Aeneas.Std.core.iter.traits.iterator (Iterator IteratorSliceIter)
open Aeneas.Std.core.ops.function (FnMut)
open core.iter.adapters.filter (Filter)
open core.iter.adapters.filter_map (FilterMap)

/- The only inhabitant of Option Never has Rust discriminant zero. -/
instance : Discriminant (Option Never) Isize where
  read_discriminant
    | none => 0#isize
    | some x => nomatch x

def core.intrinsics.assume (b : Bool) : Result Unit := massert b

/- Iterator adapters preserve both iterator and callback state, with the
   checked arithmetic and termination behavior of Aeneas' Result monad. -/

def core.iter.adapters.filter.Filter.Insts.CoreIterTraitsIteratorIterator.next
    {I : Type _} {P : Type _} {X : Type _}
    (it : Iterator I X) (test : FnMut P X Bool) (s : Filter I P) :
    Result (Option X × Filter I P) :=
  loop (fun (current : Filter I P) => do
    let (x, rest) ← it.next current.iter
    match x with
    | none => ok (.done (none, {current with iter := rest}))
    | some x =>
      let (b, p) ← test.call_mut current.predicate x
      let next := Filter.mk rest p
      if b then ok (.done (some x, next)) else ok (.cont next)) s

def core.iter.adapters.filter_map.FilterMap.Insts.CoreIterTraitsIteratorIterator.next
    {B : Type _} {I : Type _} {F : Type _} {X : Type _}
    (it : Iterator I X) (f : FnMut F X (Option B)) (s : FilterMap I F) :
    Result (Option B × FilterMap I F) :=
  loop (fun (current : FilterMap I F) => do
    let (x, rest) ← it.next current.iter
    match x with
    | none => ok (.done (none, {current with iter := rest}))
    | some x =>
      let (y, f') ← f.call_mut current.f x
      let next := FilterMap.mk rest f'
      match y with
      | some y => ok (.done (some y, next))
      | none => ok (.cont next)) s

def minimumFrom {I X : Type} (it : Iterator I X) (ord : core.cmp.Ord X) (s : I)
    (acc : Option X) : Result (Option X) :=
  loop (fun (current : I × Option X) => do
    let (x, rest) ← it.next current.1
    match x with
    | none => ok (.done current.2)
    | some x =>
      match current.2 with
      | none => ok (.cont (rest, some x))
      | some y =>
        let least ← ord.min y x
        ok (.cont (rest, some least))) (s, acc)

def core.iter.traits.iterator.Iterator.min.default {I X : Type}
    (it : Iterator I X) (ord : core.cmp.Ord X) (s : I) : Result (Option X) :=
  minimumFrom it ord s none

def sumFrom {I : Type} (it : Iterator I Usize) (s : I) (acc : Usize) : Result Usize :=
  loop (fun (current : I × Usize) => do
    let (x, rest) ← it.next current.1
    match x with
    | none => ok (.done current.2)
    | some x =>
      let total ← current.2 + x
      ok (.cont (rest, total))) (s, acc)

def Usize.Insts.CoreIterTraitsAccumSumUsize.sum {I : Type}
    (it : Iterator I Usize) (s : I) : Result Usize :=
  sumFrom it s 0#usize

def core.iter.traits.iterator.Iterator.any.default {I P X : Type}
    (it : Iterator I X) (test : FnMut P X Bool) (s : I) (p : P) : Result (Bool × I) :=
  loop (fun (current : I × P) => do
    let (x, rest) ← it.next current.1
    match x with
    | none => ok (.done (false, rest))
    | some x =>
      let (b, p') ← test.call_mut current.2 x
      if b then ok (.done (true, rest)) else ok (.cont (rest, p'))) (s, p)

def core.slice.iter.Iter.Insts.CoreIterTraitsIteratorIteratorSharedAT.any {T F : Type}
    (test : FnMut F T Bool) (s : core.slice.iter.Iter T) (f : F) :
    Result (Bool × core.slice.iter.Iter T) :=
  core.iter.traits.iterator.Iterator.any.default (IteratorSliceIter T) test s f

def alloc.collections.btree.set.BTreeSet.is_empty {T A : Type} (_ : core.alloc.AllocatorClone A)
    (s : alloc.collections.btree.set.BTreeSet T A) : Result Bool := ok s.isEmpty

def alloc.collections.vec_deque.VecDequeTGlobal.Insts.CoreDefaultDefault.default (T : Type _) :
    Result (alloc.collections.vec_deque.VecDeque T alloc.alloc.Global) := ok ⟨[]⟩

namespace alloc.collections.vec_deque.VecDeque

def front {T A : Type} (q : VecDeque T A) : Result (Option T) := ok q.items.head?

def pop_front {T A : Type} (q : VecDeque T A) : Result (Option T × VecDeque T A) :=
  ok (q.items.head?, ⟨q.items.tail⟩)

def push_back {T A : Type} (q : VecDeque T A) (x : T) : Result (VecDeque T A) :=
  ok ⟨q.items ++ [x]⟩

/-- The partition point is the length of the true prefix. This extensional
    model requires a partitioned input and the pure predicate used by Days.
    The implementation's search order and comparison count are unobserved. -/
def prefixLength {T P : Type} (test : FnMut P T Bool) : List T → P → Result Usize
  | [], _ => ok 0#usize
  | x :: xs, p => do
    let (b, next) ← test.call_mut p x
    if b then
      let n ← prefixLength test xs next
      n + 1#usize
    else ok 0#usize

def partition_point {T A P : Type} (test : FnMut P T Bool) (q : VecDeque T A) (p : P) :
    Result Usize := prefixLength test q.items p

end alloc.collections.vec_deque.VecDeque
end RustQueueOrder
