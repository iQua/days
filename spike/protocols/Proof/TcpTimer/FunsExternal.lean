module
public import Proof.TcpTimer.Types
@[expose] public section

namespace RustTcpTimer
open Aeneas.Std Result
open core.ops.range (Bound)

/-- RangeInclusive implements RangeBounds even after exhaustion. -/
def core.ops.range.RangeInclusive.Insts.CoreOpsRangeRangeBounds.start_bound {T : Type}
    (r : core.ops.range.RangeInclusive T) : Result (Bound T) :=
  ok (.Included r.start)

def core.ops.range.RangeInclusive.Insts.CoreOpsRangeRangeBounds.end_bound {T : Type}
    (r : core.ops.range.RangeInclusive T) : Result (Bound T) :=
  ok (if r.exhausted then .Excluded r.start else .Included r.end)

/-- Iterator::find consumes through the first match. It carries both
    iterator and predicate state across calls that return false. -/
def core.iter.traits.iterator.Iterator.find.default {I P X : Type}
    (it : core.iter.traits.iterator.Iterator I X) (test : core.ops.function.FnMut P X Bool)
    (s : I) (p : P) : Result (Option X × I) :=
  loop (fun (current : I × P) => do
    let (x, rest) ← it.next current.1
    match x with
    | none => ok (.done (none, rest))
    | some x =>
      let (b, p') ← test.call_mut current.2 x
      if b then ok (.done (some x, rest)) else ok (.cont (rest, p'))) (s, p)

namespace alloc.collections.btree.map

variable {K V Q A R : Type}

def Range.Insts.CoreIterTraitsIteratorIteratorPairSharedAKSharedAV.next :
    Range K V → Result (Option (K × V) × Range K V)
  | [] => ok (none, [])
  | x :: xs => ok (some x, xs)

def erase (borrow : core.borrow.Borrow K Q) (order : core.cmp.Ord Q) (q : Q) :
    List (K × V) → Result (Option V × List (K × V))
  | [] => ok (none, [])
  | (k, v) :: xs => do
    let u ← borrow.borrow k
    let c ← order.cmp u q
    match c with
    | .eq => ok (some v, xs)
    | .gt => ok (none, (k, v) :: xs)
    | .lt =>
      let (hit, tail) ← erase borrow order q xs
      ok (hit, (k, v) :: tail)

def BTreeMap.remove (_ : core.alloc.AllocatorClone A) (borrow : core.borrow.Borrow K Q)
    (_ : core.cmp.Ord K) (order : core.cmp.Ord Q) (t : BTreeMap K V A) (q : Q) :
    Result (Option V × BTreeMap K V A) :=
  erase borrow order q t

def endpoint : Bound Q → Option (Q × Bool)
  | .Unbounded => none
  | .Included x => some (x, true)
  | .Excluded x => some (x, false)

/-- Public BTreeMap::range bound checks. The concrete timer call always
    has two included endpoints in strictly increasing order. -/
def checkBounds (order : core.cmp.Ord Q) (lo hi : Bound Q) : Result Unit :=
  match endpoint lo, endpoint hi with
  | some (a, l), some (b, r) => do
    let c ← order.cmp a b
    if c == .gt || (c == .eq && !(l || r)) then fail .panic else ok ()
  | _, _ => ok ()

def contains (order : core.cmp.Ord Q) (lo hi : Bound Q) (x : Q) : Result Bool := do
  let left ← match endpoint lo with
    | none => ok true
    | some (a, inc) => do
      let c ← order.cmp x a
      ok (c == .gt || (c == .eq && inc))
  let right ← match endpoint hi with
    | none => ok true
    | some (b, inc) => do
      let c ← order.cmp x b
      ok (c == .lt || (c == .eq && inc))
  ok (left && right)

def subrange (order : core.cmp.Ord Q) (borrow : core.borrow.Borrow K Q)
    (lo hi : Bound Q) : List (K × V) → Result (Range K V)
  | [] => ok []
  | (k, v) :: xs => do
    let q ← borrow.borrow k
    let keep ← contains order lo hi q
    let tail ← subrange order borrow lo hi xs
    ok (if keep then (k, v) :: tail else tail)

/-- Extensional ordered range contract. The comparison order and number
    of calls are unobservable for the pure, total comparator proved below. -/
def BTreeMap.range (_ : core.alloc.AllocatorClone A) (order : core.cmp.Ord Q)
    (borrow : core.borrow.Borrow K Q) (_ : core.cmp.Ord K)
    (bounds : core.ops.range.RangeBounds R Q) (t : BTreeMap K V A) (r : R) :
    Result (Range K V) := do
  let lo ← bounds.start_bound r
  let hi ← bounds.end_bound r
  let _ ← checkBounds order lo hi
  subrange order borrow lo hi t

end alloc.collections.btree.map
end RustTcpTimer

namespace RustTcpTimer
open Aeneas.Std Result

/-- Vec::append moves the elements and empties its second argument.
    As in Aeneas' Vec::push, representability is bounded by usize. -/
def alloc.vec.Vec.append {T : Type} (_A : Type) (xs ys : alloc.vec.Vec T) :
    Result (alloc.vec.Vec T × alloc.vec.Vec T) :=
  if h : (xs.val ++ ys.val).length ≤ Usize.max then
    ok (alloc.vec.Vec.from (xs.val ++ ys.val) h, alloc.vec.Vec.from [] (Nat.zero_le _))
  else fail .panic

end RustTcpTimer

namespace RustTcpTimer
open Aeneas.Std Result

/-- Extensional max-heap insertion, represented in descending priority
    order. For equal priorities the observable contract is a multiset,
    with no guarantee on relative order. -/
def heapPush {T : Type} (ord : core.cmp.Ord T) : List T → T → Result (List T)
  | [], x => ok [x]
  | y :: ys, x => do
    let c ← ord.cmp x y
    if c == .gt then ok (x :: y :: ys)
    else
      let rest ← heapPush ord ys x
      ok (y :: rest)

def alloc.collections.binary_heap.BinaryHeap.push {T A : Type} (ord : core.cmp.Ord T)
    (h : alloc.collections.binary_heap.BinaryHeap T A) (x : T) :
    Result (alloc.collections.binary_heap.BinaryHeap T A) := do
  let out ← heapPush ord h.entries x
  ok ⟨out⟩

namespace alloc.collections.btree.map

/-- BTreeMap::insert returns the previous value and preserves the stored
    key on equality, even when a caller subsequently reports a duplicate. -/
def BTreeMap.insert {K V A : Type} (alloc : core.alloc.AllocatorClone A) (ord : core.cmp.Ord K) :
    BTreeMap K V A → K → V → Result (Option V × BTreeMap K V A)
  | [], k, v => ok (none, [(k, v)])
  | (a, b) :: xs, k, v => do
    let c ← ord.cmp a k
    match c with
    | .gt => ok (none, (k, v) :: (a, b) :: xs)
    | .eq => ok (some b, (a, v) :: xs)
    | .lt =>
      let (old, tail) ← BTreeMap.insert alloc ord xs k v
      ok (old, (a, b) :: tail)

end alloc.collections.btree.map
end RustTcpTimer

namespace RustTcpTimer
open Aeneas.Std Result

/-- u64::trailing_zeros counts low-order zeros and returns 64 at zero. -/
def core.num.U64.trailing_zeros (x : U64) : Result U32 :=
  ok ⟨x.bv.ctz.setWidth 32⟩

/-- A heap in priority order exposes its maximum at the head. -/
def alloc.collections.binary_heap.BinaryHeap.peek {T A : Type}
    (h : alloc.collections.binary_heap.BinaryHeap T A) : Result (Option T) :=
  ok h.entries.head?

def alloc.collections.binary_heap.BinaryHeap.is_empty {T A : Type}
    (h : alloc.collections.binary_heap.BinaryHeap T A) : Result Bool :=
  ok h.entries.isEmpty

namespace alloc.collections.btree.map

def BTreeMap.first_key_value {K V A : Type} (_ : core.alloc.AllocatorClone A)
    (_ : core.cmp.Ord K) (t : BTreeMap K V A) : Result (Option (K × V)) :=
  ok t.head?

def BTreeMap.is_empty {K V A : Type} (_ : core.alloc.AllocatorClone A)
    (t : BTreeMap K V A) : Result Bool :=
  ok t.isEmpty

end alloc.collections.btree.map
end RustTcpTimer
