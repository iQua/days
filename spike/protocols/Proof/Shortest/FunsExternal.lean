module
public import Proof.Shortest.Types
@[expose] public section

namespace RustShortest
open Aeneas.Std Result

/-- Signed tags used by the generated equality at core/src/cmp.rs:414–430. -/
instance : Discriminant Ordering Int where
  read_discriminant
    | .lt => -1
    | .eq => 0
    | .gt => 1

/-- The petgraph index trait also requires Hash. No proved path hashes. -/
def U32.Insts.CoreHashHash.hash {H : Type} (_ : core.hash.Hasher H)
    (_ : U32) (_ : H) : Result H := fail .undef

/-- core/src/tuple.rs:73 and core/src/cmp.rs:2215. The only
    instantiation is the triple of machine-word scores. -/
def TupleVUT.Insts.CoreCmpPartialOrdTupleVUT.lt {V U T : Type}
    (v : core.cmp.PartialOrd V V) (u : core.cmp.PartialOrd U U)
    (t : core.cmp.PartialOrd T T) (a b : V × U × T) : Result Bool := do
  let first ← v.partialEqInst.eq a.1 b.1
  if first = false then v.lt a.1 b.1 else
    let second ← u.partialEqInst.eq a.2.1 b.2.1
    if second = false then u.lt a.2.1 b.2.1 else t.lt a.2.2 b.2.2

/-- Safe list semantics of alloc/src/collections/binary_heap/mod.rs:806.
    The appended element starts at the hole, then replaces each parent
    it outranks. The comparison uses the supplied Rust instance. -/
def siftUp {T : Type} (ord : core.cmp.Ord T) (x : T) (xs : List T) (i : Nat) :
    Result (List T) := do
  if i = 0 then ok xs else
    let parent := (i - 1) / 2
    match xs[parent]? with
    | none => fail .panic
    | some y =>
      let stop ← ord.partialOrdInst.le x y
      if stop then ok xs else siftUp ord x ((xs.set i y).set parent x) parent
termination_by i
decreasing_by omega

def alloc.collections.binary_heap.BinaryHeap.push {T A : Type} (ord : core.cmp.Ord T)
    (h : alloc.collections.binary_heap.BinaryHeap T A) (x : T) :
    Result (alloc.collections.binary_heap.BinaryHeap T A) :=
  if h.length < Usize.max then siftUp ord x (h ++ [x]) h.length else fail .maximumSizeExceeded

end RustShortest
