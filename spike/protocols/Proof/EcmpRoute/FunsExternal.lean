module
public import Proof.EcmpRoute.Types
@[expose] public section

namespace RustEcmpRoute
open Aeneas.Std Result

/-- Rust's boolean ordering is the sign of the difference of the
    two 0/1 values. Its four cases are checked in Order.lean. -/
def Bool.Insts.CoreCmpOrd.cmp (a b : Bool) : Result Ordering := ok (compare a.toNat b.toNat)

/-- The IndexType supertrait includes Hash, but NodeIndex::index only
    widens a u32. Reject any dependence on an unmodeled Hasher method. -/
def U32.Insts.CoreHashHash.hash {H : Type} (_ : core.hash.Hasher H)
    (_ : U32) (_ : H) : Result H := fail .undef

/-- Both TryFrom bodies are infallible in the extracted 64-bit build. -/
def core.num.error.TryFromIntError.Insts.CoreFmtDebug.fmt
    (_ : core.num.error.TryFromIntError) (_ : core.fmt.Formatter) :
    Result (core.result.Result Unit core.fmt.Error × core.fmt.Formatter) := fail .undef

def core.slice.Slice.first {T : Type u} (s : Slice T) : Result (Option T) := ok s.val.head?
def core.slice.Slice.last {T : Type u} (s : Slice T) : Result (Option T) := ok s.val.getLast?

def core.slice.Slice.windows {T : Type u} (s : Slice T) (w : Usize) :
    Result (core.slice.iter.Windows T) :=
  if h : w.val = 0 then fail .panic else ok ⟨s, w, h⟩

/-- Consecutive overlapping windows advance by one, including when the
    entire remaining slice has exactly the requested width. -/
def core.slice.iter.Windows.Insts.CoreIterTraitsIteratorIteratorSharedASlice.next
    {T : Type u} (it : core.slice.iter.Windows T) :
    Result (Option (Slice T) × core.slice.iter.Windows T) :=
  if it.width.val ≤ it.rest.val.length then
    let win := Slice.from (it.rest.val.take it.width.val)
      ((List.length_take_le _ _).trans (by scalar_tac))
    let rest := Slice.from it.rest.val.tail (by
      rw [List.length_tail]
      exact Nat.le_trans (Nat.sub_le _ _) it.rest.property)
    ok (some win, {it with rest})
  else ok (none, it)

namespace alloc.collections.btree.map

/-- Extensional BTreeMap indexing, with a panic on a missing key. On a
    valid map each borrowed key is unique, and the supplied comparator is
    pure and total. The search order is immaterial. -/
def indexBy {K Q V : Type} (borrow : core.borrow.Borrow K Q) (order : core.cmp.Ord Q) (q : Q) :
    List (K × V) → Result V
  | [] => fail .panic
  | (key, v) :: rest => do
    let k ← borrow.borrow key
    let c ← order.cmp k q
    if c == .eq then ok v else indexBy borrow order q rest

def BTreeMap.Insts.CoreOpsIndexIndexShared0QV.index {K Q V A : Type}
    (_ : core.alloc.AllocatorClone A) (borrow : core.borrow.Borrow K Q)
    (_ : core.cmp.Ord K) (order : core.cmp.Ord Q) (map : BTreeMap K V A)
    (q : Q) : Result V := indexBy borrow order q map

end alloc.collections.btree.map
end RustEcmpRoute
