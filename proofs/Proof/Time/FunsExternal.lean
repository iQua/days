module
public import Aeneas
public import Proof.Time.Types
@[expose] public section

/-! # Lean models of the library functions the Scalar arms call

Reviewed, part of the trusted base. See `TypesExternal.lean` for the types
and `proofs/THREAT_MODEL.md` for the list. `tests/library_models.rs` runs
each container model against the real type on random operation sequences.

Functions take their comparison from the Rust `Ord` instance they are
given, as the library does. -/

namespace RustTime

open Aeneas Aeneas.Std Result

/-! ## Core -/

def core.cmp.Ordering.Insts.CoreCmpPartialEqOrdering.eq (a b : Ordering) : Result Bool :=
  ok (decide (a = b))

def core.cmp.Ordering.reverse (o : Ordering) : Result Ordering := ok o.swap

section Core

universe u v
variable {U : Type u} {T : Type v}

def core.option.Option.Insts.CoreCmpPartialEqOption.eq (inst : core.cmp.PartialEq T T)
    (a b : Option T) : Result Bool :=
  match a, b with
  | some x, some y => inst.eq x y
  | none, none => ok true
  | _, _ => ok false

/-- Debug output is not modelled, as in Aeneas's own `Debug` for `bool` and `()`. No extracted
function uses this instance or the next. -/
def core.option.Option.Insts.CoreFmtDebug.fmt (_ : core.fmt.Debug T) (_ : Option T)
    (f : core.fmt.Formatter) :
    Result (core.result.Result Unit core.fmt.Error × core.fmt.Formatter) :=
  ok (.Ok (), f)

def Pair.Insts.CoreFmtDebug.fmt (_ : core.fmt.Debug U) (_ : core.fmt.Debug T) (_ : U × T)
    (f : core.fmt.Formatter) :
    Result (core.result.Result Unit core.fmt.Error × core.fmt.Formatter) :=
  ok (.Ok (), f)

/-- Tuples compare lexicographically. -/
def Pair.Insts.CoreCmpPartialOrdPair.partial_cmp (left : core.cmp.PartialOrd U U)
    (right : core.cmp.PartialOrd T T) (a b : U × T) : Result (Option Ordering) := do
  let first ← left.partial_cmp a.1 b.1
  match first with
  | some Ordering.eq => right.partial_cmp a.2 b.2
  | other => ok other

def Pair.Insts.CoreCmpPartialOrdPair.lt (left : core.cmp.PartialOrd U U)
    (right : core.cmp.PartialOrd T T) (a b : U × T) : Result Bool := do
  let o ← Pair.Insts.CoreCmpPartialOrdPair.partial_cmp left right a b
  ok (o == some Ordering.lt)

def Pair.Insts.CoreCmpPartialOrdPair.le (left : core.cmp.PartialOrd U U)
    (right : core.cmp.PartialOrd T T) (a b : U × T) : Result Bool := do
  let o ← Pair.Insts.CoreCmpPartialOrdPair.partial_cmp left right a b
  ok (o == some Ordering.lt || o == some Ordering.eq)

def Pair.Insts.CoreCmpPartialOrdPair.ge (left : core.cmp.PartialOrd U U)
    (right : core.cmp.PartialOrd T T) (a b : U × T) : Result Bool := do
  let o ← Pair.Insts.CoreCmpPartialOrdPair.partial_cmp left right a b
  ok (o == some Ordering.gt || o == some Ordering.eq)

def Pair.Insts.CoreCmpOrd.cmp (left : core.cmp.Ord U) (right : core.cmp.Ord T)
    (a b : U × T) : Result Ordering := do
  let first ← left.cmp a.1 b.1
  match first with
  | Ordering.eq => right.cmp a.2 b.2
  | other => ok other

def Pair.Insts.CoreCmpPartialEqPair.eq (left : core.cmp.PartialEq U U)
    (right : core.cmp.PartialEq T T) (a b : U × T) : Result Bool := do
  let first ← left.eq a.1 b.1
  if first then right.eq a.2 b.2 else ok false

def Pair.Insts.CoreCmpPartialEqPair.ne (left : core.cmp.PartialEq U U)
    (right : core.cmp.PartialEq T T) (a b : U × T) : Result Bool := do
  let same ← Pair.Insts.CoreCmpPartialEqPair.eq left right a b
  ok (!same)

/-- The caller writes through the borrow. It cannot add or remove the value. -/
def core.option.Option.as_mut (o : Option T) : Result (Option T × (Option T → Option T)) :=
  match o with
  | none => ok (none, fun _ => none)
  | some x => ok (some x, fun back => some (back.getD x))

def core.option.OptionOption.flatten (o : Option (Option T)) : Result (Option T) := ok o.join

/-- `?` on `None` returns `None`. -/
def core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionNever.from_residual (T : Type v)
    (_ : Option Never) : Result (Option T) := ok none

def core.num.Usize.saturating_mul (a b : Usize) : Result Usize :=
  ok ⟨BitVec.ofNat _ (min Usize.max (a.val * b.val))⟩

/-- Insert before the first strictly greater element. -/
def Sorted.insert (cmp : T → T → Result Ordering) (x : T) : List T → Result (List T)
  | [] => ok [x]
  | y :: rest => do
    let order ← cmp x y
    match order with
    | Ordering.lt => ok (x :: y :: rest)
    | _ =>
      let tail ← Sorted.insert cmp x rest
      ok (y :: tail)

def Sorted.of (cmp : T → T → Result Ordering) : List T → List T → Result (List T)
  | done, [] => ok done
  | done, x :: rest => do
    let next ← Sorted.insert cmp x done
    Sorted.of cmp next rest

/-- A slice holds at most `usize::MAX` elements. A longer one cannot exist. -/
def sliceOf (l : List T) : Result (Slice T) :=
  if fits : l.length ≤ Usize.max then ok (Slice.from l fits) else fail .panic

/-- The model keeps equal elements in order, which the library does not
    promise. Use it only where equal elements are identical, as for words. -/
def core.slice.Slice.sort_unstable (ord : core.cmp.Ord T) (s : Slice T) : Result (Slice T) := do
  let sorted ← Sorted.of ord.cmp [] s.val
  sliceOf sorted

/-- The elements in some order. Nothing else is known about it. -/
opaque Sorted.shuffled (l : List T) : { m : List T // m.Perm l } := ⟨l, .refl l⟩

def Sorted.keyed {K : Type u} {F : Type w} (key : F → T → Result (K × F)) (f : F) :
    List T → Result (List (K × T))
  | [] => ok []
  | x :: rest => do
    let (k, f) ← key f x
    let tail ← Sorted.keyed key f rest
    ok ((k, x) :: tail)

/-- The same elements in ascending order of their keys. The order of elements with equal keys is
    unknown, because the sort starts from an unknown order. -/
def core.slice.Slice.sort_unstable_by_key {K : Type u} {F : Type w}
    (key : core.ops.function.FnMut F T K) (ord : core.cmp.Ord K) (s : Slice T) (f : F) :
    Result (Slice T) := do
  let pairs ← Sorted.keyed key.call_mut f s.val
  let sorted ← Sorted.of (fun a b => ord.cmp a.1 b.1) [] (Sorted.shuffled pairs).val
  sliceOf (sorted.map (·.2))

/-- `take` leaves the default value behind. -/
def core.mem.take (inst : core.default.Default T) (x : T) : Result (T × T) := do
  let left ← inst.default
  ok (x, left)

/-! ## Boxed slices and vectors -/

def BoxSlice.Insts.CoreDefaultDefault.default (T : Type v) : Result (Slice T) := ok (Slice.new T)
def BoxSlice.Insts.CoreCloneClone.clone {A : Type u} (value : core.clone.Clone T)
    (_ : core.clone.Clone A) (s : Slice T) : Result (Slice T) := Slice.clone value.clone s
def alloc.vec.Vec.into_boxed_slice (A : Type u) (v : alloc.vec.Vec T) : Result (Slice T) :=
  ok v.deref
def alloc.vec.Vec.Insts.CoreDefaultDefault.default (T : Type v) : Result (alloc.vec.Vec T) :=
  ok (alloc.vec.Vec.new T)

/-- `clear` drops the elements. A model has no capacity to keep. -/
def alloc.vec.Vec.clear (A : Type v) (_ : alloc.vec.Vec T) : Result (alloc.vec.Vec T) :=
  ok (alloc.vec.Vec.new T)

/-- The number of zero bits below the lowest one bit, 64 for zero. -/
def core.num.U64.trailing_zeros (x : U64) : Result U32 := ok ⟨x.bv.ctz.setWidth 32⟩

/-- A reference to one value as a slice. -/
def core.slice.raw.from_ref (x : T) : Result (Slice T) := sliceOf [x]

def core.slice.Slice.first (s : Slice T) : Result (Option T) := ok s.val.head?

/-- `pop` takes the last element off. An empty vector stays empty. -/
def alloc.vec.Vec.pop (A : Type v) (v : alloc.vec.Vec T) : Result (Option T × alloc.vec.Vec T) :=
  ok (v.val.getLast?, ⟨Slice.from v.val.dropLast (by have := v.property; simp; omega)⟩)

/-- `truncate` keeps the first `n` elements. -/
def alloc.vec.Vec.truncate (A : Type v) (v : alloc.vec.Vec T) (n : Usize) :
    Result (alloc.vec.Vec T) :=
  ok ⟨Slice.from (v.val.take n.val) ((List.length_take_le' _ _).trans v.property)⟩

/-- `append` moves every element of the second vector to the end of the first. -/
def alloc.vec.Vec.append (A : Type v) (v w : alloc.vec.Vec T) :
    Result (alloc.vec.Vec T × alloc.vec.Vec T) := do
  let joined ← sliceOf (v.val ++ w.val)
  ok (⟨joined⟩, alloc.vec.Vec.new T)

end Core

variable {T : Type}

/-! ## `VecDeque` -/

namespace alloc.collections.vec_deque.VecDeque

variable {A : Type}

/-- How an operation moves the wrap point. Nothing is known about it. -/
opaque moved (operation ring length : Nat) : Nat := 0

def push_back (q : VecDeque T A) (x : T) : Result (VecDeque T A) :=
  ok ⟨q.contents ++ [x], moved 0 q.ring q.contents.length⟩

def push_front (q : VecDeque T A) (x : T) : Result (VecDeque T A) :=
  ok ⟨x :: q.contents, moved (3 + 2 * Usize.max) q.ring q.contents.length⟩

def pop_front (q : VecDeque T A) : Result (Option T × VecDeque T A) :=
  ok (q.contents.head?, ⟨q.contents.tail, moved 1 q.ring q.contents.length⟩)

def front (q : VecDeque T A) : Result (Option T) := ok q.contents.head?

/-- `remove` past the end returns `None` and leaves the queue unchanged. -/
def remove (q : VecDeque T A) (i : Usize) : Result (Option T × VecDeque T A) :=
  match q.contents[i.val]? with
  | none => ok (none, q)
  | some x => ok (some x, ⟨q.contents.eraseIdx i.val, moved (2 + i.val) q.ring q.contents.length⟩)

/-- `insert` panics past the end. -/
def insert (q : VecDeque T A) (i : Usize) (x : T) : Result (VecDeque T A) :=
  if i.val ≤ q.contents.length then
    ok ⟨q.contents.insertIdx i.val x, moved (2 + Usize.max + i.val) q.ring q.contents.length⟩
  else fail .panic

/-- The length is a word. A longer queue cannot exist, so it has no length. -/
def len (q : VecDeque T A) : Result Usize := UScalar.tryMk .Usize q.contents.length

/-- The contents, cut at the wrap point. A slice cannot exceed the address
    space, so a longer queue, which cannot exist, has no slices. -/
def as_slices (q : VecDeque T A) : Result (Slice T × Slice T) :=
  if fits : q.contents.length ≤ Usize.max then
    ok (Slice.from (q.contents.take q.ring) ((List.length_take_le' _ _).trans fits),
        Slice.from (q.contents.drop q.ring) ((List.length_drop.trans_le (Nat.sub_le _ _)).trans fits))
  else fail .panic

def Insts.CoreCloneClone.clone (value : core.clone.Clone T) (_ : core.clone.Clone A)
    (q : VecDeque T A) : Result (VecDeque T A) := do
  let contents ← q.contents.mapM value.clone
  ok ⟨contents, moved 2 q.ring q.contents.length⟩

end alloc.collections.vec_deque.VecDeque

def alloc.collections.vec_deque.VecDequeTGlobal.Insts.CoreDefaultDefault.default (T : Type) :
    Result (alloc.collections.vec_deque.VecDeque T Aeneas.Std.alloc.alloc.Global) := ok ⟨[], 0⟩

/-! ## Ordered entries -/

/-- The value stored under `k`, by the instance's comparison. -/
def Entries.find {K V Q : Type} (key : K → Result Q) (cmp : Q → Q → Result Ordering) (k : Q) :
    List (K × V) → Result (Option V)
  | [] => ok none
  | (t, v) :: rest => do
    let stored ← key t
    let order ← cmp k stored
    match order with
    | Ordering.eq => ok (some v)
    | _ => Entries.find key cmp k rest

/-- The entries before and after `k`'s, with its key and value. -/
def Entries.split {K V Q : Type} (key : K → Result Q) (cmp : Q → Q → Result Ordering) (k : Q) :
    List (K × V) → Result (Option (List (K × V) × K × V × List (K × V)))
  | [] => ok none
  | (t, w) :: rest => do
    let stored ← key t
    let order ← cmp k stored
    match order with
    | Ordering.eq => ok (some ([], t, w, rest))
    | _ =>
      let found ← Entries.split key cmp k rest
      match found with
      | none => ok none
      | some (before, u, x, after) => ok (some ((t, w) :: before, u, x, after))

/-- Place a new key before the first greater one. -/
def Entries.place {K V : Type} (cmp : K → K → Result Ordering) (k : K) (v : V) :
    List (K × V) → Result (List (K × V))
  | [] => ok [(k, v)]
  | (t, w) :: rest => do
    let order ← cmp k t
    match order with
    | Ordering.lt => ok ((k, v) :: (t, w) :: rest)
    | _ =>
      let tail ← Entries.place cmp k v rest
      ok ((t, w) :: tail)

/-- Store `v` under `k`. An existing key is kept and its value replaced, as
    the library does. A new key goes to its place in ascending order. -/
def Entries.insert {K V : Type} (cmp : K → K → Result Ordering) (k : K) (v : V)
    (entries : List (K × V)) : Result (Option V × List (K × V)) := do
  let found ← Entries.split (Q := K) ok cmp k entries
  match found with
  | some (before, t, w, after) => ok (some w, before ++ (t, v) :: after)
  | none =>
    let placed ← Entries.place cmp k v entries
    ok (none, placed)

/-- Every entry but `k`'s. A map has at most one entry for a key. -/
def Entries.others {K V Q : Type} (key : K → Result Q) (cmp : Q → Q → Result Ordering) (k : Q) :
    List (K × V) → Result (List (K × V))
  | [] => ok []
  | (t, w) :: rest => do
    let stored ← key t
    let order ← cmp k stored
    let tail ← Entries.others key cmp k rest
    match order with
    | Ordering.eq => ok tail
    | _ => ok ((t, w) :: tail)

def Entries.remove {K V Q : Type} (key : K → Result Q) (cmp : Q → Q → Result Ordering) (k : Q)
    (entries : List (K × V)) : Result (Option V × List (K × V)) := do
  let old ← Entries.find key cmp k entries
  let kept ← Entries.others key cmp k entries
  ok (old, kept)

/-- The entries with a key below `k`, and the others. -/
def Entries.cut {K V Q : Type} (key : K → Result Q) (cmp : Q → Q → Result Ordering) (k : Q) :
    List (K × V) → Result (List (K × V) × List (K × V))
  | [] => ok ([], [])
  | e :: rest => do
    let stored ← key e.1
    let order ← cmp k stored
    let tail ← Entries.cut key cmp k rest
    match order with
    | Ordering.gt => ok (e :: tail.1, tail.2)
    | _ => ok (tail.1, e :: tail.2)

/-! ## `BTreeMap` -/

def alloc.collections.btree.map.BTreeMapKVGlobal.Insts.CoreDefaultDefault.default (K V : Type) :
    Result (alloc.collections.btree.map.BTreeMap K V Aeneas.Std.alloc.alloc.Global) := ok ⟨[]⟩

namespace alloc.collections.btree.map

variable {K V A Q : Type}

def BTreeMapKVGlobal.new (K V : Type) : Result (BTreeMap K V Aeneas.Std.alloc.alloc.Global) := ok ⟨[]⟩

namespace BTreeMap

def get (_ : core.alloc.AllocatorClone A) (key : core.borrow.Borrow K Q) (_ : core.cmp.Ord K)
    (ord : core.cmp.Ord Q) (m : BTreeMap K V A) (k : Q) : Result (Option V) :=
  Entries.find key.borrow ord.cmp k m.entries

/-- The write-back stores a new value under the key that was found. -/
def get_mut (_ : core.alloc.AllocatorClone A) (key : core.borrow.Borrow K Q)
    (_ : core.cmp.Ord K) (ord : core.cmp.Ord Q) (m : BTreeMap K V A) (k : Q) :
    Result (Option V × (Option V → BTreeMap K V A)) := do
  let found ← Entries.split key.borrow ord.cmp k m.entries
  match found with
  | none => ok (none, fun _ => m)
  | some (before, t, w, after) =>
    ok (some w, fun
      | none => m
      | some v => ⟨before ++ (t, v) :: after⟩)

def insert (_ : core.alloc.AllocatorClone A) (ord : core.cmp.Ord K) (m : BTreeMap K V A)
    (k : K) (v : V) : Result (Option V × BTreeMap K V A) := do
  let (old, entries) ← Entries.insert ord.cmp k v m.entries
  ok (old, ⟨entries⟩)

def remove (_ : core.alloc.AllocatorClone A) (key : core.borrow.Borrow K Q) (_ : core.cmp.Ord K)
    (ord : core.cmp.Ord Q) (m : BTreeMap K V A) (k : Q) : Result (Option V × BTreeMap K V A) := do
  let (old, entries) ← Entries.remove key.borrow ord.cmp k m.entries
  ok (old, ⟨entries⟩)

def is_empty (_ : core.alloc.AllocatorClone A) (m : BTreeMap K V A) : Result Bool :=
  ok m.entries.isEmpty

def len (_ : core.alloc.AllocatorClone A) (m : BTreeMap K V A) : Result Usize :=
  UScalar.tryMk .Usize m.entries.length

def into_values (_ : core.alloc.AllocatorClone A) (m : BTreeMap K V A) :
    Result (IntoValues K V A) := ok ⟨m.entries⟩

def pop_last (_ : core.alloc.AllocatorClone A) (_ : core.cmp.Ord K) (m : BTreeMap K V A) :
    Result (Option (K × V) × BTreeMap K V A) :=
  ok (m.entries.getLast?, ⟨m.entries.dropLast⟩)

/-- `split_off` returns the entries from `k` on. The map keeps the others. -/
def split_off (_ : core.alloc.AllocatorClone A) (ord : core.cmp.Ord Q) (key : core.borrow.Borrow K Q)
    (_ : core.cmp.Ord K) (_ : core.clone.Clone A) (m : BTreeMap K V A) (k : Q) :
    Result (BTreeMap K V A × BTreeMap K V A) := do
  let parts ← Entries.cut key.borrow ord.cmp k m.entries
  ok (⟨parts.2⟩, ⟨parts.1⟩)

def Insts.CoreCloneClone.clone (key : core.clone.Clone K) (value : core.clone.Clone V)
    (_ : core.alloc.AllocatorClone A) (m : BTreeMap K V A) : Result (BTreeMap K V A) := do
  let entries ← m.entries.mapM fun (e : K × V) => do
    let k ← key.clone e.1
    let v ← value.clone e.2
    ok (k, v)
  ok ⟨entries⟩

end BTreeMap

end alloc.collections.btree.map

/-! ## The entry API and ranges of `BTreeMap`

`Entry` and the bounds are generated with the roots that use them. -/

section Ledger

variable {K V A Q : Type}

namespace alloc.collections.btree.map

/-- The map around an entry. -/
def entry.Entry.close : entry.Entry K V A → BTreeMap K V A
  | .Vacant e => ⟨e.before ++ e.after⟩
  | .Occupied e => ⟨e.before ++ (e.key, e.value) :: e.after⟩

/-- The entry of `k`: the entries before and after it, and its value if it has one. -/
def BTreeMap.entry (_ : core.alloc.AllocatorClone A) (ord : core.cmp.Ord K) (m : BTreeMap K V A)
    (k : K) : Result (entry.Entry K V A × (entry.Entry K V A → BTreeMap K V A)) := do
  let found ← Entries.split (Q := K) ok ord.cmp k m.entries
  match found with
  | some (before, stored, v, after) => ok (.Occupied ⟨before, stored, v, after⟩, entry.Entry.close)
  | none =>
    let parts ← Entries.cut ok ord.cmp k m.entries
    ok (.Vacant ⟨parts.1, k, parts.2⟩, entry.Entry.close)

/-- `or_default` stores the default under a missing key. -/
def entry.Entry.or_default (_ : core.cmp.Ord K) (default : core.default.Default V)
    (_ : core.alloc.AllocatorClone A) (e : entry.Entry K V A) :
    Result (V × (V → entry.Entry K V A)) :=
  match e with
  | .Occupied e => ok (e.value, fun v => .Occupied { e with value := v })
  | .Vacant e => do
    let v ← default.default
    ok (v, fun v => .Occupied ⟨e.before, e.key, v, e.after⟩)

/-- `range` from a key on, the one shape that Days uses. Every other shape
    fails here, so no theorem can use its result. -/
def BTreeMap.range {T R : Type} (_ : core.alloc.AllocatorClone A) (ord : core.cmp.Ord T)
    (key : core.borrow.Borrow K T) (_ : core.cmp.Ord K) (bounds : core.ops.range.RangeBounds R T)
    (m : BTreeMap K V A) (r : R) : Result (Range K V) := do
  let low ← bounds.start_bound r
  let high ← bounds.end_bound r
  match low, high with
  | .Included k, .Unbounded =>
    let parts ← Entries.cut key.borrow ord.cmp k m.entries
    ok ⟨parts.2⟩
  | _, _ => fail .panic

def Range.Insts.CoreIterTraitsIteratorIteratorPairSharedAKSharedAV.next (it : Range K V) :
    Result (Option (K × V) × Range K V) := ok (it.rest.head?, ⟨it.rest.tail⟩)

def IntoValues.Insts.CoreIterTraitsIteratorIterator.next (_ : core.alloc.AllocatorClone A)
    (it : IntoValues K V A) : Result (Option V × IntoValues K V A) :=
  ok (it.rest.head?.map Prod.snd, ⟨it.rest.tail⟩)

end alloc.collections.btree.map

def core.ops.range.RangeFrom.Insts.CoreOpsRangeRangeBounds.start_bound {T : Type}
    (r : core.ops.range.RangeFrom T) : Result (core.ops.range.Bound T) := ok (.Included r.start)

def core.ops.range.RangeFrom.Insts.CoreOpsRangeRangeBounds.end_bound {T : Type}
    (_ : core.ops.range.RangeFrom T) : Result (core.ops.range.Bound T) := ok .Unbounded

end Ledger

/-! ## `BTreeSet` -/

namespace alloc.collections.btree.set

variable {A Q : Type}

/-- A set's entries as map entries without values. -/
def BTreeSet.units (s : BTreeSet T A) : List (T × Unit) := s.entries.map fun x => (x, ())

def BTreeSet.insert (_ : core.alloc.AllocatorClone A) (ord : core.cmp.Ord T) (s : BTreeSet T A)
    (x : T) : Result (Bool × BTreeSet T A) := do
  let (old, entries) ← Entries.insert ord.cmp x () s.units
  ok (old.isNone, ⟨entries.map Prod.fst⟩)

def BTreeSet.remove (_ : core.alloc.AllocatorClone A) (key : core.borrow.Borrow T Q)
    (_ : core.cmp.Ord T) (ord : core.cmp.Ord Q) (s : BTreeSet T A) (x : Q) :
    Result (Bool × BTreeSet T A) := do
  let (old, entries) ← Entries.remove key.borrow ord.cmp x s.units
  ok (old.isSome, ⟨entries.map Prod.fst⟩)

/-- A set larger than the address space cannot exist. -/
def BTreeSetTGlobal.new (T : Type) : Result (BTreeSet T Aeneas.Std.alloc.alloc.Global) := ok ⟨[]⟩
def BTreeSetTGlobal.Insts.CoreDefaultDefault.default (T : Type) :
    Result (BTreeSet T Aeneas.Std.alloc.alloc.Global) := ok ⟨[]⟩

def BTreeSet.contains (_ : core.alloc.AllocatorClone A) (key : core.borrow.Borrow T Q)
    (_ : core.cmp.Ord T) (ord : core.cmp.Ord Q) (s : BTreeSet T A) (x : Q) : Result Bool := do
  let found ← Entries.find key.borrow ord.cmp x s.units
  ok found.isSome

def BTreeSet.Insts.CoreCloneClone.clone (value : core.clone.Clone T)
    (_ : core.alloc.AllocatorClone A) (s : BTreeSet T A) : Result (BTreeSet T A) := do
  let entries ← s.entries.mapM value.clone
  ok ⟨entries⟩

def BTreeSet.len (_ : core.alloc.AllocatorClone A) (s : BTreeSet T A) : Result Usize :=
  if s.entries.length ≤ Usize.max then ok ⟨BitVec.ofNat _ s.entries.length⟩ else fail .panic

def BTreeSet.iter (_ : core.alloc.AllocatorClone A) (s : BTreeSet T A) : Result (Iter T) :=
  ok ⟨s.entries⟩

def Iter.Insts.CoreIterTraitsIteratorIteratorSharedAT.next (it : Iter T) :
    Result (Option T × Iter T) :=
  ok (it.rest.head?, ⟨it.rest.tail⟩)

/-- `range` from an element on, as for a map. -/
def BTreeSet.range {K R : Type} (_ : core.alloc.AllocatorClone A) (ord : core.cmp.Ord K)
    (key : core.borrow.Borrow T K) (_ : core.cmp.Ord T) (bounds : core.ops.range.RangeBounds R K)
    (s : BTreeSet T A) (r : R) : Result (Range T) := do
  let low ← bounds.start_bound r
  let high ← bounds.end_bound r
  match low, high with
  | .Included k, .Unbounded =>
    let parts ← Entries.cut key.borrow ord.cmp k s.units
    ok ⟨parts.2.map Prod.fst⟩
  | _, _ => fail .panic

def Range.Insts.CoreIterTraitsIteratorIteratorSharedAT.next (it : Range T) :
    Result (Option T × Range T) := ok (it.rest.head?, ⟨it.rest.tail⟩)

end alloc.collections.btree.set

/-! ## `BigUint` -/

namespace num_bigint.biguint.BigUint.Insts

abbrev Big := num_bigint.biguint.BigUint

def CoreOpsArithAddBigUintBigUint.add (a b : Big) : Result Big := ok (Nat.add a b)
def CoreOpsArithAddAssignU64.add_assign (a : Big) (b : U64) : Result Big := ok (Nat.add a b.val)
def CoreOpsArithMulBigUintBigUint.mul (a b : Big) : Result Big := ok (Nat.mul a b)

/-- Subtraction panics when the result would be negative. -/
def CoreOpsArithSubBigUintBigUint.sub (a b : Big) : Result Big :=
  if Nat.ble b a then ok (Nat.sub a b) else fail .panic

/-- Division and remainder panic on a zero divisor. -/
def CoreOpsArithDivBigUintBigUint.div (a b : Big) : Result Big :=
  if Nat.beq b 0 then fail .panic else ok (Nat.div a b)
def CoreOpsArithRemBigUintBigUint.rem (a b : Big) : Result Big :=
  if Nat.beq b 0 then fail .panic else ok (Nat.mod a b)

def Num_traitsIdentitiesOne.one : Result Big := ok (1 : Nat)
def Num_traitsIdentitiesOne.set_one (_ : Big) : Result Big := ok (1 : Nat)
def Num_traitsIdentitiesOne.is_one (a : Big) : Result Bool := ok (Nat.beq a 1)
def Num_traitsIdentitiesZero.zero : Result Big := ok (0 : Nat)
def Num_traitsIdentitiesZero.is_zero (a : Big) : Result Bool := ok (Nat.beq a 0)

def CoreCmpPartialEqBigUint.eq (a b : Big) : Result Bool := ok (Nat.beq a b)
def CoreCmpOrd.cmp (a b : Big) : Result Ordering := ok (compareOfLessAndEq (α := Nat) a b)
def CoreCmpPartialOrdBigUint.partial_cmp (a b : Big) : Result (Option Ordering) :=
  ok (some (compareOfLessAndEq (α := Nat) a b))
def CoreCloneClone.clone (a : Big) : Result Big := ok a
def CoreConvertFromU8.from (a : U8) : Result Big := ok a.val
def CoreConvertFromU64.from (a : U64) : Result Big := ok a.val

/-- Parsing is not modelled. The arms never call it; the `Num` instance
    only names it. Every call fails here, so no theorem can use a result. -/
def Num_traitsNumParseBigIntError.from_str_radix (_ : Str) (_ : U32) :
    Result (core.result.Result Big num_bigint.ParseBigIntError) := fail .panic

namespace Num_integerIntegerParseBigIntError

def div_floor (a b : Big) : Result Big := CoreOpsArithDivBigUintBigUint.div a b
def mod_floor (a b : Big) : Result Big := CoreOpsArithRemBigUintBigUint.rem a b
def div_rem (a b : Big) : Result (Big × Big) :=
  if Nat.beq b 0 then fail .panic else ok (Nat.div a b, Nat.mod a b)
def div_mod_floor (a b : Big) : Result (Big × Big) := div_rem a b
def gcd (a b : Big) : Result Big := ok (Nat.gcd a b)
def lcm (a b : Big) : Result Big := ok (Nat.lcm a b)
/-- `num-integer`: only zero is a multiple of zero. -/
def is_multiple_of (a b : Big) : Result Bool :=
  ok (if Nat.beq b 0 then Nat.beq a 0 else Nat.beq (Nat.mod a b) 0)
def is_even (a : Big) : Result Bool := ok (Nat.beq (Nat.mod a 2) 0)
def is_odd (a : Big) : Result Bool := ok (Nat.beq (Nat.mod a 2) 1)

end Num_integerIntegerParseBigIntError

end num_bigint.biguint.BigUint.Insts

end RustTime
