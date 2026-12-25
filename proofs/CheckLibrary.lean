import Lean
import Proof.Time.FunsExternal

/-! Replay random operation sequences of the real library types through
their models. `tests/library_models.rs` records each result. A mismatch
fails with the sequence, the step and both results. -/

open Lean Aeneas Aeneas.Std RustTime
open RustTime.alloc.collections

def fail {α : Type} (what : String) (step : Nat) (note : String) : Except String α :=
  .error s!"{what} model differs at step {step}: {note}"

def run {α : Type} (what : String) (step : Nat) (r : Result α) : Except String α :=
  match r.match with
  | .ok x => .ok x
  | .vis _ _ => fail what step "the model fails"
  | .div => fail what step "the model diverges"

def word (n : Nat) : U64 := ⟨BitVec.ofNat _ n⟩
def index (n : Nat) : Usize := ⟨BitVec.ofNat _ n⟩

def equal {α : Type} [BEq α] [Repr α] (what : String) (step : Nat) (model library : α) :
    Except String Unit :=
  if model == library then .ok () else
    fail what step s!"model {reprStr model}, library {reprStr library}"

/-- The instances the arms use: words, and pairs of words in lexicographic order. -/
def words (ty : UScalarTy) : core.cmp.Ord (UScalar ty) :=
  let eq : core.cmp.PartialEq (UScalar ty) (UScalar ty) := { eq := fun a b => .ok (a.val == b.val) }
  let order (a b : UScalar ty) := compare a.val b.val
  { eqInst := { partialEqInst := eq }
    partialOrdInst := { partialEqInst := eq, partial_cmp := fun a b => .ok (some (order a b)) }
    cmp := fun a b => .ok (order a b) }

abbrev Key := Usize × Usize

def pairs : core.cmp.Ord Key :=
  let w := words .Usize
  let eq : core.cmp.PartialEq Key Key :=
    { eq := Pair.Insts.CoreCmpPartialEqPair.eq w.eqInst.partialEqInst w.eqInst.partialEqInst }
  { eqInst := { partialEqInst := eq }
    partialOrdInst :=
      { partialEqInst := eq
        partial_cmp := Pair.Insts.CoreCmpPartialOrdPair.partial_cmp w.partialOrdInst w.partialOrdInst }
    cmp := Pair.Insts.CoreCmpOrd.cmp w w }

def allocator : core.alloc.AllocatorClone Unit := ⟨{ clone := .ok }⟩

def self (α : Type) : core.borrow.Borrow α α := ⟨.ok⟩
def copied (α : Type) : core.clone.Clone α := { clone := .ok }

abbrev Step (σ : Type) := σ → Nat → Json → Except String σ

def item (j : Json) (i : Nat) : Except String Json := j.getArrVal? i
def nat (j : Json) (i : Nat) : Except String Nat := do (← item j i).getNat?
def maybe (j : Json) (i : Nat) : Except String (Option Nat) := do
  match ← item j i with
  | .null => return none
  | x => return some (← x.getNat?)
def nats (j : Json) : Except String (List Nat) := do (← j.getArr?).toList.mapM Json.getNat?

def deque : Step (vec_deque.VecDeque U64 Unit) := fun q step j => do
  let what := "VecDeque"
  let arg ← nat j 1
  match ← (← item j 0).getStr? with
  | "push_back" => run what step (vec_deque.VecDeque.push_back q (word arg))
  | "push_front" => run what step (vec_deque.VecDeque.push_front q (word arg))
  | "pop_front" =>
    let (x, q) ← run what step (vec_deque.VecDeque.pop_front q)
    equal what step (x.map (·.val)) (← maybe j 2)
    return q
  | "remove" =>
    let (x, q) ← run what step (vec_deque.VecDeque.remove q (index arg))
    equal what step (x.map (·.val)) (← maybe j 2)
    return q
  | "insert" =>
    let q ← run what step (vec_deque.VecDeque.insert q (index arg) (word (← nat j 2)))
    if (run what step (vec_deque.VecDeque.insert q (index (q.contents.length + 1)) (word 0))).isOk then
      fail what step "an insertion past the end succeeds"
    return q
  | "contents" =>
    let q ← run what step (vec_deque.VecDeque.Insts.CoreCloneClone.clone (copied U64) (copied Unit) q)
    let size ← run what step (vec_deque.VecDeque.len q)
    equal what step size.val arg
    let front ← run what step (vec_deque.VecDeque.front q)
    equal what step (front.map (·.val)) (← maybe (← item j 2) 0)
    let (left, right) ← run what step (vec_deque.VecDeque.as_slices q)
    equal what step ((left.val ++ right.val).map (·.val)) (← nats (← item j 3))
    return q
  | other => fail what step s!"unknown operation {other}"

def rows (m : btree.map.BTreeMap Key U64 Unit) : List (List Nat) :=
  m.entries.map fun e => [e.1.1.val, e.1.2.val, e.2.val]

def map : Step (btree.map.BTreeMap Key U64 Unit) := fun m step j => do
  let what := "BTreeMap"
  let key ← item j 1
  let k : Key := (index (← nat key 0), index (← nat key 1))
  let v := word (← nat j 2)
  let expected ← maybe j 3
  let operation : Result (Option U64 × btree.map.BTreeMap Key U64 Unit) :=
    match ← (← item j 0).getStr? with
    | "insert" => btree.map.BTreeMap.insert allocator pairs m k v
    | "remove" => btree.map.BTreeMap.remove allocator (self Key) pairs pairs m k
    | "get" => do
      let old ← btree.map.BTreeMap.get allocator (self Key) pairs pairs m k
      .ok (old, m)
    | "get_mut" => do
      let (old, back) ← btree.map.BTreeMap.get_mut allocator (self Key) pairs pairs m k
      .ok (old, back (old.map fun _ => v))
    | "or_default" => do
      let (e, close) ← btree.map.BTreeMap.entry allocator pairs m k
      let (old, back) ← btree.map.entry.Entry.or_default pairs ⟨.ok (word 0)⟩ allocator e
      .ok (none, close (back (word (old.val ^^^ v.val))))
    | "range" => do
      let it ← btree.map.BTreeMap.range allocator pairs (self Key) pairs
        ⟨core.ops.range.RangeFrom.Insts.CoreOpsRangeRangeBounds.start_bound,
          core.ops.range.RangeFrom.Insts.CoreOpsRangeRangeBounds.end_bound⟩ m ⟨k⟩
      let (first, _) ←
        btree.map.Range.Insts.CoreIterTraitsIteratorIteratorPairSharedAKSharedAV.next it
      .ok (first.map (·.2), m)
    | "pop_last" => do
      let (last, m) ← btree.map.BTreeMap.pop_last allocator pairs m
      .ok (last.map (·.2), m)
    | "split_off" => do
      let (_, m) ← btree.map.BTreeMap.split_off allocator pairs (self Key) pairs (copied Unit) m k
      .ok (none, m)
    | _ => .fail .panic
  if (← (← item j 0).getStr?) == "split_off" then
    let (cut, _) ← run what step
      (btree.map.BTreeMap.split_off allocator pairs (self Key) pairs (copied Unit) m k)
    equal what step (rows cut) (← (← (← item j 5).getArr?).toList.mapM nats)
  let (old, m) ← run what step operation
  equal what step (old.map (·.val)) expected
  equal what step (← run what step (btree.map.BTreeMap.is_empty allocator m))
    (← (← item j 6).getBool?)
  let size ← run what step (btree.map.BTreeMap.len allocator m)
  equal what step size.val (← nat j 7)
  let least ← run what step do
    let it ← btree.map.BTreeMap.into_values allocator m
    btree.map.IntoValues.Insts.CoreIterTraitsIteratorIterator.next allocator it
  equal what step (least.1.map (·.val)) (← maybe j 8)
  let copy ← run what step
    (btree.map.BTreeMap.Insts.CoreCloneClone.clone (copied Key) (copied U64) allocator m)
  equal what step (rows copy)
    (← (← (← item j 4).getArr?).toList.mapM nats)
  return m

/-- Every element an iterator returns, bounded by the set's size. -/
def drain (what : String) (step : Nat) : Nat → btree.set.Iter U64 → Except String (List Nat)
  | 0, it => do
    let (x, _) ← run what step (btree.set.Iter.Insts.CoreIterTraitsIteratorIteratorSharedAT.next it)
    if x.isSome then fail what step "the iterator outlasts the set" else return []
  | n + 1, it => do
    let (x, it) ← run what step (btree.set.Iter.Insts.CoreIterTraitsIteratorIteratorSharedAT.next it)
    match x with
    | none => fail what step "the iterator ends early"
    | some x => return x.val :: (← drain what step n it)

def set : Step (btree.set.BTreeSet U64 Unit) := fun s step j => do
  let what := "BTreeSet"
  let x := word (← nat j 1)
  let ord := words .U64
  let (changed, s) ← match ← (← item j 0).getStr? with
    | "insert" => run what step (btree.set.BTreeSet.insert allocator ord s x)
    | "remove" => run what step (btree.set.BTreeSet.remove allocator (self U64) ord ord s x)
    | other => fail what step s!"unknown operation {other}"
  equal what step changed (← (← item j 2).getBool?)
  let s ← run what step (btree.set.BTreeSet.Insts.CoreCloneClone.clone (copied U64) allocator s)
  equal what step (← run what step (btree.set.BTreeSet.contains allocator (self U64) ord ord s
    (word (← nat j 5)))) (← (← item j 6).getBool?)
  let size ← run what step (btree.set.BTreeSet.len allocator s)
  equal what step size.val (← nat j 3)
  let it ← run what step (btree.set.BTreeSet.iter allocator s)
  equal what step (← drain what step size.val it) (← nats (← item j 4))
  let mut range ← run what step (btree.set.BTreeSet.range allocator ord (self U64) ord
    ⟨core.ops.range.RangeFrom.Insts.CoreOpsRangeRangeBounds.start_bound,
      core.ops.range.RangeFrom.Insts.CoreOpsRangeRangeBounds.end_bound⟩ s ⟨word (← nat j 5)⟩)
  for i in [0, 1, 2] do
    let (x, rest) ← run what step
      (btree.set.Range.Insts.CoreIterTraitsIteratorIteratorSharedAT.next range)
    equal what step (x.map (·.val)) (← maybe (← item j 7) i)
    range := rest
  return s

/-- The heaviest word first, then by index. -/
def heaviestFirst : core.ops.function.FnMut Unit (Usize × U64) Key :=
  let key (e : Usize × U64) : Key := (index (2 ^ 64 - 1 - e.2.val), e.1)
  { FnOnceInst := { call_once := fun _ e => .ok (key e) }
    call_mut := fun _ e => .ok (key e, ()) }

def slice : Step Unit := fun _ step j => do
  let what := "slice"
  let input := (← nats (← item j 0)).map word
  let boxed ← run what step (sliceOf input)
  let copy ← run what step (BoxSlice.Insts.CoreCloneClone.clone (copied U64) (copied Unit) boxed)
  let sorted ← run what step (core.slice.Slice.sort_unstable (words .U64) copy)
  equal what step (sorted.val.map (·.val)) (← nats (← item j 1))
  let (joined, rest) ← run what step (alloc.vec.Vec.append Unit ⟨boxed⟩ ⟨sorted⟩)
  equal what step (joined.val.map (·.val)) (← nats (← item j 2))
  equal what step (rest.val.map (·.val)) (← nats (← item j 3))
  let (first, back) ← run what step (core.option.Option.as_mut input.head?)
  let written := (back (first.map fun x => word (x.val + 1))).map (·.val)
  equal what step written (← maybe j 4)
  let ends ← item (← item j 5) 0
  equal what step ((← run what step (core.slice.Slice.first boxed)).map (·.val)) (← maybe ends 0)
  let (last, left) ← run what step (alloc.vec.Vec.pop Unit ⟨boxed⟩)
  equal what step (last.map (·.val)) (← maybe ends 1)
  equal what step (left.val.map (·.val)) (← nats (← item ends 2))
  let products ← item (← item j 5) 1
  let wide := index (← nat products 0)
  equal what step (← run what step (core.num.Usize.saturating_mul wide (index 1))).val (← nat products 1)
  equal what step (← run what step (core.num.Usize.saturating_mul wide (index 2))).val (← nat products 2)
  let order ← item (← item j 5) 2
  let pair (i : Nat) : Except String Key := do
    let x ← item order i
    return (index (← nat x 0), index (← nat x 1))
  let w := (words .Usize).partialOrdInst
  equal what step (← run what step (Pair.Insts.CoreCmpPartialOrdPair.ge w w (← pair 0) (← pair 1))) (← (← item order 2).getBool?)
  let entries := input.zipIdx.map fun (x, i) => (index i, x)
  let entries ← run what step (sliceOf entries)
  let heaviest ← run what step (core.slice.Slice.sort_unstable_by_key heaviestFirst pairs entries ())
  let heaviest ← run what step (alloc.vec.Vec.truncate Unit ⟨heaviest⟩ (index 5))
  equal what step (heaviest.val.map fun e => [e.1.val, e.2.val])
    (← (← (← item (← item j 5) 3).getArr?).toList.mapM nats)
  let bits ← item (← item j 5) 4
  let x := word (← nat bits 0)
  equal what step (← run what step (core.num.U64.trailing_zeros x)).val (← nat bits 1)
  equal what step ((← run what step (core.slice.raw.from_ref x)).val.map (·.val)) (← nats (← item bits 2))

open num_bigint.biguint.BigUint.Insts in
def natural : Step Unit := fun _ step j => do
  let what := "BigUint"
  let numeral (j : Json) (i : Nat) : Except String Nat := do
    let text ← (← item j i).getStr?
    match text.toNat? with
    | some n => return n
    | none => fail what step s!"not a numeral: {text}"
  let input ← item j 0
  let a ← numeral input 0
  let b ← numeral input 1
  let w := word (← numeral input 2)
  let library ← (List.range 8).mapM (numeral (← item j 1))
  let smaller ← (← item (← item j 2) 0).getBool?
  let same ← (← item (← item j 2) 1).getBool?
  let difference ← if smaller then pure 0 else run what step (CoreOpsArithSubBigUintBigUint.sub a b)
  if smaller && (run what step (CoreOpsArithSubBigUintBigUint.sub a b)).isOk then
    fail what step "a negative difference succeeds"
  equal what step
    [← run what step (CoreOpsArithAddBigUintBigUint.add a b),
     ← run what step (CoreOpsArithMulBigUintBigUint.mul a b),
     ← run what step (CoreOpsArithDivBigUintBigUint.div a b),
     ← run what step (CoreOpsArithRemBigUintBigUint.rem a b),
     ← run what step (Num_integerIntegerParseBigIntError.gcd a b),
     ← run what step (CoreOpsArithAddAssignU64.add_assign a w),
     difference,
     ← run what step (CoreConvertFromU64.from w)] library
  equal what step ((← run what step (CoreCmpOrd.cmp a b)) == .lt) smaller
  equal what step (← run what step (CoreCmpPartialEqBigUint.eq a b)) same

def replay {σ : Type} (start : σ) (step : Step σ) (sequences : Json) :
    Except String (Nat × Nat) := do
  let mut steps := 0
  let all ← sequences.getArr?
  for sequence in all do
    let mut state := start
    let mut i := 0
    for j in ← sequence.getArr? do
      state ← step state i j
      i := i + 1
    steps := steps + i
  return (all.size, steps)

def check (capture : Json) (field label : String) (result : Json → Except String (Nat × Nat)) :
    IO Unit := do
  let (sequences, steps) ← IO.ofExcept (capture.getObjVal? field >>= result)
  IO.println s!"PASS {label} matches the library on {sequences} sequences, {steps} steps"

def main (args : List String) : IO Unit := do
  let [path] := args | throw (IO.userError "expected a capture of library results")
  let capture ← IO.ofExcept (Json.parse (← IO.FS.readFile path))
  check capture "deque" "VecDeque" (replay ⟨[], 0⟩ deque)
  check capture "map" "BTreeMap" (replay ⟨[]⟩ map)
  check capture "set" "BTreeSet" (replay ⟨[]⟩ set)
  check capture "slice" "slice" (replay () slice)
  check capture "natural" "BigUint" (replay () natural)
