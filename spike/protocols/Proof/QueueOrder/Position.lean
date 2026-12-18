import Proof.QueueOrder.Iterator

namespace QueueOrderProof

open Aeneas Aeneas.Std Result
open Aeneas.Std.core.iter.traits.iterator (IteratorSliceIter IteratorEnumerate)
open RustQueueOrder.scalar RustQueueOrder.image
open RustQueueOrder.alloc.collections.vec_deque (VecDeque)
open RustQueueOrder.core.iter.adapters.filter (Filter)
open RustQueueOrder.core.iter.adapters.filter_map (FilterMap)
open Protocols (success)

abbrev Row := VecDeque U64 alloc.alloc.Global

def available (p : PfcQueueState) (i : Nat) : Bool :=
  (p.paused_by_controller.val[i]?.getD []).isEmpty

def eligibleHeads (q : PfcClassOrder) (p : PfcQueueState) : List U64 :=
  (q.classes.val.zipIdx.filter (fun e => available p e.2)).filterMap (fun e => e.1.items.head?)

def keys (q : PfcClassOrder) : List U64 :=
  (q.classes.val.map (·.items)).flatten

def below (k : Nat) (x : U64) : Bool := decide (x.val < k)

def rank (q : PfcClassOrder) (k : Nat) : Nat :=
  ((keys q).filter (below k)).length

def Sorted (q : PfcClassOrder) : Prop :=
  ∀ row ∈ q.classes.val, row.items.Pairwise (fun x y => x.val ≤ y.val)

private abbrev allowTest :=
  PfcClassOrder.first_unpaused_position.closure.Insts.CoreOpsFunctionFnMutTupleShared4PairUsizeShared2VecDequeU64GlobalBool
private abbrev frontKey :=
  PfcClassOrder.first_unpaused_position.closure_1.Insts.CoreOpsFunctionFnMutTuplePairUsizeShared2VecDequeU64GlobalOptionU64
private abbrev belowTest :=
  PfcClassOrder.first_unpaused_position.closure_2.closure.Insts.CoreOpsFunctionFnMutTupleShared5U64Bool
private abbrev countBelow :=
  PfcClassOrder.first_unpaused_position.closure_2.Insts.CoreOpsFunctionFnMutTupleShared2VecDequeU64GlobalUsize

private abbrev headIter :=
  FilterMap.Insts.CoreIterTraitsIteratorIterator
    (Filter.Insts.CoreIterTraitsIteratorIterator
      (IteratorEnumerate (IteratorSliceIter Row)) allowTest) frontKey

private abbrev rankIter :=
  RustQueueOrder.core.iter.adapters.map.Map.Insts.CoreIterTraitsIteratorIterator (IteratorSliceIter Row) countBelow

theorem class_count (q : PfcClassOrder) : q.classes.val.length = 8 := by
  exact q.classes.length_eq

theorem pause_count (p : PfcQueueState) : p.paused_by_controller.val.length = 8 := by
  exact p.paused_by_controller.length_eq

private theorem allow_run (p : PfcQueueState) (i : Usize) (r : Row) (valid : i.val < 8) :
    allowTest.call_mut p (i, r) = ok (available p i.val, p) := by
  have index : i.val < p.paused_by_controller.val.length := by rwa [pause_count]
  simp [PfcClassOrder.first_unpaused_position.closure.Insts.CoreOpsFunctionFnMutTupleShared4PairUsizeShared2VecDequeU64GlobalBool.call_mut,
    PfcQueueState.is_paused, Aeneas.Std.Array.index_usize, Aeneas.Std.Array.getElem?_Usize_eq,
    List.getElem?_eq_getElem index, RustQueueOrder.alloc.collections.btree.set.BTreeSet.is_empty, available]

private theorem front_run (e : Usize × Row) :
    frontKey.call_mut () e = ok (e.2.items.head?, ()) := by
  rcases e with ⟨i, row⟩
  simp only [PfcClassOrder.first_unpaused_position.closure_1.Insts.CoreOpsFunctionFnMutTuplePairUsizeShared2VecDequeU64GlobalOptionU64.call_mut,
    VecDeque.front, bind_ok]
  cases h : row.items.head? <;> simp [RustQueueOrder.core.option.OptionShared0T.copied, h]

private theorem heads_run (q : PfcClassOrder) (p : PfcQueueState) :
    ∃ least, RustQueueOrder.minimumFrom headIter core.cmp.OrdU64
      ⟨⟨⟨⟨q.classes.to_slice, 0⟩, 0#usize⟩, p⟩, ()⟩ none = ok least ∧
      least.map (·.val) = ((eligibleHeads q p).map (·.val)).min? := by
  have limit : 8 ≤ Usize.max := by
    rcases Usize.bounds_eq with h | h <;> rw [h] <;> simp [U32.max_eq, U64.max_eq]
  obtain ⟨ys, trace, zipper⟩ := (slice_trace q.classes.to_slice).enumerated 0#usize
    (by rw [Aeneas.Std.Array.val_to_slice, class_count]; exact limit)
  rw [Aeneas.Std.Array.val_to_slice, show (0#usize).val = 0 from rfl] at zipper
  have allowed := trace.filtered allowTest p (fun e => available p e.1.val) (by
    rintro ⟨i, r⟩ mem
    apply allow_run
    have member := List.mem_map_of_mem (f := indexPair) mem
    rw [zipper] at member
    have idx := (List.mem_zipIdx member).2.1
    simpa [class_count] using idx)
  have heads := allowed.filterMapped frontKey () (fun e => e.2.items.head?) (fun e _ => front_run e)
  obtain ⟨least, run, value⟩ := heads.minimum none
  refine ⟨least, run, ?_⟩
  rw [eligibleHeads, ← zipper, List.filter_map, List.filterMap_map]
  exact value

private theorem prefix_run (xs : List U64) (k : U64)
    (sorted : xs.Pairwise (fun x y => x.val ≤ y.val))
    (fits : xs.length ≤ Usize.max) :
    ∃ n, VecDeque.prefixLength belowTest xs k = ok n ∧
      n.val = (xs.filter (below k.val)).length := by
  induction xs with
  | nil => exact ⟨0#usize, rfl, rfl⟩
  | cons x xs ih =>
    rw [List.pairwise_cons] at sorted
    rw [List.length_cons] at fits
    simp only [VecDeque.prefixLength,
      PfcClassOrder.first_unpaused_position.closure_2.closure.Insts.CoreOpsFunctionFnMutTupleShared5U64Bool.call_mut,
      bind_ok, UScalar.lt_equiv, List.filter_cons, below]
    by_cases lt : x.val < k.val
    · obtain ⟨n, run, val⟩ := ih sorted.2 (by omega)
      have bound := List.length_filter_le (below k.val) xs
      obtain ⟨m, add, eq⟩ := success (Usize.add_spec (x := n) (y := 1#usize)
        (by rw [show (1#usize).val = 1 from rfl]; omega))
      refine ⟨m, ?_, ?_⟩
      · simp [lt, run, add]
      · simpa [lt, val, below] using eq
    · have empty : xs.filter (below k.val) = [] := by
        apply List.filter_eq_nil_iff.mpr
        intro y hy
        simp [below]
        exact Nat.le_trans (Nat.le_of_not_gt lt) (sorted.1 y hy)
      refine ⟨0#usize, ?_, ?_⟩
      · simp [lt]
      · simp [lt, empty]

private theorem row_fits (rows : List Row) (r : Row) (mem : r ∈ rows) :
    r.items.length ≤ (rows.map (·.items)).flatten.length := by
  induction rows with
  | nil => simp at mem
  | cons x xs ih =>
    simp only [List.map_cons, List.flatten_cons, List.length_append]
    rcases List.mem_cons.mp mem with eq | rest
    · rw [eq]
      omega
    · have h := ih rest
      omega

private theorem rank_as_sum (rows : List Row) (k : Nat) :
    (rows.map (fun r => (r.items.filter (below k)).length)).sum =
      (((rows.map (·.items)).flatten).filter (below k)).length := by
  induction rows with
  | nil => rfl
  | cons x xs ih => simp [List.filter_append, ih]

private theorem rank_run (q : PfcClassOrder) (k : U64)
    (sorted : Sorted q) (fits : (keys q).length ≤ Usize.max) :
    ∃ total, RustQueueOrder.sumFrom rankIter ⟨⟨q.classes.to_slice, 0⟩, k⟩ 0#usize = ok total ∧
      total.val = rank q k.val := by
  have trace := slice_trace q.classes.to_slice
  rw [Aeneas.Std.Array.val_to_slice] at trace
  obtain ⟨ns, mapped, vals⟩ := trace.mapped countBelow k
    (fun r => (r.items.filter (below k.val)).length) (by
      intro r mem
      obtain ⟨n, run, val⟩ := prefix_run r.items k (sorted r mem)
        (Nat.le_trans (row_fits _ _ mem) fits)
      refine ⟨n, ?_, val⟩
      simp [PfcClassOrder.first_unpaused_position.closure_2.Insts.CoreOpsFunctionFnMutTupleShared2VecDequeU64GlobalUsize.call_mut,
        VecDeque.partition_point, run])
  have v : (0#usize).val + (ns.map (·.val)).sum = rank q k.val := by
    rw [vals, rank_as_sum]
    exact Nat.zero_add _
  obtain ⟨n, run, val⟩ := mapped.sum 0#usize (by
    rw [v]
    exact Nat.le_trans (List.length_filter_le _ _) fits)
  exact ⟨n, run, val.trans v⟩

/-- The machine operation computes the rank of the smallest unpaused front key.
    Each class is sorted for partition_point and the queue length fits usize. -/
theorem first_unpaused_position_refines (q : PfcClassOrder) (p : PfcQueueState)
    (sorted : Sorted q) (fits : (keys q).length ≤ Usize.max) :
    ∃ slot, q.first_unpaused_position p = ok slot ∧
      slot.map (·.val) = ((eligibleHeads q p).map (·.val)).min?.map (rank q) := by
  obtain ⟨least, run, val⟩ := heads_run q p
  simp only [PfcClassOrder.first_unpaused_position, lift, core.slice.Slice.iter,
    core.iter.traits.iterator.Iterator.enumerate.trait_default,
    core.iter.traits.iterator.Iterator.enumerate.default,
    RustQueueOrder.core.iter.traits.iterator.Iterator.filter.default,
    RustQueueOrder.core.iter.traits.iterator.Iterator.filter_map.default,
    RustQueueOrder.core.iter.traits.iterator.Iterator.min.default,
    RustQueueOrder.core.iter.traits.iterator.Iterator.map.default,
    RustQueueOrder.core.iter.traits.iterator.Iterator.sum.default,
    RustQueueOrder.Usize.Insts.CoreIterTraitsAccumSumUsize.sum, bind_ok]
  rw [run, bind_ok, ← val]
  cases least with
  | none =>
    refine ⟨none, ?_, rfl⟩
    simp [RustQueueOrder.core.option.Option.Insts.CoreOpsTry_traitTry.branch,
      RustQueueOrder.core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionNever.from_residual,
      RustQueueOrder.core.intrinsics.assume, massert,
      show read_discriminant (none : Option Never) = 0#isize from rfl]
  | some k =>
    obtain ⟨total, sum, eq⟩ := rank_run q k sorted fits
    refine ⟨some total, ?_, congrArg some eq⟩
    simp only [RustQueueOrder.core.option.Option.Insts.CoreOpsTry_traitTry.branch, bind_ok]
    rw [sum, bind_ok]

end QueueOrderProof
