import Proof.TcpTimer.Order

namespace TcpTimerProof
open Aeneas.Std Result RustTcpTimer RustTcpTimer.event RustTcpTimer.scalar
open RustTcpTimer.alloc.collections.btree.map

abbrev borrow := core.borrow.Borrow.Blanket EventKey
abbrev order := EventKey.Insts.CoreCmpOrd
abbrev allocator := RustTcpTimer.alloc.alloc.Global.Insts.CoreAllocAllocatorClone
abbrev bounds := RustTcpTimer.core.ops.range.RangeInclusive.Insts.CoreOpsRangeRangeBounds EventKey

theorem contains_refines (t : SupersededTimer) (k : EventKey) :
    contains order (.Included (lower t)) (.Included (upper t)) k = ok (window t k) := by
  simp only [contains, endpoint, cmp_refines, bind_ok]
  apply congrArg
  apply Bool.eq_iff_iff.mpr
  rw [window_iff]
  have le (x y : DaysExecutor.EventKey) : x ≤ y ↔ x.lexLE y := Iff.rfl
  have lt (x y : DaysExecutor.EventKey) : x < y ↔ x.lexLT y := Iff.rfl
  split_ifs <;> simp [le, lt, DaysExecutor.EventKey.lexLE, DaysExecutor.EventKey.lexLT,
    key, DaysExecutor.EventKey.mk.injEq] at * <;> omega

theorem range_refines (t : SupersededTimer) (xs : List Entry) :
    BTreeMap.range allocator order borrow order bounds xs ⟨lower t, upper t, false⟩ =
      ok (xs.filter fun x => window t x.1) := by
  have hc : EventKey.Insts.CoreCmpOrd.cmp (lower t) (upper t) = ok .lt := by
    rw [cmp_refines, ite_eq_left (key_bounds_refines t).2]
  have valid : checkBounds order (.Included (lower t)) (.Included (upper t)) = ok () := by
    simp [checkBounds, endpoint, hc]
  simp only [BTreeMap.range,
    RustTcpTimer.core.ops.range.RangeInclusive.Insts.CoreOpsRangeRangeBounds.start_bound,
    RustTcpTimer.core.ops.range.RangeInclusive.Insts.CoreOpsRangeRangeBounds.end_bound,
    Bool.false_eq_true, ite_false, bind_ok, valid]
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rcases x with ⟨k, v⟩
    simp [subrange, core.borrow.Borrow.Blanket.borrow, contains_refines, ih, List.filter_cons]

abbrev iter := Range.Insts.CoreIterTraitsIteratorIteratorPairSharedAKSharedAV EventKey Event
abbrev test := remove_superseded_timer.closure.Insts.CoreOpsFunctionFnMutTupleShared4PairShared1EventKeyShared2EventBool

theorem find_refines (t : SupersededTimer) (xs : List Entry) :
    RustTcpTimer.core.iter.traits.iterator.Iterator.find.default iter test xs t =
      ok (xs.find? (fun x => candidate t x.2), (xs.dropWhile fun x => !candidate t x.2).tail) := by
  induction xs with
  | nil =>
    rw [RustTcpTimer.core.iter.traits.iterator.Iterator.find.default, loop.eq_1]
    simp [Range.Insts.CoreIterTraitsIteratorIteratorPairSharedAKSharedAV.next]
  | cons x xs ih =>
    rcases x with ⟨k, e⟩
    have next : Range.Insts.CoreIterTraitsIteratorIteratorPairSharedAKSharedAV.next ((k, e) :: xs) =
        ok (some (k, e), xs) := rfl
    have call : remove_superseded_timer.closure.Insts.CoreOpsFunctionFnMutTupleShared4PairShared1EventKeyShared2EventBool.call_mut
        t (k, e) = ok (candidate t e, t) := by
      simp [remove_superseded_timer.closure.Insts.CoreOpsFunctionFnMutTupleShared4PairShared1EventKeyShared2EventBool.call_mut,
        matches_refines]
    rw [RustTcpTimer.core.iter.traits.iterator.Iterator.find.default, loop.eq_1]
    cases hx : candidate t e <;> simp [next, call, hx]
    exact ih

theorem erase_hit (row : Entry) (pre post : List Entry)
    (first : ∀ x ∈ pre, key x.1 < key row.1) :
    BTreeMap.remove allocator borrow order order (pre ++ row :: post) row.1 =
      ok (some row.2, pre ++ post) := by
  simp only [BTreeMap.remove]
  induction pre with
  | nil =>
    rcases row with ⟨k, e⟩
    simp [erase, core.borrow.Borrow.Blanket.borrow, cmp_refines, DaysExecutor.EventKey.lt_irrefl]
  | cons x xs ih =>
    rcases x with ⟨k, e⟩
    have earlier : key k < key row.1 := first (k, e) (by simp)
    simp [erase, core.borrow.Borrow.Blanket.borrow, cmp_refines, earlier, ih fun y hy => first y (List.mem_cons_of_mem _ hy)]

end TcpTimerProof
