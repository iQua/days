import Proof.TcpTimer.Peek

namespace TcpTimerProof
open Aeneas.Std Result RustTcpTimer.event RustTcpTimer.fel

def firstBucket (x : U64) := x.bv.ctz.toNat

/-- Non-timer summary used by the concrete radix queue. -/
def competingTime (s : RadixFutureEvents) : Option U64 :=
  if s.current.entries.isEmpty then
    if s.non_empty = 0#u64 then none else s.bucket_min.val[firstBucket s.non_empty]?
  else some s.last_time_ns

def nextTime : Option U64 → Option U64 → Option U64
  | none, t => t
  | q, none => q
  | some a, some b => some (if b.val < a.val then b else a)

theorem first_bucket (x : U64) (h : x ≠ 0#u64) :
    firstBucket x < 64 ∧ x.bv.getLsbD (firstBucket x) = true ∧
      ∀ j < firstBucket x, x.bv.getLsbD j = false := by
  have ne : x.bv ≠ 0#64 := by
    intro eq
    apply h
    cases x
    exact congrArg UScalar.mk eq
  exact ⟨BitVec.lt_def.mp (BitVec.ctz_lt_iff_ne_zero.mpr ne),
    BitVec.getLsbD_true_ctz_of_ne_zero ne, fun _ hj => BitVec.getLsbD_false_of_lt_ctz hj⟩

theorem trailing_zeros (x : U64) :
    ∃ i, RustTcpTimer.core.num.U64.trailing_zeros x = ok i ∧
      i.val = firstBucket x ∧ (UScalar.cast .Usize i).val = firstBucket x ∧
      (x = 0#u64 → i.val = 64) := by
  have zero : x = 0#u64 → firstBucket x = 64 := by
    rintro rfl
    decide +kernel
  have bound : firstBucket x ≤ 64 := by
    by_cases h : x = 0#u64
    · exact Nat.le_of_eq (zero h)
    · exact Nat.le_of_lt (first_bucket x h).1
  let i : U32 := ⟨x.bv.ctz.setWidth 32⟩
  have val : i.val = firstBucket x := by
    change (x.bv.ctz.setWidth 32).toNat = firstBucket x
    rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt]
    · rfl
    · change firstBucket x < 2^32
      omega
  refine ⟨i, rfl, val, ?_, val.symm ▸ zero⟩
  rw [UScalar.cast_val_eq, val, UScalarTy.Usize_numBits_eq, Nat.mod_eq_of_lt]
  rcases System.Platform.numBits_eq with h | h <;> rw [h] <;> omega

private theorem min_time (a b : U64) :
    core.cmp.impls.OrdU64.min a b = if b.val < a.val then b else a := by
  rw [UScalar.eq_equiv, core.cmp.impls.OrdU64.min_val]
  split <;> omega

private theorem read_summary (s : RadixFutureEvents) :
    (if s.current.entries.isEmpty then
      if s.non_empty != 0#u64 then do
        let i ← RustTcpTimer.core.num.U64.trailing_zeros s.non_empty
        let idx ← lift (UScalar.cast .Usize i)
        let t ← Aeneas.Std.Array.index_usize s.bucket_min idx
        ok (some t)
      else ok none
    else ok (some s.last_time_ns)) = ok (competingTime s) := by
  unfold competingTime
  split
  · by_cases h : s.non_empty = 0#u64
    · simp [h]
    · obtain ⟨i, run, val, _, _⟩ := trailing_zeros s.non_empty
      have bound : firstBucket s.non_empty < s.bucket_min.val.length := by
        rw [Aeneas.Std.Array.property]
        exact (first_bucket _ h).1
      simp [h, run, lift, Aeneas.Std.Array.index_usize, Aeneas.Std.Array.getElem?_Usize_eq,
        val, List.getElem?_eq_getElem bound]
  · rfl

theorem radix_peek (s : RadixFutureEvents) :
    RadixFutureEvents.peek_min_time_ns s = ok (nextTime (competingTime s)
      (s.timers.head?.map fun x => x.1.time_ns)) := by
  simp only [RadixFutureEvents.peek_min_time_ns,
    RustTcpTimer.alloc.collections.binary_heap.BinaryHeap.is_empty, bind_ok, read_summary]
  cases competingTime s <;> rcases tm : s.timers with _ | ⟨⟨k,v⟩, xs⟩ <;>
    simp [RustTcpTimer.alloc.collections.btree.map.BTreeMap.is_empty,
      RustTcpTimer.alloc.collections.btree.map.BTreeMap.first_key_value, lift, nextTime,
      core.option.Option.map, RustTcpTimer.core.option.Option.or, min_time,
      RadixFutureEvents.peek_min_time_ns.closure.Insts.CoreOpsFunctionFnOnceTuplePairShared1EventKeyShared2EventU64.call_once]

theorem radix_time (s : RadixFutureEvents) :
    ScalarFutureEvents.peek_min_time_ns (.Radix s) = ok (nextTime (competingTime s)
      (s.timers.head?.map fun x => x.1.time_ns)) := by
  exact radix_peek s

end TcpTimerProof
