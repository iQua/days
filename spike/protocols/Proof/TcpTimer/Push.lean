import Proof.TcpTimer.Minimum
import Proof.TcpTimer.Heap

namespace TcpTimerProof
open Aeneas.Std Result RustTcpTimer.event RustTcpTimer.fel

/-- The observable effect of inserting a non-timer beyond the current
    radix floor. Only one bucket, minimum, and occupancy bit can change. -/
structure BucketPush (s q : RadixFutureEvents) (i : Nat) (e : Event) : Prop where
  floor : q.last_time_ns = s.last_time_ns
  current : q.current = s.current
  timers : q.timers = s.timers
  items : ∀ j < 64, slot q j = if i = j then slot s j ++ [e] else slot s j
  minima : ∀ j < 64, (slotMin q j).val =
    if i = j then min e.key.time_ns.val (slotMin s j).val else (slotMin s j).val
  mask : ∀ j < 64, q.non_empty.bv.getLsbD j = (s.non_empty.bv.getLsbD j || decide (i = j))

private theorem read_bucket (s : RadixFutureEvents) (i : Usize) (hi : i.val < 64) :
    ∃ v, Aeneas.Std.Array.index_mut_usize s.buckets i = ok (v, s.buckets.set i) ∧
      v.val = slot s i.val := by
  have len : i.val < s.buckets.val.length := by rw [Aeneas.Std.Array.property]; exact hi
  exact ⟨s.buckets.val[i.val], by simp [Aeneas.Std.Array.index_mut_usize, Aeneas.Std.Array.index_usize,
    Aeneas.Std.Array.getElem?_Usize_eq, List.getElem?_eq_getElem len], by
      simp [slot, List.getElem?_eq_getElem len]⟩

private theorem read_min (s : RadixFutureEvents) (i : Usize) (hi : i.val < 64) :
    Aeneas.Std.Array.index_usize s.bucket_min i = ok (slotMin s i.val) := by
  have len : i.val < s.bucket_min.val.length := by rw [Aeneas.Std.Array.property]; exact hi
  simp [Aeneas.Std.Array.index_usize, Aeneas.Std.Array.getElem?_Usize_eq, slotMin,
    List.getElem?_eq_getElem len]

private def bit (i : Usize) : U64 := ⟨(1#64) <<< i.val⟩

private theorem shift (i : Usize) (hi : i.val < 64) :
    1#u64 <<< i = ok (bit i) := by
  change UScalar.shiftLeft (1#u64) i.val = _
  rw [UScalar.shiftLeft, ite_eq_left (show i.val < UScalarTy.U64.numBits from hi)]
  rfl

private theorem flag (i : Usize) {j : Nat} (hj : j < 64) :
    (bit i).bv.getLsbD j = decide (i.val = j) := by
  change ((1#64) <<< i.val).getLsbD j = _
  rw [BitVec.getLsbD_shiftLeft, BitVec.getLsbD_one]
  apply Bool.eq_iff_iff.mpr
  simp [hj]
  omega

theorem push_bucket (s : RadixFutureEvents) (i : Usize) (e : Event)
    (hi : i.val < 64) (room : (slot s i.val).length < Usize.max) :
    ∃ q, RadixFutureEvents.push_bucket s i e = ok q ∧ BucketPush s q i.val e := by
  obtain ⟨v, read, val⟩ := read_bucket s i hi
  have fits : v.val.length < Usize.max := val.symm ▸ room
  obtain ⟨out, pushed, outVal⟩ := Protocols.success (alloc.vec.Vec.push_spec v e fits)
  rw [val] at outVal
  let mins := if e.key.time_ns < slotMin s i.val then
      s.bucket_min.set i e.key.time_ns else s.bucket_min
  let q := {s with
    buckets := s.buckets.set i out
    bucket_min := mins
    non_empty := s.non_empty ||| bit i}
  refine ⟨q, ?_, rfl, rfl, rfl, ?_, ?_, ?_⟩
  · have len : i.val < s.bucket_min.length := by
      rw [Aeneas.Std.Array.length, Aeneas.Std.Array.property]
      exact hi
    obtain ⟨a, updated, eq⟩ := Protocols.success (s.bucket_min.update_spec i e.key.time_ns len)
    rw [eq] at updated
    have lt : e.key.time_ns < slotMin s i.val ↔
        e.key.time_ns.val < (slotMin s i.val).val := Iff.rfl
    by_cases h : e.key.time_ns.val < (slotMin s i.val).val <;>
      simp [RadixFutureEvents.push_bucket, read, pushed, read_min s i hi, lt, h, updated,
        shift i hi, lift, q, mins]
  · intro j hj
    change (((s.buckets.set i out).val[j]?).map fun v => v.val).getD [] = _
    rw [Aeneas.Std.Array.set_val_eq, List.getElem?_set, Aeneas.Std.Array.property]
    by_cases eq : i.val = j
    · subst j
      simp [hi, outVal]
    · simp [eq, slot]
  · intro j hj
    change (mins.val[j]?.getD core.num.U64.MAX).val = _
    by_cases h : e.key.time_ns < slotMin s i.val
    · have val : e.key.time_ns.val < (slotMin s i.val).val := h
      rw [show mins = s.bucket_min.set i e.key.time_ns from ite_eq_left h,
        Aeneas.Std.Array.set_val_eq, List.getElem?_set, Aeneas.Std.Array.property]
      by_cases eq : i.val = j
      · subst j
        simp [hi, Nat.min_eq_left (Nat.le_of_lt val)]
      · simp [eq, slotMin]
    · have val : (slotMin s i.val).val ≤ e.key.time_ns.val := Nat.le_of_not_gt h
      rw [show mins = s.bucket_min from ite_eq_right h]
      by_cases eq : i.val = j
      · subst j
        rw [ite_eq_left rfl, Nat.min_eq_right val]
        rfl
      · rw [ite_eq_right eq]
        rfl
  · intro j hj
    simp only [q, UScalar.bv_or, BitVec.getLsbD_or, flag i hj]

theorem push_out_of_bounds (s : RadixFutureEvents) (i : Usize) (e : Event)
    (bad : 64 ≤ i.val) :
    RadixFutureEvents.push_bucket s i e = fail .arrayOutOfBounds := by
  have out : s.buckets.val.length ≤ i.val := by rw [Aeneas.Std.Array.property]; exact bad
  simp [RadixFutureEvents.push_bucket, Aeneas.Std.Array.index_mut_usize, Aeneas.Std.Array.index_usize,
    Aeneas.Std.Array.getElem?_Usize_eq, List.getElem?_eq_none out]

theorem push_full (s : RadixFutureEvents) (i : Usize) (e : Event)
    (hi : i.val < 64) (full : (slot s i.val).length = Usize.max) :
    RadixFutureEvents.push_bucket s i e = fail .maximumSizeExceeded := by
  obtain ⟨v, read, val⟩ := read_bucket s i hi
  have h32 : U32.max ≤ Usize.max := by scalar_tac
  have push : v.push e = fail .maximumSizeExceeded := by
    unfold alloc.vec.Vec.push
    simp [val, full, Nat.not_le.mpr (Nat.lt_succ_of_le h32)]
  simp [RadixFutureEvents.push_bucket, read, push]

theorem radix_later (s : RadixFutureEvents) (e : Event)
    (kind : e.kind ≠ .RetransmissionTimeout) (later : s.last_time_ns.val < e.key.time_ns.val)
    (room : (slot s (bucket e.key.time_ns s.last_time_ns)).length < Usize.max) :
    ∃ q, RadixFutureEvents.insert s e = ok (.Ok (), q) ∧
      BucketPush s q (bucket e.key.time_ns s.last_time_ns) e := by
  obtain ⟨i, idx, val, bound⟩ := bucket_index _ _ later
  rw [← val] at room
  obtain ⟨q, pushed, update⟩ := push_bucket s i e bound room
  refine ⟨q, ?_, val ▸ update⟩
  have gt : e.key.time_ns > s.last_time_ns := later
  have ge : e.key.time_ns ≥ s.last_time_ns := Nat.le_of_lt later
  have nlt : ¬ e.key.time_ns < s.last_time_ns := Nat.not_lt.mpr ge
  simp [RadixFutureEvents.insert, ge, nlt, gt, other_kind e.kind kind, idx, pushed]

end TcpTimerProof
