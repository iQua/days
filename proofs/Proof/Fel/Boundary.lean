import Proof.Fel.Sequence
import Proof.Fel.Cache

/-! # Relating container observations to the live Rust operations

Heap, map and bucket observations below are parameters. Their order,
the index computation and the timer query use the Time extraction. No
claim about the representation of a standard-library collection is needed.
-/

namespace FelProof

open Aeneas Aeneas.Std Result RustTime EventProof

variable {q : Layout} {p : List DaysExecutor.Event}

/-- The comparison used at both heap/map joins. The mark and hop have
    no influence on selection. Equality selects the heap and will be
    caught by the remaining-key test. -/
theorem compare_heads (a t : Recorded) (heapTail timerTail : List DaysExecutor.Event)
    (heap : q.heap = a.wire :: heapTail) (timers : q.timers = t.wire :: timerTail) :
    ∃ takeTimer, core.cmp.PartialOrd.lt.trait_default
        event.EventKey.Insts.CoreCmpPartialOrdEventKey t.event.key a.event.key = ok takeTimer ∧
      choose q = some (if takeTimer then (t.wire, tailTimers q timerTail) else (a.wire, tailHeap q heapTail)) := by
  refine ⟨_, lt_refines t.event.key a.event.key, ?_⟩
  simp only [choose, heap, timers, Recorded.wire, wire, decide_eq_true_eq]
  split <;> rfl

theorem equal_heads (s : Shape q) (a t : Recorded) (heapTail timerTail : List DaysExecutor.Event)
    (heap : q.heap = a.wire :: heapTail) (timers : q.timers = t.wire :: timerTail)
    (eq : key t.event.key = key a.event.key) :
    choose q = some (a.wire, tailHeap q heapTail) ∧ duplicate (tailHeap q heapTail) a.wire.key = true := by
  have no : ¬ t.wire.key < a.wire.key := by
    change ¬key t.event.key < key a.event.key
    rw [eq]
    exact DaysExecutor.EventKey.lt_irrefl _
  have take : choose q = some (a.wire, tailHeap q heapTail) := by
    simp only [choose, heap, timers, ite_eq_right no]
  have choice := choose_spec s (.inl (by simp [heap]))
  rw [take] at choice
  refine ⟨take, (duplicate_iff choice).mpr (List.mem_map.mpr ⟨t.wire, ?_, eq⟩)⟩
  exact List.mem_append_right _ (List.mem_append_left _ (by simp [tailHeap, timers]))

/-- An insertion into a later vector uses exactly the extracted in-bounds index. -/
theorem bucket_put (a : Recorded) (f : U64) (floor : q.floor = some f.val)
    (later : f.val < a.event.key.time_ns.val) (plain : a.event.kind ≠ .RetransmissionTimeout) :
    ∃ b, fel.RadixFutureEvents.bucket_index a.event.key.time_ns f = ok b ∧ b.val < 64 ∧
      q.put a.wire = { q with later := (b.val, a.wire) :: q.later } := by
  obtain ⟨b, call, idx, ran⟩ := bucket_index _ _ later
  have tag : a.wire.kind ≠ .retransmissionTimeout := by
    change kind a.event.kind ≠ .retransmissionTimeout
    cases k : a.event.kind <;> first | decide | exact False.elim (plain k)
  refine ⟨b, call, ran, ?_⟩
  have future : q.floor ≠ none ∧ q.base < a.wire.key.timeNs :=
    ⟨by simp [floor], by simpa [Layout.base, floor, Recorded.wire, wire, key] using later⟩
  rw [Layout.put, ite_eq_right tag, ite_eq_left future, idx]
  simp [Layout.base, floor, Recorded.wire, wire, key]

theorem promotion_check (r : Rep q p) (a : Recorded) (size : Usize)
    (len : size.val = q.heap.length) (small : q.floor = none) :
    needsPromotion q a.wire = true ↔
      a.event.kind ≠ .RetransmissionTimeout ∧ size ≥ fel.RADIX_PROMOTION_THRESHOLD := by
  have iffTag : a.wire.kind ≠ .retransmissionTimeout ↔ a.event.kind ≠ .RetransmissionTimeout := by
    change kind a.event.kind ≠ .retransmissionTimeout ↔ _
    cases a.event.kind <;> simp [kind]
  have le : size ≥ fel.RADIX_PROMOTION_THRESHOLD ↔ 512 ≤ q.heap.length := by
    change fel.RADIX_PROMOTION_THRESHOLD.val ≤ size.val ↔ _
    rw [threshold, len]
  rw [at_threshold r, iffTag, le]
  have := r.small small
  simp only [small, true_and]
  exact and_congr_right fun _ => by omega

/-- A peek through the 64-bit mask and the per-bucket minima. -/
theorem cache_peek (c : Cache) (h : Cached c q.later) (r : Rep q p) :
    earlierTime ((headTime q.heap).or (c.read.map Prod.snd)) (headTime q.timers) =
      (FelSpec.pop p).map (fun choice => choice.1.key.timeNs) := by
  rw [h.read]
  change peek q = _
  cases p with
  | nil => exact (pop_refines r).1
  | cons _ _ => exact (pop_refines r).1

/-- The fixed-width comparisons in the loop need no successor at either end. -/
theorem caller_bounds (time stop : U64) (horizon : Option U64) :
    (decide (time ≤ stop) && horizon.all fun h => decide (time < h)) =
      within stop.val (horizon.map UScalar.val) time.val := by
  cases horizon <;> simp [within, UScalar.le_equiv, UScalar.lt_equiv]

end FelProof
