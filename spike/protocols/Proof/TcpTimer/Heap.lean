import Proof.TcpTimer.Peek

namespace TcpTimerProof
open Aeneas.Std Result RustTcpTimer.event RustTcpTimer.fel

theorem pending_cmp (x y : Pending) :
    Pending.Insts.CoreCmpOrd.cmp x y =
      ok (if key x.key < key y.key then .gt else
          if key x.key = key y.key then .eq else .lt) := by
  rw [Pending.Insts.CoreCmpOrd.cmp, cmp_refines]
  have lt (a b : DaysExecutor.EventKey) : a < b ↔ a.lexLT b := Iff.rfl
  split_ifs <;> try rfl
  all_goals
    simp [lt, key, DaysExecutor.EventKey.lexLT] at *
    omega

/-- Heap insertion preserves the event multiset, including equal-key
    events. The sorted list describes priority, not memory layout. -/
theorem heap_push (x : Pending) (xs : List Pending) (hh : HeapOrdered xs) :
    ∃ ys, RustTcpTimer.heapPush Pending.Insts.CoreCmpOrd xs x = ok ys ∧
      ys.Perm (x :: xs) ∧ HeapOrdered ys := by
  induction xs with
  | nil => exact ⟨[x], by simp [RustTcpTimer.heapPush], .refl _, by simp [HeapOrdered]⟩
  | cons y ys ih =>
    obtain ⟨head, tail⟩ := List.pairwise_cons.mp hh
    by_cases h : key x.key < key y.key
    · refine ⟨x :: y :: ys, by simp [RustTcpTimer.heapPush, pending_cmp, h], .refl _, ?_⟩
      refine List.pairwise_cons.mpr ⟨?_, hh⟩
      intro z hz
      rcases List.mem_cons.mp hz with rfl | hz
      · exact DaysExecutor.EventKey.lt_implies_le h
      · exact DaysExecutor.EventKey.le_trans (DaysExecutor.EventKey.lt_implies_le h) (head z hz)
    · obtain ⟨zs, run, perm, ordered⟩ := ih tail
      refine ⟨y :: zs, ?_, (perm.cons y).trans (.swap _ _ _), ?_⟩
      · by_cases eq : key x.key = key y.key <;>
          simp [RustTcpTimer.heapPush, pending_cmp, h, eq, run, DaysExecutor.EventKey.lt_irrefl]
      · refine List.pairwise_cons.mpr ⟨?_, ordered⟩
        intro z hz
        rcases List.mem_cons.mp (perm.mem_iff.mp hz) with rfl | hz
        · exact le_of_not_lt h
        · exact head z hz

theorem other_kind (k : EventKind) (h : k ≠ .RetransmissionTimeout) :
    EventKind.Insts.CoreCmpPartialEqEventKind.eq k .RetransmissionTimeout = ok false := by
  cases k <;> first | rfl | contradiction

/-- Any competing non-timeout may be enqueued without disturbing the
    timer map. Its key participates in the next minimum. -/
theorem small_competitor (s : FutureEvents) (e : Event)
    (kind : e.kind ≠ .RetransmissionTimeout) (hh : HeapOrdered s.heap.entries)
    (hs : Ordered s.timers) :
    ∃ q, FutureEvents.insert s e = ok (.Ok (), q) ∧ q.timers = s.timers ∧
      q.heap.entries.Perm (e :: s.heap.entries) ∧ HeapOrdered q.heap.entries ∧
      ∀ k, q.peek_key = ok (some k) ↔ k ∈ e.key :: pendingKeys s ∧
        ∀ j ∈ e.key :: pendingKeys s, key k ≤ key j := by
  obtain ⟨ys, run, perm, ordered⟩ := heap_push e _ hh
  let q : FutureEvents := {s with heap := ⟨ys⟩}
  refine ⟨q, ?_, rfl, perm, ordered, ?_⟩
  · simp [FutureEvents.insert, other_kind e.kind kind,
      RustTcpTimer.alloc.collections.binary_heap.BinaryHeap.push, run, q]
  · intro k
    rw [small_peek_iff q hs ordered]
    have p : (pendingKeys q).Perm (e.key :: pendingKeys s) :=
      (perm.map (fun p => p.key)).append_right _
    simp only [p.mem_iff]

theorem radix_current (s : RadixFutureEvents) (e : Event)
    (kind : e.kind ≠ .RetransmissionTimeout) (now : e.key.time_ns = s.last_time_ns)
    (hh : HeapOrdered s.current.entries) :
    ∃ ys, RadixFutureEvents.insert s e = ok (.Ok (), { s with current := ⟨ys⟩ }) ∧
      ys.Perm (e :: s.current.entries) ∧ HeapOrdered ys := by
  obtain ⟨ys, run, perm, ordered⟩ := heap_push e _ hh
  refine ⟨ys, ?_, perm, ordered⟩
  have ge : e.key.time_ns ≥ s.last_time_ns := by rw [now]
  have nlt : ¬ e.key.time_ns < s.last_time_ns := Nat.not_lt.mpr ge
  have ngt : ¬ e.key.time_ns > s.last_time_ns := by rw [now]; exact Nat.lt_irrefl _
  simp [RadixFutureEvents.insert, ge, nlt, ngt, other_kind e.kind kind,
    RustTcpTimer.alloc.collections.binary_heap.BinaryHeap.push, run]

end TcpTimerProof
