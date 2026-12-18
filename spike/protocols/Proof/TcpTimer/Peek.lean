import Proof.TcpTimer.Insert

namespace TcpTimerProof
open Aeneas.Std Result RustTcpTimer.event RustTcpTimer.fel

/-- The abstract heap lists its largest-priority Pending first. Its Rust
    comparison is reversed, so these event keys are in ascending order. -/
def HeapOrdered (xs : List Pending) : Prop :=
  xs.Pairwise fun x y => key x.key ≤ key y.key

def pendingKeys (s : FutureEvents) : List EventKey :=
  s.heap.entries.map (fun p => p.key) ++ s.timers.map Prod.fst

def nextKey : Option EventKey → Option EventKey → Option EventKey
  | none, timer => timer
  | queued, none => queued
  | some a, some b => some (if key b < key a then b else a)

theorem key_min (a b : EventKey) :
    core.cmp.Ord.min.trait_default EventKey.Insts.CoreCmpOrd a b =
      ok (if key b < key a then b else a) := by
  simp only [core.cmp.Ord.min.trait_default, core.cmp.Ord.min.default, core.cmp.Ord.min_body,
    core.cmp.PartialOrd.lt_body,
    EventKey.Insts.CoreCmpPartialOrdEventKey.partial_cmp, cmp_refines, bind_tc_ok, bind_ok]
  split_ifs <;> simp_all

theorem small_peek (s : FutureEvents) :
    FutureEvents.peek_key s = ok (nextKey (s.heap.entries.head?.map fun x => x.key)
      (s.timers.head?.map Prod.fst)) := by
  cases hp : s.heap.entries <;> rcases tm : s.timers with _ | ⟨⟨k,v⟩, xs⟩ <;>
    simp [FutureEvents.peek_key, RustTcpTimer.alloc.collections.binary_heap.BinaryHeap.peek,
      RustTcpTimer.alloc.collections.btree.map.BTreeMap.is_empty,
      RustTcpTimer.alloc.collections.btree.map.BTreeMap.first_key_value, hp, tm, nextKey,
      core.option.Option.map, RustTcpTimer.core.option.Option.or, key_min,
      FutureEvents.peek_key.closure.Insts.CoreOpsFunctionFnOnceTupleShared1PendingEventKey.call_once,
      FutureEvents.peek_key.closure_1.Insts.CoreOpsFunctionFnOnceTuplePairShared1EventKeyShared2EventEventKey.call_once]

theorem small_peek_none (s : FutureEvents) :
    FutureEvents.peek_key s = ok none ↔ s.heap.entries = [] ∧ s.timers = [] := by
  rw [small_peek]
  cases s.heap.entries <;> cases s.timers <;> simp [nextKey]

theorem le_of_not_lt {a b : DaysExecutor.EventKey} (h : ¬ a < b) : b ≤ a := by
  rcases DaysExecutor.EventKey.lt_trichotomy a b with lt | eq | gt
  · exact False.elim (h lt)
  · exact eq ▸ DaysExecutor.EventKey.le_refl a
  · exact DaysExecutor.EventKey.lt_implies_le gt

private def Sorted (ks : List EventKey) : Prop :=
  ks.Pairwise fun x y => key x ≤ key y

private theorem below {k a : EventKey} {xs : List EventKey}
    (hs : Sorted (a :: xs)) (h : key k ≤ key a) :
    ∀ j ∈ a :: xs, key k ≤ key j := by
  intro j hj
  rcases List.mem_cons.mp hj with rfl | hj
  · exact h
  · exact DaysExecutor.EventKey.le_trans h ((List.pairwise_cons.mp hs).1 j hj)

private theorem selected {xs ys : List EventKey} {k : EventKey}
    (hx : Sorted xs) (hy : Sorted ys) (run : nextKey xs.head? ys.head? = some k) :
    k ∈ xs ++ ys ∧ ∀ j ∈ xs ++ ys, key k ≤ key j := by
  cases xs with
  | nil =>
    cases ys with
    | nil => contradiction
    | cons b bs =>
      simp [nextKey] at run
      subst k
      rw [List.nil_append]
      exact ⟨List.mem_cons_self, below hy (DaysExecutor.EventKey.le_refl _)⟩
  | cons a rest =>
    cases ys with
    | nil =>
      simp [nextKey] at run
      subst k
      rw [List.append_nil]
      exact ⟨List.mem_cons_self, below hx (DaysExecutor.EventKey.le_refl _)⟩
    | cons b bs =>
      simp [nextKey] at run
      split at run <;> rename_i h <;> subst k
      · refine ⟨List.mem_append_right _ List.mem_cons_self, ?_⟩
        intro j hj
        exact (List.mem_append.mp hj).elim
          (below hx (DaysExecutor.EventKey.lt_implies_le h) j)
          (below hy (DaysExecutor.EventKey.le_refl _) j)
      · refine ⟨List.mem_append_left _ List.mem_cons_self, ?_⟩
        intro j hj
        exact (List.mem_append.mp hj).elim (below hx (DaysExecutor.EventKey.le_refl _) j)
          (below hy (le_of_not_lt h) j)

theorem small_peek_iff (s : FutureEvents) (hs : Ordered s.timers)
    (hh : HeapOrdered s.heap.entries) (k : EventKey) :
    FutureEvents.peek_key s = ok (some k) ↔
      k ∈ pendingKeys s ∧ ∀ j ∈ pendingKeys s, key k ≤ key j := by
  have heap : Sorted (s.heap.entries.map (fun p => p.key)) := by
    rw [Sorted, List.pairwise_map]
    exact hh
  have timers : Sorted (s.timers.map Prod.fst) := by
    rw [Sorted, List.pairwise_map]
    exact List.Pairwise.imp (fun h => DaysExecutor.EventKey.lt_implies_le h) hs
  have forward (k : EventKey) (run : s.peek_key = ok (some k)) :
      k ∈ pendingKeys s ∧ ∀ j ∈ pendingKeys s, key k ≤ key j := by
    rw [small_peek, Result.ok.injEq] at run
    apply selected heap timers
    simpa only [List.head?_map] using run
  refine ⟨forward k, ?_⟩
  rintro ⟨mem, lo⟩
  have run := small_peek s
  cases o : nextKey (s.heap.entries.head?.map fun x => x.key) (s.timers.head?.map Prod.fst) with
  | none =>
    rw [o] at run
    rcases (small_peek_none s).mp run with ⟨h, t⟩
    simp [pendingKeys, h, t] at mem
  | some a =>
    rw [o] at run
    obtain ⟨m, l⟩ := forward a run
    exact (key_injective (DaysExecutor.EventKey.le_antisymm (l k mem) (lo a m))) ▸ run

theorem small_time (s : FutureEvents) :
    ScalarFutureEvents.peek_min_time_ns (.Small s) =
      ok ((nextKey (s.heap.entries.head?.map fun x => x.key)
        (s.timers.head?.map Prod.fst)).map EventKey.time_ns) := by
  rw [ScalarFutureEvents.peek_min_time_ns, small_peek]
  cases nextKey _ _ <;> simp [core.option.Option.map,
    ScalarFutureEvents.peek_min_time_ns.closure.Insts.CoreOpsFunctionFnOnceTupleEventKeyU64.call_once]

end TcpTimerProof
