import Proof.TcpTimer.Bucket

namespace TcpTimerProof
open Aeneas.Std Result RustTcpTimer.event RustTcpTimer.fel

def slot (s : RadixFutureEvents) (i : Nat) : List Event :=
  (s.buckets.val[i]?.map fun v => v.val).getD []

def slotMin (s : RadixFutureEvents) (i : Nat) : U64 :=
  s.bucket_min.val[i]?.getD core.num.U64.MAX

/-- The bucket invariants in fel.rs. Peeking does not need the minimum
    sentinel of empty buckets, the order within a bucket, or a clock bound
    on the timer map. -/
structure RadixValid (s : RadixFutureEvents) : Prop where
  current : ∀ e ∈ s.current.entries, e.key.time_ns = s.last_time_ns
  marked : ∀ i < 64, s.non_empty.bv.getLsbD i = true ↔ slot s i ≠ []
  placed : ∀ i < 64, ∀ e ∈ slot s i,
    s.last_time_ns.val < e.key.time_ns.val ∧ bucket e.key.time_ns s.last_time_ns = i
  lower : ∀ i < 64, ∀ e ∈ slot s i, (slotMin s i).val ≤ e.key.time_ns.val
  attained : ∀ i < 64, slot s i ≠ [] → ∃ e ∈ slot s i, e.key.time_ns = slotMin s i

def queuedAt (s : RadixFutureEvents) (t : U64) : Prop :=
  (∃ e ∈ s.current.entries, e.key.time_ns = t) ∨
  ∃ i < 64, ∃ e ∈ slot s i, e.key.time_ns = t

def timerAt (xs : List Entry) (t : U64) : Prop := ∃ x ∈ xs, x.1.time_ns = t

/-- The result is absent exactly on an empty queue, and otherwise is an
    attained lower bound on its actual pending timestamps. -/
def Minimum : Option U64 → (U64 → Prop) → Prop
  | none, p => ∀ t, ¬ p t
  | some t, p => p t ∧ ∀ u, p u → t.val ≤ u.val

theorem time_le {x y : EventKey} (h : key x ≤ key y) : x.time_ns.val ≤ y.time_ns.val := by
  change DaysExecutor.EventKey.lexLE (key x) (key y) at h
  exact h.elim Nat.le_of_lt fun eq => Nat.le_of_eq eq.1

private theorem combine {a b : Option U64} {p q : U64 → Prop}
    (ha : Minimum a p) (hb : Minimum b q) :
    Minimum (nextTime a b) (fun t => p t ∨ q t) := by
  cases a with
  | none =>
    cases b with
    | none => exact fun t h => h.elim (ha t) (hb t)
    | some b =>
      exact ⟨.inr hb.1, fun t h => h.elim (fun mem => False.elim (ha t mem)) (hb.2 t)⟩
  | some a =>
    cases b with
    | none =>
      exact ⟨.inl ha.1, fun t h => h.elim (ha.2 t) (fun mem => False.elim (hb t mem))⟩
    | some b =>
      simp only [nextTime]
      split <;> rename_i h
      · exact ⟨.inr hb.1, fun t mem => mem.elim
          (fun m => Nat.le_trans (Nat.le_of_lt h) (ha.2 t m)) (hb.2 t)⟩
      · exact ⟨.inl ha.1, fun t mem => mem.elim
          (ha.2 t) (fun m => Nat.le_trans (Nat.le_of_not_gt h) (hb.2 t m))⟩

theorem timer_minimum (xs : List Entry) (hs : Ordered xs) :
    Minimum (xs.head?.map fun x => x.1.time_ns) (timerAt xs) := by
  cases xs with
  | nil => simp [Minimum, timerAt]
  | cons x xs =>
    refine ⟨⟨x, List.mem_cons_self, rfl⟩, ?_⟩
    rintro _ ⟨y, mem, rfl⟩
    rcases List.mem_cons.mp mem with rfl | mem
    · exact Nat.le_refl _
    · exact time_le (DaysExecutor.EventKey.lt_implies_le ((List.pairwise_cons.mp hs).1 y mem))

theorem queued_minimum (s : RadixFutureEvents) (valid : RadixValid s) :
    Minimum (competingTime s) (queuedAt s) := by
  cases cur : s.current.entries with
  | cons e es =>
    have now := valid.current e (by simp [cur])
    simp only [competingTime, cur, List.isEmpty_cons, Bool.false_eq_true, ite_false, Minimum]
    refine ⟨.inl ⟨e, by simp [cur], now⟩, ?_⟩
    rintro _ (⟨p, mem, rfl⟩ | ⟨i, hi, p, mem, rfl⟩)
    · rw [valid.current p mem]
    · exact Nat.le_of_lt (valid.placed i hi p mem).1
  | nil =>
    simp only [competingTime, cur, List.isEmpty_nil, ite_true]
    by_cases empty : s.non_empty = 0#u64
    · rw [ite_eq_left empty]
      rintro _ (⟨p, mem, rfl⟩ | ⟨i, hi, p, mem, rfl⟩)
      · simp [cur] at mem
      · have marked := (valid.marked i hi).mpr (List.ne_nil_of_mem mem)
        rw [empty] at marked
        change (0#64).getLsbD i = true at marked
        simp at marked
    · rw [ite_eq_right empty]
      let b := firstBucket s.non_empty
      obtain ⟨hb, marked, earlier⟩ := first_bucket _ empty
      obtain ⟨e, me, atMin⟩ := valid.attained b hb ((valid.marked b hb).mp marked)
      have head : s.bucket_min.val[b]? = some (slotMin s b) := by
        have bound : b < s.bucket_min.val.length := by rw [Aeneas.Std.Array.property]; exact hb
        simp [slotMin, List.getElem?_eq_getElem bound]
      rw [head]
      refine ⟨.inr ⟨b, hb, e, me, atMin⟩, ?_⟩
      rintro _ (⟨p, mem, rfl⟩ | ⟨i, hi, p, mem, rfl⟩)
      · simp [cur] at mem
      rcases Nat.lt_trichotomy i b with lt | eq | gt
      · have occupied := (valid.marked i hi).mpr (List.ne_nil_of_mem mem)
        rw [earlier i lt] at occupied
        contradiction
      · subst i
        exact valid.lower b hb p mem
      · obtain ⟨later, index⟩ := valid.placed i hi p mem
        rw [← atMin]
        exact Nat.le_of_lt (bucket_order later (by rw [index, (valid.placed b hb e me).2]; exact gt))

theorem radix_minimum (s : RadixFutureEvents) (valid : RadixValid s) (hs : Ordered s.timers) :
    ∃ o, ScalarFutureEvents.peek_min_time_ns (.Radix s) = ok o ∧
      Minimum o (fun t => queuedAt s t ∨ timerAt s.timers t) := by
  exact ⟨_, radix_time s, combine (queued_minimum s valid) (timer_minimum s.timers hs)⟩

theorem small_minimum (s : FutureEvents) (hh : HeapOrdered s.heap.entries)
    (hs : Ordered s.timers) :
    ∃ o, ScalarFutureEvents.peek_min_time_ns (.Small s) = ok o ∧
      Minimum o (fun t => ∃ k ∈ pendingKeys s, k.time_ns = t) := by
  refine ⟨_, small_time s, ?_⟩
  have run := small_peek s
  cases o : nextKey (s.heap.entries.head?.map fun x => x.key) (s.timers.head?.map Prod.fst) with
  | none =>
    rw [o] at run
    obtain ⟨heap, timers⟩ := (small_peek_none s).mp run
    simp [Minimum, pendingKeys, heap, timers]
  | some k =>
    rw [o] at run
    obtain ⟨mem, lower⟩ := (small_peek_iff s hs hh k).mp run
    refine ⟨⟨k, mem, rfl⟩, ?_⟩
    rintro _ ⟨q, present, rfl⟩
    exact time_le (lower q present)

end TcpTimerProof
