import Proof.TcpTimer.Push

namespace TcpTimerProof
open Aeneas.Std Result RustTcpTimer.event RustTcpTimer.fel

/-- Inserting additional non-timers also needs the representation of
    empty buckets and the priority order of the current heap. -/
structure Maintained (s : RadixFutureEvents) : Prop where
  valid : RadixValid s
  heap : HeapOrdered s.current.entries
  empty : ∀ i < 64, slot s i = [] → slotMin s i = core.num.U64.MAX

theorem bucket_maintained {s q : RadixFutureEvents} {e : Event}
    (ready : Maintained s) (later : s.last_time_ns.val < e.key.time_ns.val)
    (p : BucketPush s q (bucket e.key.time_ns s.last_time_ns) e) :
    Maintained q := by
  let i := bucket e.key.time_ns s.last_time_ns
  have same (j : Nat) (hj : j < 64) (ne : i ≠ j) :
      slot q j = slot s j ∧ slotMin q j = slotMin s j := by
    refine ⟨(p.items j hj).trans (ite_eq_right ne), ?_⟩
    exact (UScalar.eq_equiv _ _).mpr ((p.minima j hj).trans (ite_eq_right ne))
  have changed (hj : i < 64) : slot q i = slot s i ++ [e] := (p.items i hj).trans (ite_eq_left rfl)
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · rw [p.current, p.floor]
    exact ready.valid.current
  · intro j hj
    rw [p.mask j hj, Bool.or_eq_true, ready.valid.marked j hj, decide_eq_true_eq, p.items j hj]
    split <;> simp_all
  · intro j hj x hx
    rw [p.floor]
    by_cases eq : i = j
    · subst j
      rw [changed hj] at hx
      rcases List.mem_append.mp hx with prior | new
      · exact ready.valid.placed i hj x prior
      · obtain rfl := List.mem_singleton.mp new
        exact ⟨later, rfl⟩
    · rw [(same j hj eq).1] at hx
      exact ready.valid.placed j hj x hx
  · intro j hj x hx
    by_cases eq : i = j
    · subst j
      rw [p.minima i hj, ite_eq_left rfl]
      rw [changed hj] at hx
      rcases List.mem_append.mp hx with prior | new
      · exact Nat.le_trans (Nat.min_le_right _ _) (ready.valid.lower i hj x prior)
      · obtain rfl := List.mem_singleton.mp new
        exact Nat.min_le_left _ _
    · rw [(same j hj eq).1] at hx
      rw [(same j hj eq).2]
      exact ready.valid.lower j hj x hx
  · intro j hj occupied
    by_cases eq : i = j
    · subst j
      rw [changed hj]
      by_cases le : e.key.time_ns.val ≤ (slotMin s i).val
      · refine ⟨e, by simp, (UScalar.eq_equiv _ _).mpr ?_⟩
        rw [p.minima i hj, ite_eq_left rfl, Nat.min_eq_left le]
      · have old : slot s i ≠ [] := by
          intro empty
          rw [ready.empty i hj empty] at le
          exact le (U64.le_max _)
        obtain ⟨x, hx, val⟩ := ready.valid.attained i hj old
        refine ⟨x, List.mem_append_left _ hx, (UScalar.eq_equiv _ _).mpr ?_⟩
        rw [val, p.minima i hj, ite_eq_left rfl, Nat.min_eq_right (Nat.le_of_not_ge le)]
    · obtain ⟨items, low⟩ := same j hj eq
      rw [items] at occupied
      rw [items, low]
      exact ready.valid.attained j hj occupied
  · rw [p.current]
    exact ready.heap
  · intro j hj empty
    by_cases eq : i = j
    · subst j
      simp [changed hj] at empty
    · obtain ⟨items, low⟩ := same j hj eq
      rw [items] at empty
      exact low.trans (ready.empty j hj empty)

theorem bucket_competes {s q : RadixFutureEvents} {i : Nat} {e : Event}
    (hi : i < 64) (p : BucketPush s q i e) (t : U64) :
    queuedAt q t ↔ e.key.time_ns = t ∨ queuedAt s t := by
  constructor
  · rintro (⟨x, hx, xt⟩ | ⟨j, hj, x, hx, xt⟩)
    · rw [p.current] at hx
      exact .inr (.inl ⟨x, hx, xt⟩)
    · rw [p.items j hj] at hx
      split at hx
      · rcases List.mem_append.mp hx with prior | new
        · exact .inr (.inr ⟨j, hj, x, prior, xt⟩)
        · obtain rfl := List.mem_singleton.mp new
          exact .inl xt
      · exact .inr (.inr ⟨j, hj, x, hx, xt⟩)
  · rintro (rfl | ⟨x, hx, xt⟩ | ⟨j, hj, x, hx, xt⟩)
    · exact .inr ⟨i, hi, e, by simp [p.items i hi], rfl⟩
    · exact .inl ⟨x, by rwa [p.current], xt⟩
    · refine .inr ⟨j, hj, x, ?_, xt⟩
      rw [p.items j hj]
      split
      · exact List.mem_append_left _ hx
      · exact hx

/-- All non-timeout insert paths preserve the assumptions required by
    radix_minimum and expose exactly one new competitor to the timer. -/
theorem radix_competitor (s : RadixFutureEvents) (e : Event)
    (kind : e.kind ≠ .RetransmissionTimeout) (ready : Maintained s)
    (floor : s.last_time_ns.val ≤ e.key.time_ns.val)
    (room : s.last_time_ns.val < e.key.time_ns.val →
      (slot s (bucket e.key.time_ns s.last_time_ns)).length < Usize.max) :
    ∃ q, RadixFutureEvents.insert s e = ok (.Ok (), q) ∧ q.timers = s.timers ∧
      q.last_time_ns = s.last_time_ns ∧ Maintained q ∧
      ∀ t, queuedAt q t ↔ e.key.time_ns = t ∨ queuedAt s t := by
  rcases Nat.eq_or_lt_of_le floor with now | later
  · have eq : e.key.time_ns = s.last_time_ns := (UScalar.eq_equiv _ _).mpr now.symm
    obtain ⟨ys, inserted, perm, ordered⟩ := radix_current s e kind eq ready.heap
    let q := {s with current := ⟨ys⟩}
    refine ⟨q, inserted, rfl, rfl, ?_, ?_⟩
    · refine ⟨⟨?_, ready.valid.marked, ready.valid.placed, ready.valid.lower,
        ready.valid.attained⟩, ordered, ready.empty⟩
      intro x hx
      rcases List.mem_cons.mp (perm.mem_iff.mp hx) with rfl | prior
      · exact eq
      · exact ready.valid.current x prior
    · intro t
      simp only [queuedAt, q, perm.mem_iff, List.mem_cons, slot]
      simp [or_and_right, exists_or, or_assoc]
  · obtain ⟨q, inserted, p⟩ := radix_later s e kind later (room later)
    exact ⟨q, inserted, p.timers, p.floor, bucket_maintained ready later p,
      bucket_competes (bucket_bound _ _) p⟩

end TcpTimerProof
