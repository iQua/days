import Proof.Fel.Write

/-! # The two live insertion paths and the promotion test -/

namespace FelProof.Live

open Aeneas Aeneas.Std Result RustTime EventProof DaysExecutor

variable {H M : Type} (c : Store H M) (m : Mark)

/-- The new key and every resident key are distinct. -/
def Distinct (a : Raw) (q : Layout) := (key a.key :: q.contents.map Event.key).Nodup

theorem distinct_of_rep {a : Raw} {q : Layout} {p : List Event} (good : Rep q p)
    (fresh : key a.key ∉ p.map Event.key) : Distinct a q := by
  exact ((good.perm.map Event.key).cons _).nodup_iff.mpr
    (List.nodup_cons.mpr ⟨fresh, keys_nodup good.valid⟩)

theorem Distinct.heap {a : Raw} {q : Layout} (d : Distinct a q) :
    (key a.key :: q.heap.map Event.key).Nodup := by
  unfold Distinct Layout.contents at d
  rw [List.map_append, ← List.cons_append] at d
  exact (List.nodup_append.mp d).1

theorem Distinct.map {a : Raw} {q : Layout} (d : Distinct a q) :
    key a.key ∉ q.timers.map Event.key := by
  intro mem
  apply (List.nodup_cons.mp d).1
  simp only [Layout.contents, List.map_append, List.mem_append]
  exact .inr (.inl mem)

theorem needs_promotion (s : Small H M) (a : Raw)
    (size : (c.hs s.heap).length ≤ Usize.max) :
    fel.FutureEvents.needs_promotion c.heap c.map s a =
      ok (needsPromotion (c.small m s) (project m a)) := by
  obtain ⟨n, get, eq⟩ := c.size _ size
  simp only [fel.FutureEvents.needs_promotion, non_timeout, bind_ok, get, needsPromotion,
    Store.small, project_kind, List.length_map, decide_eq_true_eq, true_and]
  split
  next plain => simp [plain, ge_iff_le, UScalar.le_equiv, threshold, eq]
  next timer => simp [timer]

/-- When the model has the required shape, the actual containers may
    differ only by permutations allowed by their removal order. -/
def Reflects (actual expected : Layout) : Prop :=
  Shape expected → Observes actual expected

private theorem reflects_eq {q expected : Layout} (eq : q = expected) :
    Reflects q expected := by
  subst q
  exact observes_self

private theorem reflects_push (q : Layout) {a : Raw} {before after : List Raw}
    (p : Pushed a before after) :
    Reflects { q with heap := after.map (project m) }
      { q with heap := insertEvent (project m a) (before.map (project m)) } := by
  rw [← place_project]
  intro sh
  exact ⟨rfl, p.perm.map _, p.order m sh.heap, .refl _, sh.timers, .refl _⟩

theorem small_insert (s : Small H M) (a : Raw)
    (room : (c.small m s).contents.length < Usize.max)
    (allowed : timerCollision (c.small m s) (project m a) ≠ true) :
    ∃ out, fel.FutureEvents.insert c.heap c.map s a = ok (.Ok (), out) ∧
      Reflects (c.small m out) ((c.small m s).put (project m a)) := by
  by_cases timer : kind a.kind = .retransmissionTimeout
  · have fresh : key a.key ∉ keys (c.ts s.timers) := by
      simpa [timerCollision, timer, Store.small, keys] using allowed
    obtain ⟨t, call, entries⟩ := c.add _ a fresh
    refine ⟨{ s with timers := t }, ?_, ?_⟩
    · simp [fel.FutureEvents.insert, timeout, timer, call, core.option.Option.is_some]
    · apply reflects_eq
      simp [Layout.put, Store.small, timer, entries, place_project]
  · have space : (c.hs s.heap).length < Usize.max := by
      simp only [Store.small, Layout.contents, List.length_append, List.length_map] at room
      omega
    obtain ⟨h, call, entries⟩ := c.push s.heap a space
    refine ⟨{ s with heap := h }, ?_, ?_⟩
    · simp [fel.FutureEvents.insert, timeout, timer, call]
    · rw [Layout.put, ite_eq_right (show (project m a).kind ≠ .retransmissionTimeout from timer),
        ite_eq_right (fun cond => cond.1 rfl)]
      exact reflects_push m (c.small m s) entries

theorem radix_accept (r : Radix H M) (xs : Entries) (a : Raw)
    (placed : Placed m r xs) (lo : r.last_time_ns.val ≤ a.key.time_ns.val)
    (room : (c.radix m r xs).contents.length < Usize.max)
    (allowed : timerCollision (c.radix m r xs) (project m a) ≠ true) :
    ∃ out ys, fel.RadixFutureEvents.insert c.heap c.map r a = ok (.Ok (), out) ∧
      Placed m out ys ∧ Reflects (c.radix m out ys) ((c.radix m r xs).put (project m a)) ∧
      (Distinct a (c.radix m r xs) →
        c.radix m out ys = (c.radix m r xs).put (project m a)) := by
  have ge : a.key.time_ns ≥ r.last_time_ns := (UScalar.le_equiv ..).mpr lo
  have lt : ¬ a.key.time_ns < r.last_time_ns := fun h => Nat.not_lt_of_le lo ((UScalar.lt_equiv ..).mp h)
  simp only [Store.radix, Layout.contents, List.length_append, List.length_map] at room
  by_cases timer : kind a.kind = .retransmissionTimeout
  · have fresh : key a.key ∉ keys (c.ts r.timers) := by
      simpa [timerCollision, timer, Store.radix, keys] using allowed
    obtain ⟨t, call, entries⟩ := c.add _ a fresh
    refine ⟨{ r with timers := t }, xs, ?_, ⟨placed.bins, placed.cached⟩, ?_⟩
    · simp only [fel.RadixFutureEvents.insert, ge, lt, ↓reduceIte, timeout, bind_ok, timer,
        decide_true, call, core.option.Option.is_some]
      rfl
    · have eq : c.radix m { r with timers := t } xs = (c.radix m r xs).put (project m a) := by
        simp [Layout.put, Store.radix, timer, entries, place_project]
      exact ⟨reflects_eq eq, fun _ => eq⟩
  · by_cases later : a.key.time_ns > r.last_time_ns
    · have future := (UScalar.lt_equiv ..).mp later
      obtain ⟨b, call, idx, bound⟩ := bucket_index _ _ future
      obtain ⟨out, run, good, fl, cur, ts⟩ := push_bucket c placed a b bound (by omega)
      refine ⟨out, (b.val, project m a) :: xs, ?_, good, ?_⟩
      · simp only [fel.RadixFutureEvents.insert, ge, lt, ↓reduceIte, timeout, bind_ok,
          decide_eq_false timer, Bool.false_eq_true, later, run, call]
      · have eq : c.radix m out ((b.val, project m a) :: xs) =
            (c.radix m r xs).put (project m a) := by
          simp [Store.radix, Layout.put, Layout.base, timer, fl, cur, ts, idx, key, future]
        exact ⟨reflects_eq eq, fun _ => eq⟩
    · have now : ¬ r.last_time_ns.val < a.key.time_ns.val :=
        fun h => later ((UScalar.lt_equiv ..).mpr h)
      obtain ⟨h, call, entries⟩ := c.push r.current a (by omega)
      refine ⟨{ r with current := h }, xs, ?_, ⟨placed.bins, placed.cached⟩, ?_⟩
      · simp only [fel.RadixFutureEvents.insert, ge, lt, ↓reduceIte, timeout, bind_ok,
          decide_eq_false timer, Bool.false_eq_true, later, call]
      · constructor
        · rw [Layout.put, ite_eq_right (show (project m a).kind ≠ .retransmissionTimeout from timer),
            ite_eq_right (fun cond => now cond.2)]
          exact reflects_push m (c.radix m r xs) entries
        intro distinct
        have hd : (keys (a :: c.hs r.current)).Nodup := by
          change (key a.key :: keys (c.hs r.current)).Nodup
          simpa only [Store.radix, project_keys] using distinct.heap
        simp [Store.radix, Layout.put, Layout.base, timer, entries.unique hd, place_project, key, now]

theorem radix_insert (r : Radix H M) (xs : Entries) (a : Raw)
    (placed : Placed m r xs) (lo : r.last_time_ns.val ≤ a.key.time_ns.val)
    (room : (c.radix m r xs).contents.length < Usize.max)
    (distinct : Distinct a (c.radix m r xs)) :
    ∃ out ys, fel.RadixFutureEvents.insert c.heap c.map r a = ok (.Ok (), out) ∧
      Placed m out ys ∧ c.radix m out ys = (c.radix m r xs).put (project m a) := by
  obtain ⟨out, ys, call, good, _, eq⟩ :=
    radix_accept c m r xs a placed lo room (by simp [timerCollision, distinct.map])
  exact ⟨out, ys, call, good, eq distinct⟩

abbrev Allocate (A H M : Type) := core.ops.function.FnOnce A Unit (Small H M × Radix H M)

/-- An existing timeout key is reported before any possible promotion. -/
theorem timer_collision {A : Type} (alloc : Allocate A H M) (env : A) (s : Queue H M)
    (q : Layout) (a : Raw) (view : c.view m s q) (lo : q.base ≤ a.key.time_ns.val)
    (hit : timerCollision q (project m a) = true) :
    ∃ out, fel.ScalarFutureEvents.insert_with c.heap c.map alloc s a env =
      ok (.Err (.DuplicateEventKey a.key), out) := by
  unfold timerCollision at hit
  obtain ⟨tag, mem⟩ := of_decide_eq_true hit
  rw [project_kind] at tag
  rw [project_key] at mem
  cases s with
  | Small s =>
    change q = c.small m s at view
    subst q
    simp only [Store.small, project_keys] at mem
    obtain ⟨old, t, call⟩ := c.replace _ a mem
    refine ⟨.Small { s with timers := t }, ?_⟩
    simp [fel.ScalarFutureEvents.insert_with, fel.FutureEvents.needs_promotion, non_timeout,
      tag, fel.FutureEvents.insert, timeout, call, core.option.Option.is_some]
  | Radix r =>
    obtain ⟨xs, _, rfl⟩ := view
    simp only [Store.radix, project_keys] at mem
    obtain ⟨old, t, call⟩ := c.replace _ a mem
    have ge : a.key.time_ns ≥ r.last_time_ns := (UScalar.le_equiv ..).mpr lo
    have lt : ¬ a.key.time_ns < r.last_time_ns := fun h => Nat.not_lt_of_le lo ((UScalar.lt_equiv ..).mp h)
    refine ⟨.Radix { r with timers := t }, ?_⟩
    simp only [fel.ScalarFutureEvents.insert_with, fel.RadixFutureEvents.insert, ge, lt, ↓reduceIte,
      timeout, bind_ok, tag, decide_true, call, core.option.Option.is_some]
    simp

end FelProof.Live
