import Proof.Fel.Enqueue
import Proof.Fel.Duplicates

/-! # Promotion from the drained flat heap, in arbitrary storage order -/

namespace FelProof.Live

open Aeneas Aeneas.Std Result RustTime EventProof DaysExecutor

variable {H M A : Type} (c : Store H M) (m : Mark)

private def iterator (v : alloc.vec.Vec Raw) : alloc.vec.into_iter.IntoIter fel.Pending := v

private theorem iter_nil (v : alloc.vec.Vec Raw) (h : v.val = []) :
    alloc.vec.into_iter.IteratorIntoIter.next (iterator v) = ok (none, iterator v) := by
  unfold alloc.vec.into_iter.IteratorIntoIter.next iterator
  split
  · rfl
  next eq => simp [h] at eq

private theorem iter_cons (v : alloc.vec.Vec Raw) (a : Raw) (tail : List Raw)
    (h : v.val = a :: tail) :
    ∃ v' : alloc.vec.Vec Raw, alloc.vec.into_iter.IteratorIntoIter.next (iterator v) =
      ok (some a, iterator v') ∧ v'.val = tail := by
  unfold alloc.vec.into_iter.IteratorIntoIter.next iterator
  split
  next eq => simp [h] at eq
  next eq =>
    rw [h] at eq
    cases eq
    exact ⟨_, rfl, by simp⟩

/-- Loop invariant. The untouched suffix, already moved elements and
    transferred timeout map together have exactly the original keys. -/
theorem promotion_loop (item : Raw) (saved : Queue H M) (todo : List Raw)
    (v : alloc.vec.Vec Raw) (remaining : v.val = todo) (r : Radix H M)
    (xs : Entries) (placed : Placed m r xs) (zero : r.last_time_ns.val = 0)
    (room : todo.length + (c.radix m r xs).contents.length < Usize.max)
    (plain : kind item.kind ≠ .retransmissionTimeout)
    (prior : ((todo.map (project m) ++ (c.radix m r xs).contents).map Event.key).Nodup) :
    ∃ out ys, fel.ScalarFutureEvents.promote_and_insert_loop c.heap c.map (iterator v) saved item r =
      ok (.Ok (), .Radix out) ∧ Placed m out ys ∧
      Reflects (c.radix m out ys)
        ((scatter (c.radix m r xs) (todo.map (project m))).put (project m item)) := by
  induction todo generalizing v r xs with
  | nil =>
    simp only [List.length_nil, zero_add] at room
    obtain ⟨out, ys, add, good, layout, _⟩ := radix_accept c m r xs item placed
      (by rw [zero]; exact Nat.zero_le _) room (by simp [timerCollision, plain])
    refine ⟨out, ys, ?_, good, layout⟩
    rw [fel.ScalarFutureEvents.promote_and_insert_loop.eq_1, iter_nil v remaining, bind_ok]
    simp [add, core.result.Result.Insts.CoreOpsTry.branch]
  | cons a todo ih =>
    obtain ⟨v', step, rest⟩ := iter_cons v a todo remaining
    let q := c.radix m r xs
    have pm : (todo.map (project m) ++ project m a :: q.contents).Perm
        ((a :: todo).map (project m) ++ q.contents) := List.perm_middle
    have available := (pm.map Event.key).nodup_iff.mpr prior
    have hd : Distinct a q := by
      rw [List.map_append] at available
      exact (List.nodup_append.mp available).2.1
    simp only [List.length_cons] at room
    obtain ⟨mid, zs, add, good, layout⟩ := radix_insert c m r xs a placed
      (by rw [zero]; exact Nat.zero_le _) (by omega) hd
    have z : mid.last_time_ns.val = 0 := by
      have fl := congrArg Layout.floor layout
      rw [put_floor] at fl
      exact (Option.some.inj fl).trans zero
    have moved : (c.radix m mid zs).contents.Perm (project m a :: q.contents) := by
      rw [layout]
      exact put_contents _ _
    have cap : todo.length + (c.radix m mid zs).contents.length < Usize.max := by
      rw [moved.length_eq, List.length_cons]
      unfold q
      omega
    have perm := ((moved.append_left (todo.map (project m))).trans pm).map Event.key
    obtain ⟨out, ys, call, result, shape⟩ := ih v' rest mid zs good z cap
      (perm.nodup_iff.mpr prior)
    refine ⟨out, ys, ?_, result, ?_⟩
    · rw [fel.ScalarFutureEvents.promote_and_insert_loop.eq_1, step, bind_ok]
      simp [add, core.result.Result.Insts.CoreOpsTry.branch, call]
    · rw [layout] at shape
      exact shape

/-- Raw storage supplied by the allocation closure on the cold path.
    The old timeout map overwrites the destination map before the loop. -/
structure Vacant (r : Radix H M) : Prop where
  floor : r.last_time_ns.val = 0
  heap : c.hs r.current = []
  timers : c.ts r.timers = []
  bins : Placed m r []

def Allocates (alloc : Allocate A H M) (env : A) : Prop :=
  ∃ blank r, alloc.call_once env () = ok (blank, r) ∧ Vacant c m r

theorem promotion (alloc : Allocate A H M) (env : A) (empty : Allocates c m alloc env)
    (s : Small H M) (a : Raw)
    (room : (c.small m s).contents.length < Usize.max)
    (plain : kind a.kind ≠ .retransmissionTimeout)
    (prior : ((c.small m s).contents.map Event.key).Nodup) :
    ∃ out buffer, fel.ScalarFutureEvents.promote_and_insert c.heap c.map alloc (.Small s) a env =
      ok (.Ok (), out) ∧ buffer.Perm (c.small m s).heap ∧
      ∃ actual, c.view m out actual ∧
        Reflects actual ((promote (c.small m s) buffer).put (project m a)) := by
  obtain ⟨blank, r, init, vacant⟩ := empty
  have size : (c.hs s.heap).length ≤ Usize.max := by
    simp only [Store.small, Layout.contents, List.length_append, List.length_map] at room
    omega
  obtain ⟨v, drain, perm⟩ := c.drain s.heap size
  let start := { r with timers := s.timers }
  have view : c.radix m start [] = { floor := some 0, timers := (c.small m s).timers } := by
    simp [Store.radix, start, vacant.floor, vacant.heap, Store.small]
  have pm : (v.val.map (project m) ++ (c.radix m start []).contents).Perm
      (c.small m s).contents := by
    rw [view]
    simpa [Layout.contents, Store.small] using
      (perm.map (project m)).append_right ((c.ts s.timers).map (project m))
  have cap : v.val.length + (c.radix m start []).contents.length < Usize.max := by
    have len := pm.length_eq
    rw [List.length_append, List.length_map] at len
    exact len.trans_lt room
  obtain ⟨out, ys, call, placed, layout⟩ := promotion_loop c m a (.Small blank) v.val v rfl
    start [] ⟨vacant.bins.bins, vacant.bins.cached⟩ vacant.floor cap plain
    ((pm.map Event.key).nodup_iff.mpr prior)
  refine ⟨.Radix out, v.val.map (project m), ?_, perm.map (project m), ?_⟩
  · simp [fel.ScalarFutureEvents.promote_and_insert, init, core.mem.replace, drain,
      Aeneas.Std.alloc.vec.IntoIteratorVec.into_iter, start] at call ⊢
    erw [bind_ok]
    exact call
  · rw [view] at layout
    exact ⟨_, ⟨ys, placed, rfl⟩, layout⟩

/-- The actual enum branch and promotion trigger refine D1a's add for
    some permutation returned by the binary heap. -/
theorem insert_with (alloc : Allocate A H M) (env : A) (empty : Allocates c m alloc env)
    (s : Queue H M) (q : Layout) (a : Raw) (view : c.view m s q)
    (lo : q.base ≤ a.key.time_ns.val) (room : q.contents.length < Usize.max)
    (prior : (q.contents.map Event.key).Nodup)
    (no : timerCollision q (project m a) ≠ true) :
    ∃ out buffer after, fel.ScalarFutureEvents.insert_with c.heap c.map alloc s a env =
      ok (.Ok (), out) ∧ buffer.Perm q.heap ∧ add q buffer (project m a) = .ok after ∧
      ∃ actual, c.view m out actual ∧ Reflects actual after := by
  cases s with
  | Small s =>
    change q = c.small m s at view
    subst q
    have cap : (c.hs s.heap).length ≤ Usize.max := by
      simp only [Store.small, Layout.contents, List.length_append, List.length_map] at room
      omega
    rw [fel.ScalarFutureEvents.insert_with, needs_promotion c m s a cap, bind_ok]
    by_cases trigger : needsPromotion (c.small m s) (project m a) = true
    · have plain := (of_decide_eq_true trigger).2.1
      obtain ⟨out, buffer, call, perm, done⟩ := promotion c m alloc env empty s a room plain prior
      exact ⟨out, buffer, _, by rw [ite_eq_left trigger]; exact call,
        perm, by rw [add, ite_eq_right no, ite_eq_left trigger], done⟩
    · obtain ⟨out, call, shape⟩ := small_insert c m s a room no
      refine ⟨.Small out, _, (c.small m s).put (project m a), ?_, List.Perm.refl _, ?_,
        c.small m out, rfl, shape⟩
      · simp [trigger, call]
      · rw [add, ite_eq_right no, ite_eq_right trigger]
  | Radix r =>
    obtain ⟨xs, good, rfl⟩ := view
    obtain ⟨out, ys, call, placed, shape, _⟩ := radix_accept c m r xs a good lo room no
    refine ⟨.Radix out, _, (c.radix m r xs).put (project m a), ?_, List.Perm.refl _, ?_,
      c.radix m out ys, ⟨ys, placed, rfl⟩, shape⟩
    · simp [fel.ScalarFutureEvents.insert_with, call]
    · rw [add, ite_eq_right no]
      simp [needsPromotion, Store.radix]

theorem insert_refines (alloc : Allocate A H M) (env : A) (empty : Allocates c m alloc env)
    (s : Queue H M) (q : Layout) (a : Raw) (p : List Event) (view : c.view m s q)
    (good : Rep q p) (lo : q.base ≤ a.key.time_ns.val) (room : p.length < Usize.max)
    (fresh : key a.key ∉ p.map Event.key) :
    ∃ out after, fel.ScalarFutureEvents.insert_with c.heap c.map alloc s a env = ok (.Ok (), out) ∧
      c.view m out after ∧ Rep after (insertEvent (project m a) p) ∧ after.base ≤ q.base := by
  have distinct := distinct_of_rep good fresh
  obtain ⟨out, buffer, after, call, perm, addOk, actual, seen, relation⟩ := insert_with c m alloc env empty s q a view
    lo (good.perm.length_eq.trans_lt room) (List.nodup_cons.mp distinct).2
    (by simp [timerCollision, distinct.map])
  obtain ⟨_, model, rep, floor⟩ := add_refines good buffer perm lo (fits m a) fresh
  rw [addOk] at model
  cases model
  have obs := relation rep.toShape
  exact ⟨out, actual, call, seen, obs.rep rep, by rw [Layout.base, obs.floor]; exact floor⟩

/-- Even if an ordinary event repeats a key, the live operation preserves
    both occurrences. The weaker shape is enough for the pop diagnostic. -/
theorem ordinary_insertion (alloc : Allocate A H M) (env : A) (empty : Allocates c m alloc env)
    (s : Queue H M) (q : Layout) (a : Raw) (p : List Event) (view : c.view m s q)
    (good : Rep q p) (lo : q.base ≤ a.key.time_ns.val) (room : p.length < Usize.max)
    (plain : kind a.kind ≠ .retransmissionTimeout) :
    ∃ out after, fel.ScalarFutureEvents.insert_with c.heap c.map alloc s a env = ok (.Ok (), out) ∧
      c.view m out after ∧ Shape after ∧ after.contents.Perm (project m a :: p) := by
  have prior := (good.perm.map Event.key).nodup_iff.mpr (keys_nodup good.valid)
  obtain ⟨out, buffer, after, call, perm, addOk, actual, seen, relation⟩ :=
    insert_with c m alloc env empty s q a view lo (good.perm.length_eq.trans_lt room)
      prior (by simp [timerCollision, plain])
  obtain ⟨_, model, sh, pm, _⟩ :=
    FelProof.ordinary_insertion good (project m a) plain lo (fits _ _) buffer perm
  rw [addOk] at model
  cases model
  have obs := relation sh
  exact ⟨out, actual, call, seen, obs.shape sh, obs.contents.trans pm⟩

/-- The raw queue diagnoses precisely a timeout key already in the map.
    All other keys are accepted, including duplicates of ordinary events.
    The representation theorem requires freshness in that case. -/
theorem insert_duplicate_iff (alloc : Allocate A H M) (env : A) (empty : Allocates c m alloc env)
    (s : Queue H M) (q : Layout) (a : Raw) (p : List Event) (view : c.view m s q)
    (good : Rep q p) (lo : q.base ≤ a.key.time_ns.val) (room : p.length < Usize.max) :
    (∃ out, fel.ScalarFutureEvents.insert_with c.heap c.map alloc s a env =
      ok (.Err (.DuplicateEventKey a.key), out)) ↔
      kind a.kind = .retransmissionTimeout ∧
        ∃ b ∈ p, b.kind = .retransmissionTimeout ∧ b.key = key a.key := by
  refine Iff.trans ?_ (timer_duplicate_iff good (project m a))
  refine ⟨?_, timer_collision c m alloc env s q a view lo⟩
  rintro ⟨out, call⟩
  by_contra no
  have prior := (good.perm.map Event.key).nodup_iff.mpr (keys_nodup good.valid)
  obtain ⟨_, _, _, success, _⟩ := insert_with c m alloc env empty s q a view lo
    (good.perm.length_eq.trans_lt room) prior no
  rw [success] at call
  simp at call

end FelProof.Live
