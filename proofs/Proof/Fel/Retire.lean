import Proof.Fel.Storage

/-! # The extracted range, predicate, error and remove calls -/

namespace FelProof.Live

open Aeneas Aeneas.Std Result RustTime EventProof DaysExecutor

variable {H M F : Type}

/-- The inclusive range of an ordered map, for any callback. -/
def inBounds (f : core.ops.function.Fn F Raw Bool) (state : F)
    (lo hi : event.EventKey) (a : Raw) : Result Bool := do
  let l ← event.EventKey.Insts.CoreCmpOrd.cmp lo a.key
  let r ← event.EventKey.Insts.CoreCmpOrd.cmp a.key hi
  if l = .gt ∨ r = .gt then ok false else f.call state a

structure Search (ts : M → List Raw) where
  ops : scalar.TimerSearch M
  first : ∀ {F : Type} (f : core.ops.function.Fn F Raw Bool) (state : F) t lo hi (p : Raw → Bool),
    key lo ≤ key hi → (∀ a, inBounds f state lo hi a = ok (p a)) →
    ops.first_matching f t lo hi state = ok (((ts t).find? p).map event.Event.key)
  remove : ∀ t before (a : Raw) rest, ts t = before ++ a :: rest → key a.key ∉ keys before →
    ∃ t', ops.remove_key t a.key = ok (some a, t') ∧ ts t' = before ++ rest

def missing (s : scalar.SupersededTimer) :=
  scalar.ExecutionError.SupersededTimerMissing s.target s.payload s.deadline_ns

def MatchesRequest (s : scalar.SupersededTimer) (parent : Event) (timer : ArmedTimer) :=
  parent.target = s.target.val ∧ timer.token.payload = s.payload.val ∧
    timer.deadlineNs = s.deadline_ns.val

variable (c : Store H M) (m : Mark) (search : Search c.ts)

theorem retire_map (s : scalar.SupersededTimer) (parent : Event) (timer : ArmedTimer)
    (matchesRequest : MatchesRequest s parent timer) (t : M) (q : Layout)
    (entries : (c.ts t).map (project m) = q.timers)
    (distinct : (q.timers.map Event.key).Nodup) :
    ∃ result t', scalar.remove_superseded_timer search.ops t s = ok (result, t') ∧
      match lookup q parent timer with
      | none => result = .Err (missing s) ∧ t' = t
      | some e => ∃ a, result = .Ok a ∧ project m a = e ∧
          (c.ts t').map (project m) = q.timers.erase e := by
  obtain ⟨target, payload, deadline⟩ := matchesRequest
  let lo : event.EventKey := ⟨s.deadline_ns, 1#u16, s.target, 0#u64⟩
  let hi : event.EventKey := ⟨s.deadline_ns, 1#u16, s.target, core.num.U64.MAX⟩
  have bounds : s.key_bounds = ok (lo, hi) := by
    simp only [scalar.SupersededTimer.key_bounds, event.event_phase, bind_ok, lo, hi]
  let f := scalar.remove_superseded_timer.closure.Insts.CoreOpsFunctionFnTupleEventBool search.ops
  let p := fun a => decide (timer.carries parent.target (project m a))
  have test (a : Raw) : inBounds f s lo hi a = ok (p a) := by
    have h := timer_carrier s a (m a) timer payload deadline
    rw [inRange, bounds, bind_ok] at h
    unfold p
    rw [target]
    exact h
  have ordered : key lo ≤ key hi :=
    Or.inr ⟨rfl, Or.inr ⟨rfl, Or.inr ⟨rfl, Nat.zero_le _⟩⟩⟩
  have first := search.first f s t lo hi p ordered test
  unfold f at first
  have found : lookup q parent timer = ((c.ts t).find? p).map (project m) := by
    rw [lookup, ← entries, List.find?_map]; rfl
  rw [found]
  cases hit : (c.ts t).find? p with
  | none =>
    rw [hit] at first
    refine ⟨.Err (missing s), t, ?_, rfl, rfl⟩
    simp [scalar.remove_superseded_timer, bounds, first, core.option.Option.ok_or,
      core.result.Result.Insts.CoreOpsTry.branch, missing,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]
  | some a =>
    rw [hit] at first
    obtain ⟨before, rest, split⟩ := List.mem_iff_append.mp (List.mem_of_find?_eq_some hit)
    have fresh : key a.key ∉ keys before := by
      rw [← entries, project_keys, keys, split, List.map_append, List.map_cons] at distinct
      exact fun mem => List.disjoint_of_nodup_append distinct mem List.mem_cons_self
    obtain ⟨t', call, after⟩ := search.remove t before a rest split fresh
    refine ⟨.Ok a, t', ?_, a, rfl, rfl, ?_⟩
    · simp [scalar.remove_superseded_timer, bounds, first, core.option.Option.ok_or,
        core.result.Result.Insts.CoreOpsTry.branch, call, core.option.Option.expect, Result.ofOption]
    · have no : project m a ∉ before.map (project m) := by
        intro h
        apply fresh
        rw [← project_keys m]
        exact List.mem_map_of_mem h
      rw [after, ← entries, split, List.map_append, List.map_append, List.map_cons,
        List.erase_append_right _ no, List.erase_cons_head]

def timerMap : Queue H M → M
  | .Small s => s.timers
  | .Radix r => r.timers

def replaceMap (s : Queue H M) (t : M) : Queue H M :=
  match s with
  | .Small small => .Small { small with timers := t }
  | .Radix r => .Radix { r with timers := t }

theorem map_view (s : Queue H M) (q : Layout) (view : c.view m s q) :
    (c.ts (timerMap s)).map (project m) = q.timers ∧
      ∀ t, c.view m (replaceMap s t) { q with timers := (c.ts t).map (project m) } := by
  cases s with
  | Small s =>
    change q = c.small m s at view
    subst q
    exact ⟨rfl, fun _ => rfl⟩
  | Radix r =>
    obtain ⟨xs, placed, rfl⟩ := view
    exact ⟨rfl, fun _ => ⟨xs, ⟨placed.bins, placed.cached⟩, rfl⟩⟩

theorem cancel_refines (s : scalar.SupersededTimer) (parent : Event) (timer : ArmedTimer)
    (matchesRequest : MatchesRequest s parent timer) (state : Queue H M) (p : List Event)
    (model : c.models m state p) :
    ∃ result out, fel.ScalarFutureEvents.remove_superseded_timer search.ops state s =
      ok (result, out) ∧
      match cancelledTimer parent (some timer) p with
      | none => result = .Err (missing s) ∧ out = state
      | some e => ∃ a, result = .Ok a ∧ project m a = e ∧
          c.models m out (p.erase e) ∧ e.key ∉ (p.erase e).map Event.key ∧
          ∀ x ∈ p, timer.carries parent.target x → e.key ≤ x.key := by
  obtain ⟨q, view, rep⟩ := model
  obtain ⟨entries, update⟩ := map_view c m state q view
  have distinct : (q.timers.map Event.key).Nodup := by
    rw [timers_eq rep]
    exact (keys_nodup rep.valid).sublist ((List.filter_sublist ..).map _)
  obtain ⟨result, t, call, done⟩ := retire_map c m search s parent timer matchesRequest
    (timerMap state) q entries distinct
  refine ⟨result, replaceMap state t, ?_, ?_⟩
  · cases state <;>
      simp [timerMap, replaceMap, fel.ScalarFutureEvents.remove_superseded_timer,
        fel.FutureEvents.remove_superseded_timer, fel.RadixFutureEvents.remove_superseded_timer,
        call] at call ⊢
  · rw [← lookup_eq rep]
    cases h : lookup q parent timer with
    | none =>
      rw [h] at done
      obtain ⟨wrong, rfl⟩ := done
      exact ⟨wrong, by cases state <;> rfl⟩
    | some e =>
      rw [h] at done
      obtain ⟨a, reply, same, next⟩ := done
      obtain ⟨valid, gone⟩ := remove_rep rep (List.mem_of_find?_eq_some h)
      have newView := update t
      rw [next] at newView
      exact ⟨a, reply, same, ⟨_, newView, valid⟩, gone, (lookup_least rep parent timer h).2.2⟩

end FelProof.Live
