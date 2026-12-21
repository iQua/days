import Proof.Fel.Storage

/-! # The live heap/map merge, including duplicate diagnoses -/

namespace FelProof.Live

open Aeneas Aeneas.Std Result RustTime EventProof DaysExecutor

variable {H M : Type} (c : Store H M) (m : Mark)

def joined (q : Layout) (h : H) (t : M) :=
  { q with heap := (c.hs h).map (project m), timers := (c.ts t).map (project m) }

/-- The equal-key arm takes the heap element. No sortedness or uniqueness
    is needed for the comparison itself. -/
theorem take_min (q : Layout) (h : H) (t : M) :
    ∃ item h' t', fel.take_min c.heap c.map h t = ok (item, h', t') ∧
      choose (joined c m q h t) = item.map (fun a => (project m a, joined c m q h' t')) ∧
      (item = none → joined c m q h' t' = joined c m q h t) := by
  obtain ⟨h', pop, heap⟩ := c.pop h
  obtain ⟨t', take, timers⟩ := c.take t
  cases ht : c.ts t with
  | nil =>
    refine ⟨(c.hs h).head?, h', t, ?_, ?_, ?_⟩
    · cases hh : c.hs h <;>
        simp [fel.take_min, c.firstMap, ht, pop, hh, core.option.Option.map,
          fel.take_min.closure.Insts.CoreOpsFunctionFnOnceTuplePendingEvent.call_once]
    · cases hh : c.hs h <;> simp [choose, joined, ht, heap, hh, tailHeap]
    · intro nil
      have eq := List.head?_eq_none_iff.mp nil
      simp [joined, heap, eq]
  | cons b bs =>
    cases hh : c.hs h with
    | nil =>
      refine ⟨some b, h, t', ?_, ?_, by simp⟩
      · simp [fel.take_min, c.firstMap, c.firstHeap, ht, hh, take]
      · simp [choose, joined, ht, hh, timers, tailTimers]
    | cons a tail =>
      by_cases earlier : key b.key < key a.key
      · refine ⟨some b, h, t', ?_, ?_, by simp⟩
        · simp [fel.take_min, c.firstMap, c.firstHeap, ht, hh, lt_refines, earlier, take]
        · simp [choose, joined, ht, hh, timers, earlier, tailTimers]
      · refine ⟨some a, h', t, ?_, ?_, by simp⟩
        · simp [fel.take_min, c.firstMap, c.firstHeap, ht, hh, lt_refines, earlier, pop,
            core.option.Option.map,
            fel.take_min.closure.Insts.CoreOpsFunctionFnOnceTuplePendingEvent.call_once]
        · simp [choose, joined, ht, hh, heap, earlier, tailHeap]

abbrev PopReply := core.result.Result (Option Raw) scalar.ExecutionError

def checked (q : Layout) : Option Raw → PopReply
  | none => .Ok none
  | some a => if sameHead (key a.key) q.heap || sameHead (key a.key) q.timers
              then .Err (.DuplicateEventKey a.key) else .Ok (some a)

theorem check_heads (q : Layout) (h h' : H) (t t' : M) (item : Option Raw)
    (take : fel.take_min c.heap c.map h t = ok (item, h', t')) :
    fel.pop_heads c.heap c.map h t = ok (checked (joined c m q h' t') item, h', t') := by
  cases item with
  | none => simp [fel.pop_heads, take, checked]
  | some a =>
    cases hh : c.hs h' <;> cases ht : c.ts t' <;>
      simp [fel.pop_heads, take, checked, joined, c.firstHeap, c.firstMap, hh, ht,
        sameHead, key_eq_refines] <;> split_ifs <;> simp_all

/-- The remaining heads test exactly the duplicated minimum, also
    on the small path where D1a uses the equivalent minimum test. -/
theorem check_duplicate (q after : Layout) (a : Raw) (choice : Choice q (project m a) after) :
    checked after (some a) = .Err (.DuplicateEventKey a.key) ↔
      key a.key ∈ after.contents.map Event.key := by
  rw [← show (project m a).key = key a.key from rfl, ← duplicate_iff choice,
    duplicate_heads choice]
  cases hx : sameHead (key a.key) after.heap <;>
    cases hy : sameHead (key a.key) after.timers <;> simp [checked, hx, hy]

/-- In a ready state the merge extracts the first canonical event,
    preserves all remaining records and cannot report a duplicate. -/
theorem pop_heads (q : Layout) (h : H) (t : M) (p : List Event)
    (valid : Rep (joined c m q h t) p) (ready : Ready (joined c m q h t)) :
    ∃ item h' t', fel.pop_heads c.heap c.map h t = ok (.Ok item, h', t') ∧
      item.map (project m) = p.head? ∧ Rep (joined c m q h' t') p.tail ∧
      ∀ a, item = some a → (joined c m q h' t').base ≤ a.key.time_ns.val := by
  obtain ⟨item, h', t', run, chosen, nil⟩ := take_min c m q h t
  have check := check_heads c m q h h' t t' item run
  have proof := choose_spec valid.toShape ready
  rw [chosen] at proof
  cases item with
  | none =>
    have empty : (joined c m q h t).contents = [] := proof.1
    have eq : p = [] := List.Perm.eq_nil (empty ▸ valid.perm.symm)
    subst p
    exact ⟨none, h', t', check, rfl, by rw [nil rfl]; exact valid, by simp⟩
  | some a =>
    have choice : Choice (joined c m q h t) (project m a) (joined c m q h' t') := proof
    obtain ⟨rest, rfl, rep, no, floor⟩ := choice.refines valid
    rw [duplicate_heads choice] at no
    have success : checked (joined c m q h' t') (some a) = .Ok (some a) :=
      ite_eq_right no
    rw [success] at check
    exact ⟨some a, h', t', check, rfl, rep, by rintro b hb; cases hb; exact floor⟩

theorem small_peek (s : Small H M) :
    ∃ k, fel.FutureEvents.peek_key c.heap c.map s = ok k ∧
      k.map key = peekKey (c.small m s) := by
  cases hh : c.hs s.heap with
  | nil =>
    cases ht : c.ts s.timers <;>
      simp [fel.FutureEvents.peek_key, c.firstHeap, c.firstMap, hh, ht, peekKey, Store.small]
  | cons a tail =>
    cases ht : c.ts s.timers with
    | nil => simp [fel.FutureEvents.peek_key, c.firstHeap, c.firstMap, hh, ht, peekKey, Store.small]
    | cons t ts =>
      by_cases earlier : key t.key < key a.key <;>
        simp [fel.FutureEvents.peek_key, c.firstHeap, c.firstMap, hh, ht, lt_refines,
          earlier, peekKey, Store.small]

end FelProof.Live
