import Proof.Fel.Read

/-! # From the extracted Scalar enum to the least eligible event -/

namespace FelProof.Live

open Aeneas Aeneas.Std Result RustTime EventProof DaysExecutor

variable {H M : Type} (c : Store H M) (m : Mark) (ops : Storage H M)

private theorem small_time (s : Small H M) :
    (peekKey (c.small m s)).map EventKey.timeNs = peek (c.small m s) := by
  cases hh : c.hs s.heap with
  | nil => cases ht : c.ts s.timers <;>
      simp [Store.small, peekKey, peek, headTime, earlierTime, lowest, hh, ht]
  | cons a tail =>
    cases ht : c.ts s.timers with
    | nil => simp [Store.small, peekKey, peek, headTime, earlierTime, lowest, hh, ht]
    | cons b bs =>
      by_cases lt : key b.key < key a.key
      · have le := time_le (EventKey.lt_implies_le lt)
        simp [Store.small, peekKey, peek, headTime, earlierTime, hh, ht, lt, Nat.min_eq_right le]
      · have le : key a.key ≤ key b.key := by
          rcases (EventKey.lt_trichotomy (key b.key) (key a.key)).resolve_left lt with eq | less
          · rw [eq]; exact EventKey.le_refl _
          · exact EventKey.lt_implies_le less
        simp [Store.small, peekKey, peek, headTime, earlierTime, hh, ht, lt,
          Nat.min_eq_left (time_le le)]

private theorem heap_size {r : Radix H M} {xs : Entries} {p : List Event}
    (valid : Rep (c.radix m r xs) p) (size : p.length ≤ Usize.max) :
    (c.hs r.current).length ≤ Usize.max := by
  rw [← valid.perm.length_eq] at size
  simp only [Layout.contents, Store.radix, List.length_append, List.length_map] at size
  omega

theorem peek_min_time (scan : BitScan ops) (s : Queue H M) (p : List Event)
    (model : c.models m s p) (size : p.length ≤ Usize.max) :
    ∃ t, fel.ScalarFutureEvents.peek_min_time_ns c.heap c.map ops s = ok t ∧
      t.map (fun n => n.val) = headTime p := by
  obtain ⟨q, view, valid⟩ := model
  have time : peek q = headTime p := by
    cases p with
    | nil => exact (pop_refines valid).1
    | cons => exact (pop_refines valid).1
  rw [← time]
  cases s with
  | Small s =>
    change q = c.small m s at view
    subst q
    obtain ⟨k, get, keyEq⟩ := small_peek c m s
    rw [← small_time, ← keyEq]
    refine ⟨k.map event.EventKey.time_ns, ?_, ?_⟩
    · cases k <;> simp [fel.ScalarFutureEvents.peek_min_time_ns, get, core.option.Option.map,
        fel.ScalarFutureEvents.peek_min_time_ns.closure.Insts.CoreOpsFunctionFnOnceTupleEventKeyU64.call_once]
    · cases k <;> rfl
  | Radix r =>
    obtain ⟨xs, placed, rfl⟩ := view
    exact radix_peek c m ops scan r xs placed valid.toShape (heap_size c m valid size)

/-- A small queue has no redistribution premise. On a large queue the
    buffer routine is required only if its guard requests a pull. -/
def Movement : Queue H M → Layout → Prop
  | .Small _, _ => True
  | .Radix r, q => Move c m ops r q.later

theorem pop_hot (scan : BitScan ops) (s : Queue H M) (q : Layout) (p : List Event)
    (view : c.view m s q) (valid : Rep q p) (size : p.length ≤ Usize.max)
    (move : Movement c m ops s q) :
    ∃ item out after, fel.ScalarFutureEvents.pop_hot c.heap c.map ops s = ok (.Ok item, out) ∧
      item.map (project m) = p.head? ∧ c.view m out after ∧ Rep after p.tail ∧
      ∀ a, item = some a → after.base ≤ a.key.time_ns.val := by
  cases s with
  | Small s =>
    change q = c.small m s at view
    subst q
    obtain ⟨item,h,t,run,head,rest,floor⟩ := pop_heads c m (c.small m s) s.heap s.timers p
      valid (.inr (.inl rfl))
    refine ⟨item, .Small ⟨h,t⟩, c.small m ⟨h,t⟩, ?_, head, rfl, rest, floor⟩
    simp [fel.ScalarFutureEvents.pop_hot, fel.FutureEvents.pop_hot, run]
  | Radix r =>
    obtain ⟨xs, placed, rfl⟩ := view
    obtain ⟨mid, ys, bins, layout, call⟩ :=
      prepare_pop c m ops scan r xs placed (heap_size c m valid size) valid.toShape move
    obtain ⟨rep, ready, _⟩ := prepare_spec valid
    obtain ⟨item,h,t,run,head,rest,floor⟩ := pop_heads c m (c.radix m mid ys)
      mid.current mid.timers p (layout.rep rep) (layout.ready ready)
    let out := { mid with current := h, timers := t }
    refine ⟨item, .Radix out, c.radix m out ys, ?_, head,
      ⟨ys, ⟨bins.bins, bins.cached⟩, rfl⟩, rest, floor⟩
    simp [fel.ScalarFutureEvents.pop_hot, call, finish, run, out]

/-- The inclusive stop and exclusive cut are applied by the Scalar
    caller to the live peek. Only the enabled case calls pop_hot. -/
theorem eligible (scan : BitScan ops) (s : Queue H M) (q : Layout) (p : List Event)
    (view : c.view m s q) (valid : Rep q p) (size : p.length ≤ Usize.max)
    (move : Movement c m ops s q) (stop : Nat) (horizon : Option Nat) :
    ∃ t, fel.ScalarFutureEvents.peek_min_time_ns c.heap c.map ops s = ok t ∧
      if t.any (fun n => FelProof.within stop horizon n.val) then
        ∃ a out, fel.ScalarFutureEvents.pop_hot c.heap c.map ops s = ok (.Ok (some a), out) ∧
          c.models m out p.tail ∧ FelSpec.Next stop horizon p (some (project m a)) p.tail
      else c.models m s p ∧ FelSpec.Next stop horizon p none p := by
  have model : c.models m s p := ⟨_,view,valid⟩
  obtain ⟨t,call,time⟩ := peek_min_time c m ops scan s p model size
  refine ⟨t,call,?_⟩
  have guard : t.any (fun n => FelProof.within stop horizon n.val) =
      (headTime p).any (FelProof.within stop horizon) := by
    rw [← time]
    cases t <;> rfl
  cases p with
  | nil =>
    rw [ite_eq_right (show t.any (fun n => within stop horizon n.val) ≠ true by rw [guard]; simp [headTime])]
    exact ⟨model, ⟨by simp [NoEligibleEvent], rfl⟩⟩
  | cons e es =>
    have spec := FelProof.eligible_head valid.valid stop horizon
    by_cases yes : t.any (fun n => within stop horizon n.val) = true
    · rw [ite_eq_left yes]
      rw [guard] at yes
      rw [ite_eq_left (show within stop horizon e.key.timeNs = true from yes)] at spec
      obtain ⟨item,out,after,run,head,relation,rep,_⟩ := pop_hot c m ops scan s q (e :: es)
        view valid size move
      cases item with
      | none => contradiction
      | some a =>
        have eq : project m a = e := Option.some.inj head
        exact ⟨a, out, run, ⟨after, relation, rep⟩, by rw [eq]; exact spec⟩
    · rw [ite_eq_right yes]
      rw [guard] at yes
      rw [ite_eq_right (show within stop horizon e.key.timeNs ≠ true from yes)] at spec
      exact ⟨model,spec⟩

end FelProof.Live
