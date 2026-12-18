import Proof.TcpTimer.Coupled

namespace TcpTimerProof
open Aeneas.Std Result RustTcpTimer.event RustTcpTimer.fel RustTcpTimer.scalar RustTcpTimer.image
open LeanGuard.Days.Transport LeanGuard.Days.TcpEventLog
open private State State.last State.rto State.timer Flow Flow.state feedback matchesTimer
  from LeanGuard.Days.TcpWitness

/-- A timer key must be strictly ahead of the old timer map for immediate
    successful installation and selection. A heap tie still returns the
    same peek key. No conclusion about popping a duplicate follows. -/
def FirstFresh (s : FutureEvents) (e : Event) : Prop :=
  (∀ x ∈ s.timers, key e.key < key x.1) ∧
  (∀ p ∈ s.heap.entries, key e.key ≤ key p.key)

private theorem fresh_result {s : FutureEvents} {e : Event}
    (kind : e.kind = .RetransmissionTimeout) (sorted : Ordered s.timers)
    (heap : HeapOrdered s.heap.entries) (first : FirstFresh s e) :
    let xs := (e.key, e) :: s.timers
    let q := {s with timers := xs}
    Ordered xs ∧ s.insert e = ok (.Ok (), q) ∧ q.peek_key = ok (some e.key) := by
  obtain ⟨low, high, fresh⟩ := partition_before_all first.1
  have hs : Ordered ((e.key, e) :: s.timers) := List.pairwise_cons.mpr ⟨first.1, sorted⟩
  refine ⟨hs, ?_, ?_⟩
  · simp [small_insert s e kind sorted, status, fresh, store, low, high]
  · apply (small_peek_iff {s with timers := (e.key, e) :: s.timers} hs heap e.key).mpr
    refine ⟨by simp [pendingKeys], ?_⟩
    intro k mem
    rcases List.mem_append.mp mem with queued | timer
    · obtain ⟨p, hp, rfl⟩ := List.mem_map.mp queued
      exact first.2 p hp
    · obtain ⟨x, hx, rfl⟩ := List.mem_map.mp timer
      rcases List.mem_cons.mp hx with rfl | prior
      · exact DaysExecutor.EventKey.le_refl _
      · exact DaysExecutor.EventKey.lt_implies_le (first.1 x prior)

theorem first_fresh_iff (s : FutureEvents) (e : Event)
    (kind : e.kind = .RetransmissionTimeout) (sorted : Ordered s.timers)
    (heap : HeapOrdered s.heap.entries) :
    (∃ q, FutureEvents.insert s e = ok (.Ok (), q) ∧ q.peek_key = ok (some e.key)) ↔
      FirstFresh s e := by
  constructor
  · rintro ⟨q, inserted, selected⟩
    rw [small_insert s e kind sorted, Result.ok.injEq, Prod.mk.injEq] at inserted
    obtain ⟨ans, rfl⟩ := inserted
    have lower := ((small_peek_iff {s with timers := store e s.timers}
      (store_ordered e _ sorted) heap e.key).mp selected).2
    constructor
    · intro x hx
      have ne : x.1 ≠ e.key := by
        intro eq
        have err := (duplicate_iff e s.timers).mpr ⟨x, hx, eq⟩
        rw [ans] at err
        contradiction
      rcases DaysExecutor.EventKey.lt_trichotomy (key e.key) (key x.1) with lt | eq | gt
      · exact lt
      · exact False.elim (ne (key_injective eq.symm))
      · have mem : x ∈ smaller e.key s.timers := List.mem_filter.mpr ⟨hx, decide_eq_true gt⟩
        have le := lower x.1 (List.mem_append_right _
          (List.mem_map_of_mem (List.mem_append_left _ mem)))
        exact False.elim (ne (key_injective
          (DaysExecutor.EventKey.le_antisymm (DaysExecutor.EventKey.lt_implies_le gt) le)))
    · exact fun p hp => lower p.key (List.mem_append_left _ (List.mem_map_of_mem hp))
  · intro first
    obtain ⟨_, insert, peek⟩ := fresh_result kind sorted heap first
    exact ⟨_, insert, peek⟩

/-- Inserting the next timer, inspecting its deadline and cancelling
    its identity restores both concrete queues, including every field of
    the competing-event structures. -/
theorem arm_peek {s : FutureEvents} {r : RadixFutureEvents} (pair : Coupled s r)
    (node : NodeId) (a : TcpTimerState) (seq : U64)
    (floor : r.last_time_ns.val ≤ a.deadline_ns.val)
    (first : FirstFresh s (timeout node a seq)) :
    let e := timeout node a seq
    ∃ u v, FutureEvents.insert s e = ok (.Ok (), u) ∧ RadixFutureEvents.insert r e = ok (.Ok (), v) ∧
      Coupled u v ∧ FutureEvents.peek_key u = ok (some e.key) ∧
      ScalarFutureEvents.peek_min_time_ns (.Small u) = ok (some a.deadline_ns) ∧
      ScalarFutureEvents.peek_min_time_ns (.Radix v) = ok (some a.deadline_ns) ∧
      ScalarFutureEvents.remove_superseded_timer (.Small u) (token node a) = ok (.Ok e, .Small s) ∧
      ScalarFutureEvents.remove_superseded_timer (.Radix v) (token node a) = ok (.Ok e, .Radix r) := by
  let e := timeout node a seq
  let xs := (e.key, e) :: s.timers
  let u := {s with timers := xs}
  let v := {r with timers := xs}
  obtain ⟨sorted, small, peek⟩ := fresh_result rfl pair.ordered pair.heap first
  have paired : Coupled u v := coupled_replace pair xs sorted
  have radix : r.insert e = ok (.Ok (), v) := by
    obtain ⟨low, high, fresh⟩ := partition_before_all first.1
    rw [radix_insert r e rfl (pair.same.symm ▸ pair.ordered) floor, pair.same]
    simp [status, fresh, store, low, high, xs, v, e]
  have observed : ScalarFutureEvents.peek_min_time_ns (.Small u) = ok (some a.deadline_ns) := by
    change u.peek_key = ok (some e.key) at peek
    simp [ScalarFutureEvents.peek_min_time_ns, peek, core.option.Option.map,
      ScalarFutureEvents.peek_min_time_ns.closure.Insts.CoreOpsFunctionFnOnceTupleEventKeyU64.call_once,
      e, timeout]
  refine ⟨u, v, small, radix, paired, peek, observed, (coupled_peek paired).symm.trans observed, ?_⟩
  have hit : eligible (token node a) (e.key, e) = true := by
    simp [eligible, token, e, timeout, window, candidate, label, show (1#u16).val = 1 from rfl]
  have cancel := coupled_cancel paired (token node a)
  have found : u.timers.find? (eligible (token node a)) = some (e.key, e) :=
    List.find?_cons_of_pos hit
  have rest : u.timers.eraseP (eligible (token node a)) = s.timers :=
    List.eraseP_cons_of_pos hit
  simp only [found, rest, reply] at cancel
  refine ⟨cancel.1, ?_⟩
  have restore : {v with timers := s.timers} = r := by rw [← pair.same]
  rw [restore] at cancel
  exact cancel.2.1

/-- The timer accepted at child installation supplies the exact live
    timer predicate in the later timeout feedback. The witness may have
    processed intervening transitions as long as this timer is still live. -/
theorem arm_feedback_iff (parent : Event) (children : Children) (state : State)
    (node : NodeId) (a : TcpTimerState) (seq : U64) (src : Source)
    (locality : node.val = src.node) (attempt : a.attempt.val = State.last state)
    (deadline : a.deadline_ns.val = parent.key.time_ns.val + State.rto state)
    (positive : 0 < State.rto state) (room : children.val.length < Usize.max)
    (f : Flow) (live : State.timer (Flow.state f) = some (arm state parent))
    (step : Step) (row : step.row.event = view (timeout node a seq))
    (rows : List Row) (out : Flow × List Row × Bool × Bool) :
    let e := timeout node a seq
    ∃ added, TransitionState.insert_child parent e children = ok (.Ok (), added) ∧
      added.val = children.val ++ [e] ∧
      (added.val.reverse.map view).any (matchesTimer src (arm state parent)) = true ∧
      (feedback src f step rows = .ok out ↔ ∃ p r rs, step.packet = some p ∧
        rows = r :: rs ∧ timeoutRow src f step r ∧ out = (expired f r, rs, true, false)) := by
  obtain ⟨added, inserted, fields, installed⟩ :=
    child_install parent children state node a seq src locality attempt deadline positive room
  refine ⟨added, inserted, fields, installed, ?_⟩
  have ht : step.row.event.kind = "timeout" := by rw [row]; rfl
  have hit : matchesTimer src (arm state parent) step.row.event = true := by
    simp [row, matchesTimer, view, timeout, witnessKey, label, arm, locality, attempt, deadline]
  rw [timeout_total src f step rows ht out]
  simp [live, hit]

end TcpTimerProof
