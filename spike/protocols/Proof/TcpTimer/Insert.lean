import Proof.TcpTimer.MapInsert

namespace TcpTimerProof
open Aeneas.Std Result RustTcpTimer.event RustTcpTimer.scalar RustTcpTimer.fel

def status (e : Event) (xs : List Entry) : core.result.Result Unit ExecutionError :=
  if (oldValue e.key xs).isSome then .Err (.DuplicateEventKey e.key) else .Ok ()

theorem duplicate_iff (e : Event) (xs : List Entry) :
    status e xs = .Err (.DuplicateEventKey e.key) ↔ ∃ x ∈ xs, x.1 = e.key := by
  have eq (x y : EventKey) : key x = key y ↔ x = y := ⟨key_injective, congrArg key⟩
  have occurs : (oldValue e.key xs).isSome = true ↔ ∃ x ∈ xs, x.1 = e.key := by
    rw [oldValue, Option.isSome_map, List.find?_isSome]
    simp only [decide_eq_true_eq, eq]
  rw [← occurs, status]
  split <;> simp_all

/-- In the small queue, even a duplicate takes effect in the ordered map
    before the Rust error is returned. The non-timer heap is unchanged. -/
theorem small_insert (s : FutureEvents) (e : Event)
    (timeout : e.kind = .RetransmissionTimeout) (hs : Ordered s.timers) :
    FutureEvents.insert s e =
      ok (status e s.timers, {s with timers := store e s.timers}) := by
  have kind : EventKind.Insts.CoreCmpPartialEqEventKind.eq e.kind .RetransmissionTimeout =
      ok true := by rw [timeout]; rfl
  simp [FutureEvents.insert, kind]
  rw [(insert_map e s.timers hs).1]
  unfold status
  cases oldValue e.key s.timers <;> simp

/-- Every timestamp at or above the radix floor uses the identical map
    contract and leaves all buckets and the current heap unchanged. -/
theorem radix_insert (s : RadixFutureEvents) (e : Event)
    (timeout : e.kind = .RetransmissionTimeout) (hs : Ordered s.timers)
    (floor : s.last_time_ns.val ≤ e.key.time_ns.val) :
    RadixFutureEvents.insert s e =
      ok (status e s.timers, {s with timers := store e s.timers}) := by
  have kind : EventKind.Insts.CoreCmpPartialEqEventKind.eq e.kind .RetransmissionTimeout =
      ok true := by rw [timeout]; rfl
  have ge : e.key.time_ns ≥ s.last_time_ns := floor
  have nlt : ¬ e.key.time_ns < s.last_time_ns := Nat.not_lt.mpr floor
  simp [RadixFutureEvents.insert, ge, nlt, kind]
  rw [(insert_map e s.timers hs).1]
  unfold status
  cases oldValue e.key s.timers <;> simp

/-- The extracted debug profile checks the floor before testing the kind. -/
theorem radix_before_floor (s : RadixFutureEvents) (e : Event)
    (early : e.key.time_ns.val < s.last_time_ns.val) :
    RadixFutureEvents.insert s e = fail .panic := by
  have nge : ¬ e.key.time_ns ≥ s.last_time_ns := Nat.not_le.mpr early
  simp [RadixFutureEvents.insert, nge, core.fmt.rt.Argument.new_debug,
    core.fmt.rt.Argument.new_display, core.fmt.Arguments.new, core.fmt.Arguments, core.fmt.rt.Argument]

end TcpTimerProof
