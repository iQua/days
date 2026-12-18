import Proof.TcpTimer.Live
import Proof.TcpTimer.Maintained

namespace TcpTimerProof
open Aeneas.Std Result RustTcpTimer.event RustTcpTimer.fel RustTcpTimer.scalar

/-- Equal timer contents and equal sets of competing timestamps. No
    correspondence between the concrete layouts of the two queues. -/
structure Coupled (s : FutureEvents) (r : RadixFutureEvents) : Prop where
  same : r.timers = s.timers
  ordered : Ordered s.timers
  heap : HeapOrdered s.heap.entries
  ready : Maintained r
  competitors : ∀ t, queuedAt r t ↔ ∃ p ∈ s.heap.entries, p.key.time_ns = t

theorem coupled_empty (s : FutureEvents) (r : RadixFutureEvents)
    (heap : s.heap.entries = []) (current : r.current.entries = [])
    (small : s.timers = []) (radix : r.timers = []) (mask : r.non_empty = 0#u64)
    (empty : ∀ i < 64, slot r i = []) (sentinel : ∀ i < 64, slotMin r i = core.num.U64.MAX) :
    Coupled s r := by
  refine ⟨radix.trans small.symm, by simp [Ordered, small], by simp [HeapOrdered, heap],
    ⟨⟨?_, ?_, ?_, ?_, ?_⟩, by simp [HeapOrdered, current], fun i hi _ => sentinel i hi⟩, ?_⟩
  · simp [current]
  · intro i hi
    rw [empty i hi, mask]
    change (0#64).getLsbD i = true ↔ _
    simp
  · intro i hi
    simp [empty i hi]
  · intro i hi
    simp [empty i hi]
  · intro i hi
    simp [empty i hi]
  · intro t
    simp only [queuedAt, current, heap]
    simp
    intro i hi
    simp [empty i hi]

theorem coupled_peek {s : FutureEvents} {r : RadixFutureEvents} (pair : Coupled s r) :
    ScalarFutureEvents.peek_min_time_ns (.Small s) =
      ScalarFutureEvents.peek_min_time_ns (.Radix r) := by
  apply peek_agrees s r pair.ordered pair.heap (pair.same.symm ▸ pair.ordered) pair.ready.valid
  intro t
  rw [pair.competitors, pair.same]
  simp [pendingKeys, timerAt, or_and_right, exists_or]

theorem coupled_replace {s : FutureEvents} {r : RadixFutureEvents} (pair : Coupled s r)
    (xs : List Entry) (sorted : Ordered xs) :
    Coupled {s with timers := xs} {r with timers := xs} := by
  have v := pair.ready.valid
  exact ⟨rfl, sorted, pair.heap, ⟨⟨v.current, v.marked, v.placed, v.lower, v.attained⟩,
    pair.ready.heap, pair.ready.empty⟩, pair.competitors⟩

/-- Both concrete Rust insertions give the same reply and preserve
    agreement even when they report a duplicate timer key. -/
theorem coupled_insert {s : FutureEvents} {r : RadixFutureEvents} (pair : Coupled s r)
    (e : Event) (floor : r.last_time_ns.val ≤ e.key.time_ns.val)
    (room : e.kind ≠ .RetransmissionTimeout → r.last_time_ns.val < e.key.time_ns.val →
      (slot r (bucket e.key.time_ns r.last_time_ns)).length < Usize.max) :
    ∃ ans a b, FutureEvents.insert s e = ok (ans, a) ∧ RadixFutureEvents.insert r e = ok (ans, b) ∧
      b.last_time_ns = r.last_time_ns ∧ Coupled a b := by
  by_cases kind : e.kind = .RetransmissionTimeout
  · have small := small_insert s e kind pair.ordered
    have radix := radix_insert r e kind (pair.same.symm ▸ pair.ordered) floor
    rw [pair.same] at radix
    exact ⟨_, _, _, small, radix, rfl, coupled_replace pair _ (store_ordered _ _ pair.ordered)⟩
  · obtain ⟨a, small, timersA, perm, heap, _⟩ :=
      small_competitor s e kind pair.heap pair.ordered
    obtain ⟨b, radix, timersB, clock, ready, times⟩ :=
      radix_competitor r e kind pair.ready floor (room kind)
    refine ⟨_, a, b, small, radix, clock, timersB.trans (pair.same.trans timersA.symm),
      timersA.symm ▸ pair.ordered, heap, ready, ?_⟩
    intro t
    rw [times, pair.competitors]
    simp only [perm.mem_iff, List.mem_cons]
    simp [or_and_right, exists_or]

theorem coupled_cancel {s : FutureEvents} {r : RadixFutureEvents} (pair : Coupled s r)
    (t : SupersededTimer) :
    let ans := reply t (s.timers.find? (eligible t))
    let xs := s.timers.eraseP (eligible t)
    let a := {s with timers := xs}
    let b := {r with timers := xs}
    ScalarFutureEvents.remove_superseded_timer (.Small s) t = ok (ans, .Small a) ∧
    ScalarFutureEvents.remove_superseded_timer (.Radix r) t = ok (ans, .Radix b) ∧
    Coupled a b := by
  have run := remove_refines t _ pair.ordered
  refine ⟨?_, ?_, coupled_replace pair _ (List.Pairwise.sublist List.eraseP_sublist pair.ordered)⟩
  · simp [ScalarFutureEvents.remove_superseded_timer, FutureEvents.remove_superseded_timer, run]
  · simp [ScalarFutureEvents.remove_superseded_timer, RadixFutureEvents.remove_superseded_timer,
      pair.same, run]

end TcpTimerProof
