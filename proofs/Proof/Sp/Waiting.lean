import Proof.Sp.Arrival
import Proof.Sp.Import

/-! Initial waiters and kept arrivals both append to certificate order.
Only an arrival inserts into physical order. A monitored row obtains
its class from the directed egress, an unmonitored row uses zero. -/
namespace SpProof

open Aeneas Aeneas.Std Result RustTime.event RustTime.image RustTime.scalar
open RustTime.mechanism_trace
open LeanGuard.Days.Sp.Semantics (Global SchedulerState QueuedPacket Kind step queueContains)

def column (port : Option LinkDescriptor) (p : Entry) : Nat :=
  if port.isSome then PfcControl.Admission.packetClass p.1 p.2.kind else 0

def waiter (t : Slice U64) (port : Option LinkDescriptor) (p : Entry) : QueuedPacket :=
  SpSpec.row (table t) (packet p.2) (column port p)

variable {t : Slice U64} {st : SchedulerState} {g : Global}
  {x : Entry} {xs history : List Entry} {port : Option LinkDescriptor}

/-- Common checker step, including the phase, fixed rate and table. -/
theorem waiting_step (valid : t.val ≠ []) (line : Nat) (key : DaysExecutor.EventKey)
    (id : Nat) (kind : Kind) (phase : kind = .initialQueued ∨ kind = .enqueue ∧ key.phase = 0)
    (lookup : g.schedulers.getD id {rate := port.map (·.rate_bps.val)} = st)
    (speed : st.rate = port.map (·.rate_bps.val)) (cfg : SpSpec.Config (table t) st)
    (timely : st.observed.any (· < key.timeNs) = true → st.idleWithWork = false)
    (size : 0 < x.2.size_bytes.val)
    (fresh : queueContains (x.2.flow.val, x.2.id.val) st.queue = false)
    (free : ∀ b ∈ st.pending, b.key ≠ (x.2.flow.val, x.2.id.val)) :
    ∃ next, step line g (SpSpec.event key kind id (table t).length (waiter t port x) none
        (port.map (·.rate_bps.val))) = .ok (setScheduler g id next) ∧
      SpSpec.Config (table t) next ∧ next.queue = st.queue ++ [waiter t port x] ∧
      next.pending = st.pending ∧ next.paused = st.paused ∧ next.rate = st.rate ∧
      next.observed = (if kind.isInitial then st.observed else some key.timeNs) := by
  have levels : table t ≠ [] := by simp [table, valid]
  obtain ⟨s, check, config, _, queue, pending, paused, rate, seen⟩ :=
    SpSpec.class_config levels (packet x.2) (column port x) cfg line key kind id none
      (port.map (·.rate_bps.val))
  have append := SpSpec.enqueue_checked (line := line) (key := key) (kind := kind)
    (scheduler := id) (classes := (table t).length) (rate := port.map (·.rate_bps.val))
    (st := s) (p := waiter t port x) size (by rw [queue]; exact fresh)
    (by rw [pending]; exact free)
  refine ⟨{s with queue := s.queue ++ [waiter t port x]
                  observed := if kind.isInitial then s.observed else some key.timeNs},
    ?_, config, by rw [queue], pending, paused, rate, by rw [seen]⟩
  simp only [waiter, SpSpec.event] at append check
  simp only [step, waiter, SpSpec.event, lookup, speed]
  rcases phase with rfl | ⟨rfl, zero⟩
  case' inr => simp only [zero, LeanGuard.Days.Sp.Semantics.expectedPhase]
  all_goals
    simp [Kind.isInitial, LeanGuard.Shared.require, setScheduler, check, append,
      Bind.bind, Pure.pure, Except.bind, Except.pure]
    intro h
    simp [timely h]

/-- The two switch arrival results and the packet-store update give
`Enqueued`. This binds the successful branch to the actual record and
the checker's post-queue. Only the wire class depends on monitoring. -/
theorem Enqueued.record {out : pfc.egress.Admission} {result : List PayloadId}
    (write : Enqueued t xs history x (.Ok out) result) (keep : out.kept = true)
    (valid : t.val ≠ []) (line : Nat) (key : EventKey) (node : NodeId) (slot : Usize)
    (phase : key.phase.val = 0)
    (location : ∀ l ∈ port, ∃ slots starts, ReservedFrom x.1 slots starts 1 ∧
      SwitchLink x.1 l.id ∧ (∃ busy, slots l.id = some busy) ∧ x.2.flow = x.1.id ∧
      TrafficAt x.1 slots starts x.2 l.id)
    (lookup : g.schedulers.getD (SpSpec.schedulerId node.val slot.val)
      {rate := port.map (·.rate_bps.val)} = st)
    (speed : st.rate = port.map (·.rate_bps.val)) (cfg : SpSpec.Config (table t) st)
    (timely : st.observed.any (· < key.time_ns.val) = true → st.idleWithWork = false)
    (queue : st.queue = history.map (waiter t port)) (size : 0 < x.2.size_bytes.val)
    (fresh : queueContains (x.2.flow.val, x.2.id.val) st.queue = false)
    (free : ∀ b ∈ st.pending, b.key ≠ (x.2.flow.val, x.2.id.val)) :
    let ys := xs.insertIdx (SpSpec.rank (level t) xs x) x
    result = ids ys ∧ SpSpec.Represents (level t) ys (history ++ [x]) ∧
    (∀ l ∈ port, ∃ c, sp_physical x.1 l.id = ok c ∧ c.val = column port x) ∧
    ∃ r id next, sp_record .Enqueue key node slot t x.2 none = ok (.Ok (.Sp r)) ∧
      sp_scheduler_id r.node r.queue_id = ok id ∧
      step line g (observe r id (column port x) (port.map (·.rate_bps.val))) =
        .ok (setScheduler g id.val next) ∧
      SpSpec.Config (table t) next ∧ next.queue = (history ++ [x]).map (waiter t port) ∧
      next.pending = st.pending ∧ next.paused = st.paused ∧ next.rate = st.rate ∧
      next.observed = some key.time_ns.val := by
  simp only [Enqueued, kept, keep, ite_true, SpSpec.enqueue] at write
  refine ⟨write.1, write.2, ?_, ?_⟩
  · intro l here
    obtain ⟨slots, starts, safe, source, egress, flow, loc⟩ := location l here
    obtain ⟨c, run, _, value⟩ := physical_refines safe source egress flow loc
    cases here
    exact ⟨c, run, value⟩
  obtain ⟨r, id, run, actual, slotId, _, _, _, _, identify, row⟩ :=
    record_refines .Enqueue key node slot x.2 none valid
  obtain ⟨_, get, eq⟩ := scheduler_id_refines r.node r.queue_id
  rw [identify, ok.injEq] at get
  rw [← get, actual, slotId] at eq
  obtain ⟨next, call, config, add, busy, paused, rate, seen⟩ :=
    waiting_step (x := x) valid line (EventProof.key key) _ .enqueue (.inr ⟨rfl, phase⟩)
      lookup speed cfg timely size fresh free
  refine ⟨r, id, next, run, identify, ?_, config, ?_, busy, paused, rate, seen⟩
  · rw [row, eq]
    exact call
  · simp [add, queue]

end SpProof
