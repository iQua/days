import Proof.Sp.Config
import Proof.Sp.Physical
import Proof.Sp.Record
import Proof.Sp.Select
import Proof.Time.Link

/-! Compose the monitored and unmonitored winners with the record emitter and the SP
checker. The deadline comes from the checked link computation. The row
has no packet kind, so the writer must recover the class from the route. -/
namespace SpProof

open Aeneas Aeneas.Std Result RustTime.event RustTime.image RustTime.scalar
open RustTime.mechanism_trace LeanGuard.Days.Semantics
open LeanGuard.Days.Sp.Semantics (SchedulerState ensureClassConfig stepSchedule)

private theorem duration_positive {bytes rate : Nat} (nonzero : 0 < bytes) (link : 0 < rate) :
    0 < DaysExecutor.serializationTimeNs bytes rate := by
  rw [DaysExecutor.serializationTimeNs, DaysExecutor.ceilDiv]
  generalize eq : 8 * bytes * 1000000000 = bits
  have positive : 0 < bits := by omega
  by_cases large : rate ≤ bits
  · exact Nat.add_pos_left (Nat.div_pos large link) _
  · rw [Nat.mod_eq_of_lt (Nat.lt_of_not_ge large), ite_eq_right (Nat.ne_of_gt positive)]
    exact Nat.add_pos_right _ (by decide)

variable {t : Slice U64} {xs history : List Entry} {x : Entry} {m : Pfc.PauseMask}
  {slots : Slots} {starts : List Nat} {st : SchedulerState}

/-- Local checker transition for the observed service. The premises are
raw time, mask, location, queue, and prior configuration facts. Neither
the projected priority nor the expected key is supplied by the caller. -/
theorem schedule_record {s : PfcSelection} (valid : t.val ≠ [])
    (rep : SpSpec.Represents (level t) xs history) (win : Winner t m xs history s x)
    (link : LinkDescriptor) (key : EventKey) (slot : Usize) (line : Nat)
    (safe : ReservedFrom x.1 slots starts 1)
    (source : SwitchLink x.1 link.id) (monitored : ∃ busy, slots link.id = some busy)
    (flow : x.2.flow = x.1.id) (admitted : TrafficAt x.1 slots starts x.2 link.id)
    (size : 0 < x.2.size_bytes.val) (rate : 0 < link.rate_bps.val)
    {arrival : U64} (clock : link.arrival_time_ns key.time_ns s.packet.size_bytes = ok (.Ok arrival))
    (config : SpSpec.Config (table t) st)
    (mask : ∀ c, Pfc.eligible m c = !st.paused.contains c)
    (queue : st.queue = history.map (project t))
    (unique : (history.map fun z => (project t z).key).Nodup) (idle : st.pending = none) :
    ∃ deadline r id c next,
      U64.checked_sub arrival link.propagation_ns = some deadline ∧
      sp_record .Schedule key link.source slot t s.packet (some deadline) = ok (.Ok (.Sp r)) ∧
      sp_scheduler_id r.node r.queue_id = ok id ∧ sp_physical x.1 link.id = ok c ∧
      c.val = s.priority.val ∧
      let e := observe r id c.val (some link.rate_bps.val)
      ensureClassConfig line st e = .ok next ∧ SpSpec.Config (table t) next ∧
        stepSchedule line next e = .ok { next with
          queue := (SpSpec.remaining (level t) (allowed m) history).map (project t)
          pending := some (SpSpec.pending (project t x) deadline.val line) } := by
  rw [win.descriptor] at clock ⊢
  obtain ⟨deadline, sub, time, _⟩ := TimeProof.departure_refines _ _ _ _ clock
  obtain ⟨r, id, record, _, _, _, _, _, _, identify, row⟩ :=
    record_refines .Schedule key link.source slot x.2 (some deadline) valid
  obtain ⟨c, attributed, _, value⟩ := physical_refines safe source monitored flow admitted
  have levels : table t ≠ [] := by simp [table, valid]
  obtain ⟨next, check, new, _, same, free, pauses, _, _⟩ :=
    SpSpec.class_config levels (packet x.2) c.val config line (EventProof.key key) .schedule
      (SpSpec.schedulerId link.source.val slot.val) (some deadline.val) (some link.rate_bps.val)
  refine ⟨deadline, r, id, c, next, sub, record, identify, attributed,
    value.trans win.priority.symm, ?_⟩
  simp only [row, Option.map_some, transition]
  refine ⟨check, new, ?_⟩
  rw [value]
  apply SpSpec.schedule_checked rep win.first (project := project t) (fun _ => rfl)
    _ unique (same.trans queue) (free.trans idle)
  · change key.time_ns.val < deadline.val
    rw [time]
    exact Nat.lt_add_of_pos_right (duration_positive size rate)
  · intro r h
    cases h
    exact time
  · intro p
    rw [pauses]
    exact mask _

/-- The unmonitored format has no PFC or rate columns. LeanGuard uses
physical class zero for such packets, independently of their flow. -/
def plainRow (t : Slice U64) (p : Entry) := SpSpec.row (table t) (packet p.2) 0

/-- On a nonempty queue without PFC the selected occurrence is the head.
The scheduler still reports the actual serialization deadline. -/
theorem plain_schedule_record (valid : t.val ≠ [])
    (rep : SpSpec.Represents (level t) (x :: xs) history)
    (link : LinkDescriptor) (key : EventKey) (slot : Usize) (line : Nat)
    (size : 0 < x.2.size_bytes.val) (rate : 0 < link.rate_bps.val)
    {arrival : U64} (clock : link.arrival_time_ns key.time_ns x.2.size_bytes = ok (.Ok arrival))
    (config : SpSpec.Config (table t) st) (openPort : st.paused = [])
    (queue : st.queue = history.map (plainRow t))
    (unique : (history.map fun z => (plainRow t z).key).Nodup) (idle : st.pending = none) :
    ∃ deadline r id next,
      U64.checked_sub arrival link.propagation_ns = some deadline ∧
      deadline.val = key.time_ns.val +
        DaysExecutor.serializationTimeNs x.2.size_bytes.val link.rate_bps.val ∧
      sp_record .Schedule key link.source slot t x.2 (some deadline) = ok (.Ok (.Sp r)) ∧
      sp_scheduler_id r.node r.queue_id = ok id ∧
      let e := observe r id 0 none
      ensureClassConfig line st e = .ok next ∧ SpSpec.Config (table t) next ∧
        stepSchedule line next e = .ok { next with
          queue := (SpSpec.remaining (level t) (fun _ => true) history).map (plainRow t)
          pending := some (SpSpec.pending (plainRow t x) deadline.val line) } := by
  obtain ⟨deadline, sub, time, _⟩ := TimeProof.departure_refines _ _ _ _ clock
  obtain ⟨r, id, record, _, _, _, _, _, _, identify, row⟩ :=
    record_refines .Schedule key link.source slot x.2 (some deadline) valid
  have levels : table t ≠ [] := by simp [table, valid]
  obtain ⟨next, check, new, _, same, free, pauses, _, _⟩ :=
    SpSpec.class_config levels (packet x.2) 0 config line (EventProof.key key) .schedule
      (SpSpec.schedulerId link.source.val slot.val) (some deadline.val) none
  refine ⟨deadline, r, id, next, sub, time, record, identify, ?_⟩
  simp only [row, Option.map_some, transition]
  refine ⟨check, new, ?_⟩
  have hit : (x :: xs).find? (fun _ => true) = some x := rfl
  apply SpSpec.schedule_checked rep hit (project := plainRow t) (fun _ => rfl)
    _ unique (same.trans queue) (free.trans idle)
  · change key.time_ns.val < deadline.val
    rw [time]
    exact Nat.lt_add_of_pos_right (duration_positive size rate)
  · simp
  · intro p
    rw [pauses, openPort]
    rfl

end SpProof
