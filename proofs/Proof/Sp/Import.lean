import Proof.Sp.Config
import Proof.Sp.Physical
import Proof.Sp.Record

/-! A busy import already passed selection. Its route and the M4 service
slot check suffice, even for a control frame in a hand-built checkpoint. -/
namespace SpProof

open Aeneas Aeneas.Std Result RustTime.event RustTime.image RustTime.scalar
open RustTime.mechanism_trace
open LeanGuard.Days.Sp.Semantics (Global SchedulerState QueuedPacket step)
open PfcControl.Admission (packetClass)

variable {f : FlowDescriptor} {slots : Slots} {starts : List Nat}
  {link : LinkId} {d : PacketDescriptor} {route : Slice LinkId}

/-- The only location premise is the egress check made on the imported
slot. There is no premise about a generated packet, tag or class. -/
theorem busy_physical (safe : ReservedFrom f slots starts 1) (source : SwitchLink f link)
    (busy : slots link = some (some d)) (flow : d.flow = f.id)
    (read : RustTime.validate.packet_route f d.kind = ok route) (here : link ∈ route.val) :
    ∃ c, sp_physical f link = ok c ∧ f.packet_priority d.kind = ok c ∧
      c.val = packetClass f d.kind := by
  by_cases rev : link ∈ f.reverse_route.val
  · obtain ⟨j, pos, hop⟩ := source rev
    obtain ⟨bound, eq⟩ := List.getElem?_eq_some_iff.mp hop
    have accepted := safe j pos bound
    rw [eq] at accepted
    obtain ⟨c, run, value, _, either⟩ := PfcControl.Admission.packet_priority_refines f d.kind
    refine ⟨c, ?_, run, value⟩
    have hc : c.val = f.feedback_priority.val := by
      rcases accepted _ busy with same | ⟨_, _, checked⟩
      · rcases either with rfl | rfl <;> first | exact same | rfl
      · exact value.trans (checked _ (by simp [serving, flow]))
    rw [physical_lookup, ite_eq_left rev, UScalar.eq_of_val_eq hc]
  · apply physical_refines safe source ⟨some d, busy⟩ flow
    cases tag : d.kind <;> rw [tag, RustTime.validate.packet_route] at read <;>
      simp only [ok.injEq] at read <;> subst route <;>
      simp [TrafficAt, tag, alloc.vec.Vec.deref, rev] at here ⊢ <;>
      first | exact here | exact (List.not_mem_nil (a := link)) here

def initialBusy (id classes : Nat) (p : QueuedPacket) (deadline : Nat) (rate : Option Nat) :=
  SpSpec.event ⟨0, 0, 0, 0⟩ .initialInService id classes p (some deadline) rate

def setScheduler (g : Global) (id : Nat) (s : SchedulerState) : Global :=
  ⟨g.schedulers.insert id s⟩

/-- A service marker followed by the corresponding departure, with no
intervening row. Both are complete SP checker steps, including the
phase and class table checks. -/
def BusyPair (id classes : Nat) (p : QueuedPacket) (deadline : Nat) (rate : Option Nat)
    (last : LeanGuard.Days.Sp.Semantics.Event) : Prop :=
  ∀ a b, ∃ before after,
    step a {} (initialBusy id classes p deadline rate) = .ok (setScheduler {} id before) ∧
    before.pending = some (SpSpec.pending p deadline a) ∧
    step b (setScheduler {} id before) last = .ok (setScheduler (setScheduler {} id before) id after) ∧
    after.pending = none ∧ after.observed = some deadline

private theorem pair {levels : List Nat} (valid : levels ≠ [])
    (p : LeanGuard.Days.Semantics.Packet) (c id : Nat) (rate : Option Nat)
    (key : DaysExecutor.EventKey) (phase : key.phase = 1) :
    BusyPair id levels.length (SpSpec.row levels p c) key.timeNs rate
      (SpSpec.event key .depart id levels.length (SpSpec.row levels p c) (some key.timeNs) rate) := by
  intro a b
  let q := SpSpec.row levels p c
  let zero : DaysExecutor.EventKey := ⟨0, 0, 0, 0⟩
  obtain ⟨s, initial, config, _, empty, idle, _, speed, seen⟩ :=
    SpSpec.class_config valid p c (SpSpec.initial_config levels rate) a zero .initialInService
      id (some key.timeNs) rate
  have fresh : LeanGuard.Days.Sp.Semantics.queueContains q.key s.queue = false := by
    rw [empty]
    rfl
  have first := SpSpec.initial_service_checked (line := a) (key := zero) (scheduler := id)
    (classes := levels.length) (deadline := key.timeNs) (rate := rate) idle fresh
  let active := { s with pending := some (SpSpec.pending q key.timeNs a) }
  have stable : SpSpec.Config levels active := config
  obtain ⟨u, next, _, _, _, pending, _, _, _⟩ :=
    SpSpec.class_config valid p c stable b key .depart id (some key.timeNs) rate
  have depart := SpSpec.depart_checked (line := b) (scheduler := id) (classes := levels.length)
    (p := q) (key := key) (start := a) (rate := rate) pending
  refine ⟨active, { u with pending := none, observed := some key.timeNs }, ?_, rfl, ?_, rfl, rfl⟩
  · simp only [SpSpec.event, q, zero] at initial first
    simp [initialBusy, step, SpSpec.event, LeanGuard.Days.Sp.Semantics.Kind.isInitial,
      LeanGuard.Shared.require, setScheduler, initial, first, active, q,
      Bind.bind, Pure.pure, Except.bind, Except.pure]
  · simp only [SpSpec.event, q] at next depart
    have lookup : (setScheduler {} id active).schedulers.getD id { rate } = active := by
      simp [setScheduler]
    have fixed : active.rate = rate := speed
    have unseen : active.observed = none := seen
    simp [step, SpSpec.event, LeanGuard.Days.Sp.Semantics.Kind.isInitial,
      LeanGuard.Days.Sp.Semantics.expectedPhase, phase, lookup, fixed, unseen,
      LeanGuard.Shared.require, next, depart, Bind.bind, Pure.pure, Except.bind, Except.pure]
    rfl

/-- Tie the fields and the first pending completion to the emitted
departure, including the physical class recovered without packet kind. -/
theorem busy_record {t : Slice U64} (valid : t.val ≠ [])
    (safe : ReservedFrom f slots starts 1) (source : SwitchLink f link)
    (busy : slots link = some (some d)) (flow : d.flow = f.id)
    (read : RustTime.validate.packet_route f d.kind = ok route) (here : link ∈ route.val)
    (node : NodeId) (slot : Usize) (rate : U64) (events : Slice Event) (e : Event)
    (found : events.val.find? (completion node d.id) = some e) (phase : e.key.phase.val = 1) :
    ∃ c q k v r id, sp_physical f link = ok c ∧ f.packet_priority d.kind = ok c ∧
      c.val = packetClass f d.kind ∧
      sp_departure events node d.id = ok (some e.key.time_ns) ∧
      sp_packet node t d = ok (.Ok (q, k, v)) ∧
      fields q k v c.val = SpSpec.row (table t) (packet d) c.val ∧
      sp_record .Depart e.key node slot t d (some e.key.time_ns) = ok (.Ok (.Sp r)) ∧
      sp_scheduler_id r.node r.queue_id = ok id ∧
      BusyPair id.val (table t).length (fields q k v c.val) e.key.time_ns.val
        (some rate.val) (observe r id c.val (some rate.val)) := by
  obtain ⟨c, get, kind, cls⟩ := busy_physical safe source busy flow read here
  obtain ⟨q, k, v, start, _, _, data⟩ := packet_refines node d valid
  obtain ⟨r, id, emit, src, slotEq, _, _, _, _, identify, row⟩ :=
    record_refines .Depart e.key node slot d (some e.key.time_ns) valid
  refine ⟨c, q, k, v, r, id, get, kind, cls, ?_, start, data _, emit, identify, ?_⟩
  · rw [departure_refines, found]
    rfl
  obtain ⟨id', call, value⟩ := scheduler_id_refines r.node r.queue_id
  rw [identify, ok.injEq] at call
  subst id'
  rw [value, src, slotEq, data, row]
  exact pair (levels := table t) (by simp [table, valid]) (packet d) c.val
    (SpSpec.schedulerId node.val slot.val) (some rate.val) (EventProof.key e.key) phase

end SpProof
