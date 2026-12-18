import Proof.Constant.Step

namespace ConstantProof
open Aeneas Aeneas.Std Result RustConstant RustConstant.event RustConstant.image RustConstant.scalar
open LeanGuard.Days.Sources
open private Source Sender Source.packet Source.step Sender.active Sender.count Sender.bytes Sender.time
  Sender.status Sender.payload Sender.credit from LeanGuard.Days.Sources
open LeanGuard.Shared.Witness (Packet Stamp)

/-- This name is parsed back by Sources.snapshots. -/
theorem status_refines (tag : GeneratorStatus) :
    ∃ label h, mechanism_trace.status tag = ok (toStr label h) ∧
      LeanGuard.Days.MechanismEventLog.parseStatus label = .ok (status tag) := by
  cases tag
  · exact ⟨"scheduled", by rw [U32.max_eq]; decide +kernel, rfl, rfl⟩
  · exact ⟨"blocked", by rw [U32.max_eq]; decide +kernel, rfl, rfl⟩
  · exact ⟨"finished", by rw [U32.max_eq]; decide +kernel, rfl, rfl⟩
  · exact ⟨"stopped", by rw [U32.max_eq]; decide +kernel, rfl, rfl⟩

theorem sender_eq (a b : Sender) : (a == b) = true ↔ a = b := by
  cases a; cases b
  simp [BEq.beq, instBEqSender.beq]

/-- The two local dispatch comparisons in Sources.check:250–253, after
    the history, flow and packet lookups. They use the real Source.step. -/
def dispatch (i : Input) (g : FlowGeneratorState) (c : ConstantGenerator)
    (actual : Sender) (enqueued : List Nat) : Bool :=
  let next := Source.step (source i.node c) (sender g) i.stop.val (Sender.payload actual)
  let sent := Sender.bytes (sender g) < Sender.bytes next
  (enqueued == if sent then [i.packet.id.val] else []) && actual == next

theorem dispatch_iff (i : Input) (g : FlowGeneratorState) (c : ConstantGenerator) (out : Output)
    (run : assembled i g c = ok (.ok out)) (enqueued : List Nat) :
    dispatch i g c (sender out.generator) enqueued = true ↔
      i.packet.size_bytes = c.packet_size_bytes ∧ 0 < c.packet_size_bytes.val ∧
      enqueued = [i.packet.id.val] := by
  unfold dispatch
  simp only [Bool.and_eq_true, sender_eq, beq_iff_eq]
  have step := step_iff i g c out run
  have send (size : i.packet.size_bytes = c.packet_size_bytes)
      (pos : 0 < c.packet_size_bytes.val) :
      Sender.bytes (sender g) < Sender.bytes (sender out.generator) := by
    simp only [sender, (counters i g c out run).2.1, size]
    omega
  constructor
  · rintro ⟨queue, same⟩
    obtain ⟨size, pos⟩ := step.mp same.symm
    rw [← same, ite_eq_left (send size pos)] at queue
    exact ⟨size, pos, queue⟩
  · rintro ⟨size, pos, rfl⟩
    rw [step.mpr ⟨size, pos⟩, ite_eq_left (send size pos)]
    exact ⟨rfl, rfl⟩

/-- Packet fields read by the constant-source checker. Other fields of a
    data descriptor are blank in this projection. -/
def data (stamp : Stamp) (p : PacketDescriptor) : Packet :=
  ⟨stamp, p.id.val, p.flow.val, "data", p.size_bytes.val, p.ecn_marked,
    none, none, none, none, none, none, none, none, none, none, none⟩

def arrival (e : Event) : LeanGuard.Shared.Witness.Event :=
  ⟨⟨e.key.time_ns.val, e.key.phase.val, e.key.origin_node.val, e.key.origin_seq.val⟩,
    "packet_arrival", e.target.val, e.payload.val, none⟩

/-- Sources.check:235–240 specialized to an ordinary constant source. -/
def tick (s : Sender) (node : NodeId) (c : ConstantGenerator)
    (e : LeanGuard.Shared.Witness.Event) (p : Packet) : Bool :=
  (Sender.active s && e.kind == "packet_arrival" && e.key.phase == 0 && e.key.time == Sender.time s &&
   e.target == node.val && e.key.origin == node.val && e.payload == Sender.payload s && e.hop.isNone) &&
  (p.kind == "data" && !p.ce && p.bytes == Source.packet (source node c) (Sender.bytes s))

theorem labels (e : Event) (d : PacketDescriptor) (stamp : Stamp)
    (incoming : e.kind = .PacketArrival) (ordinary : d.kind = .Data) :
    ∃ h₁ h₂, certificate_capture.witnesses.event_kind e.kind = ok (toStr (arrival e).kind h₁) ∧
      certificate_capture.packet_kind_name d.kind = ok (toStr (data stamp d).kind h₂) := by
  rw [incoming, ordinary]
  exact ⟨by simp only [arrival, U32.max_eq]; decide +kernel,
    by simp only [data, U32.max_eq]; decide +kernel, rfl, rfl⟩

theorem tick_iff (i : Input) (g : FlowGeneratorState) (c : ConstantGenerator) (stamp : Stamp)
    (unblocked : g.next_emission.status ≠ .Blocked) :
    tick (sender g) i.node c (arrival i.trigger) (data stamp i.packet) = true ↔
      matched g.next_emission i.trigger ∧ i.trigger.key.phase.val = 0 ∧
      i.trigger.target = i.node ∧ i.trigger.key.origin_node = i.node ∧
      i.packet.ecn_marked = false ∧ i.packet.size_bytes = c.packet_size_bytes := by
  cases e : g.next_emission.status <;>
    simp [tick, sender, arrival, data, matched, e, status, Sender.active, source,
      Source.packet, UScalar.eq_equiv] at unblocked ⊢
  grind

end ConstantProof
