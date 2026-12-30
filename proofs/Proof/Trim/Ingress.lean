import Proof.Queue.Arrival
import Proof.Trim.Switch

/-! The interface between the ordinary data policy and the high FIFO.
The arriving data descriptor supplies the size and the CE bit in both modes.
A later hop sees a header as a member of the high class directly. -/

namespace TrimProof

open Aeneas Aeneas.Std Result RustTime image scalar
open QueueRole

def packetView (pkt : PacketDescriptor) (tag : TrimSpec.Kind) : TrimSpec.Packet :=
  ⟨pkt.id.val, pkt.size_bytes.val, tag, pkt.ecn_marked⟩

def offer (a : QueueSpec.Action) (selective : Bool) : trim.TrimArrival :=
  .Data (EcnProof.action (QueueProof.toAqm a)) (if a = .drop then selective else false)

/-- Compose the extracted decision and the high FIFO step. The image lookup
matters only for a refusal. The count bound excludes a packet-count overflow. -/
theorem data_arrival (pol : model.DropMarkPolicy) (adm : Admitted pol)
    (cap count bytes seed slot : U64) (pkt : PacketDescriptor) (e : event.Event)
    (q : trim.TrimQueueState) (p : TrimSpec.Port) (selective last : Bool)
    (held : Holds q p) (data : pkt.kind.is_data = ok true)
    (length : count.val = p.data.length) (depth : bytes.val = TrimSpec.bytesOf p.data)
    (short : count.val + 1 ≤ QueueSpec.maxWord) (room : p.trimmed + 1 < 2 ^ 64) :
    let x := packetView pkt (.data selective)
    let u := QueueSpec.variate seed.val e.target.val slot.val e.payload.val
    ∃ a out q',
      scalar.queue.decide pol cap count bytes pkt seed e slot = ok (.Ok (QueueProof.answer a)) ∧
      trim.arrive q pkt.id pkt.size_bytes (offer a selective) = ok (out, q') ∧
      TrimSpec.arrive (configOf q.config) (policyOf pol cap) last u p x (markPoint pol) =
        some (after (configOf q.config) last p x out) ∧
      Holds q' (after (configOf q.config) last p x out).1 ∧ q'.config = q.config ∧
      (∀ n, out = .Trimmed n → n.val = min pkt.size_bytes.val q.config.size_bytes.val) := by
  intro x u
  have yes : EcnProof.data pkt.kind = true :=
    by simpa only [(EcnProof.packet_kind_refines pkt.kind).2, ok.injEq] using data
  have shape : onEntry pol pkt = { x.asData with capable := markPoint pol = .arrival } := by
    cases pol <;> simp [onEntry, markPoint, x, packetView, TrimSpec.Packet.asData, packetOf, yes]
  obtain ⟨a, ha⟩ : ∃ a, decision pol cap count bytes pkt seed e slot = some a := by
    cases pol <;> simp [decision, policyOf, QueueSpec.Policy.decide, QueueSpec.tailDrop,
      Nat.not_lt.mpr short]
    split_ifs <;> simp
  have tell : Tells (policyOf pol cap) u p (markPoint pol) x (offer a selective) := by
    refine ⟨selective, a, rfl, ?_, rfl, fun h => by simp [h]⟩
    unfold decision at ha
    rw [length, depth, shape] at ha
    exact ha
  obtain ⟨out, q', step, spec, kept, config, size⟩ :=
    arrive_refines _ _ last _ _ q p x pkt.id pkt.size_bytes _ rfl held rfl rfl tell room
  refine ⟨a, out, q', ?_, step, spec, kept, config, size⟩
  rw [decide_spec pol adm, ha]
  rfl

/-- The actual second-hop adapter bypasses the data decision. It cannot
change the resident descriptor, take another mark or increment the trim count. -/
theorem header_arrival (img : SimulationImage) (queue : SwitchQueueState) (e : event.Event)
    (pkt : PacketDescriptor) (bytes slot : U64) (packets : packet_store.PacketStore ResidentPacket)
    (q : trim.TrimQueueState) (h : RoceTrimmedHeader) (flow : FlowDescriptor)
    (side : Option SackPort) (mode : queue.pfc = withTrim side q) (kind : pkt.kind = .RoceTrimmed h)
    (found : scalar.image_flow img pkt.flow = ok (.Ok flow)) :
    let fits := q.high_bytes.val + pkt.size_bytes.val ≤ q.config.trimmed_capacity_bytes.val
    ∃ q', scalar.queue.trim img queue e pkt bytes slot packets =
        ok (.Ok (if fits then .High else .Drop), { queue with pfc := withTrim side q' }, packets) ∧
      if fits then
        q'.high.contents = q.high.contents ++ [pkt.id] ∧
        q'.high_bytes.val = q.high_bytes.val + pkt.size_bytes.val ∧
        q'.trimmed_packets = q.trimmed_packets ∧ q'.config = q.config
      else q' = q := by
  obtain ⟨put, readTrim, writeTrim⟩ := trim_mut_eq side q
  intro fits
  obtain ⟨q', joined, effect⟩ := join_spec q pkt.id pkt.size_bytes q.config.trimmed_capacity_bytes
  refine ⟨q', ?_, effect⟩
  simp only [scalar.queue.trim, mode, readTrim, found, bind_ok, core.result.Result.Insts.CoreOpsTry.branch,
    kind, image.PacketKind.is_data, Bool.false_eq_true, ite_false, ite_true, uncurry, trim.arrive, joined, writeTrim]
  unfold fits
  split <;> rename_i h <;> simpa using h

/-- Control traffic shares the high FIFO with the headers, with its
own limit. In particular an ACK or NACK can never itself be trimmed. -/
theorem control_arrival (img : SimulationImage) (queue : SwitchQueueState) (e : event.Event)
    (pkt : PacketDescriptor) (bytes slot : U64) (packets : packet_store.PacketStore ResidentPacket)
    (q : trim.TrimQueueState) (flow : FlowDescriptor)
    (side : Option SackPort) (mode : queue.pfc = withTrim side q) (control : pkt.kind.is_data = ok false)
    (whole : ∀ h, pkt.kind ≠ .RoceTrimmed h)
    (found : scalar.image_flow img pkt.flow = ok (.Ok flow)) :
    let fits := q.high_bytes.val + pkt.size_bytes.val ≤ q.config.control_capacity_bytes.val
    ∃ q', scalar.queue.trim img queue e pkt bytes slot packets =
        ok (.Ok (if fits then .High else .Drop), { queue with pfc := withTrim side q' }, packets) ∧
      if fits then
        q'.high.contents = q.high.contents ++ [pkt.id] ∧
        q'.high_bytes.val = q.high_bytes.val + pkt.size_bytes.val ∧
        q'.trimmed_packets = q.trimmed_packets ∧ q'.config = q.config
      else q' = q := by
  obtain ⟨put, readTrim, writeTrim⟩ := trim_mut_eq side q
  intro fits
  obtain ⟨q', joined, effect⟩ := join_spec q pkt.id pkt.size_bytes q.config.control_capacity_bytes
  refine ⟨q', ?_, effect⟩
  simp only [scalar.queue.trim, mode, readTrim, found, bind_ok, core.result.Result.Insts.CoreOpsTry.branch,
    control, Bool.false_eq_true, ite_false]
  unfold fits
  cases k : pkt.kind <;> simp only [bind_ok, uncurry, Bool.false_eq_true, ite_false, ite_true, trim.arrive,
    joined, writeTrim] <;> first | exact (whole _ k).elim | split <;> rename_i h <;> simpa using h

end TrimProof
