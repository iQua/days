import Proof.Roce.Answer
import Proof.Roce.Peer

/-! Composition at a linked inbound packet. This gives the benefit of
receiver progress to the dependency step before allocating a reply.
A Full row has the same action, frontier and echoes as the wire output. -/

namespace RoceProof

open Aeneas Aeneas.Std Result RustTime RustTime.scalar RustTime.event RustTime.image
open RustTime.roce LeanGuard.Days.Roce LeanGuard.Days.RoceEventLog

def viewState (v : RoceReceiverView) : ReceiverState where
  expectedPsn := v.expected_psn.val
  packetsSinceAck := v.packets_since_ack.val
  lastNack := v.last_nack_psn.bind fun psn =>
    v.last_nack_time_ns.map fun t => ⟨psn.val, t.val⟩

theorem snapshot_state (s : RoceReceiverState) : viewState (snapshot s) = receiverState s := by
  unfold viewState snapshot receiverState
  cases s.last_nack <;> rfl

def rowOf (r : RoceReceiverRecord) (line : Nat) : ReceiverRow where
  key := EventProof.key r.key
  nodeId := r.node.val
  flowId := r.flow.val
  config := ⟨r.total_bytes.val, r.ack_every_packets.val, r.nack_interval_ns.val,
    r.duplicate_ack, r.ack_size_bytes.val⟩
  packet := ⟨r.packet_psn.val, r.packet_bytes.val, r.packet_ce⟩
  packetSentTimeNs := r.packet_sent_time_ns.val
  packetRetransmission := r.packet_retransmission
  action := action r.action
  feedbackAcknowledgment := r.feedback_acknowledgment.map UScalar.val
  feedbackPayload := r.feedback_payload.map UScalar.val
  feedbackCeEcho := r.feedback_ce_echo
  before := viewState r.before
  after := viewState r.after
  srcLine := line

/-- The checker has extra input conditions, e.g. a send strictly before
the arrival. Keep those conditions visible for imported packets. -/
theorem delivery_row (node : NodeId) (key : EventKey) (p : PacketDescriptor) (d : RoceDataHeader)
    (s t : RoceReceiverState) (a : qp.Arrival) (id : Option PayloadId)
    (arr : Arrived s p d key.time_ns a t) (sent : id.isSome = (action a.action).sendsFeedback)
    (line : Nat) :
    let row := rowOf (receiveRecord node key p d t a id) line
    row.config = receiverConfig s ∧ row.before = receiverState s ∧
    row.packet = incoming p d ∧ receiverOutput row = delivery s p d key.time_ns ∧
      (checkReceiverRow row = .ok () ↔ receiverInput row) := by
  intro row
  have hc : row.config = receiverConfig s := arr.config
  have hb : row.before = receiverState s := by
    change viewState a.before = _
    rw [arr.before, snapshot_state]
  have hp : row.packet = incoming p d := rfl
  have ht : row.key.timeNs = key.time_ns.val := rfl
  have send : row.feedbackPayload.isSome = row.action.sendsFeedback := by
    change (id.map UScalar.val).isSome = _
    rw [Option.isSome_map, sent]
    rfl
  have result : receiverOutput row = delivery s p d key.time_ns := by
    rw [← arr.result, ← sent]
    simp only [row, receiverOutput, rowOf, receiveRecord, snapshot_state, response]
    cases id <;> rfl
  refine ⟨hc, hb, hp, result, ?_⟩
  rw [row_iff row (ht ▸ U64.le_max key.time_ns), hc, hb, hp, ht, result, send]
  simp [delivery]

def Issued (p : PacketDescriptor) (d : RoceDataHeader) (t : RoceReceiverState)
    (a : qp.Arrival) (id : Option PayloadId) (out : ReceiverResult) : Prop :=
  let expected := RoceSpec.reply (incoming p d) d.sent_time_ns.val out
  match id with
  | none => expected = none
  | some token =>
    ∃ ack, qp.reply p d (answerTo t a p.ecn_marked token) = ok (.Ok ack) ∧
      ack.id = token ∧ ack.flow = p.flow ∧ ack.size_bytes = t.ack_size_bytes ∧
      ack.ecn_marked = false ∧ replyView ack = expected

theorem issued_reply (p : PacketDescriptor) (d : RoceDataHeader) (s t : RoceReceiverState)
    (a : qp.Arrival) (id : Option PayloadId) (now : U64) (arr : Arrived s p d now a t)
    (sent : id.isSome = (action a.action).sendsFeedback)
    (width : p.size_bytes.val < 2 ^ 32) : Issued p d t a id (delivery s p d now) := by
  rw [← arr.result]
  cases id with
  | none =>
    have silent : (action a.action).sendsFeedback = false := sent.symm
    simp [Issued, RoceSpec.reply, response, silent]
  | some token =>
    have sends : (action a.action).sendsFeedback = true := sent.symm
    have h := reply_refines p d (answerTo t a p.ecn_marked token)
    rw [ite_eq_left width] at h
    obtain ⟨ack, run, id, flow, size, unmarked, actual⟩ := h
    refine ⟨ack, run, id, flow, size, unmarked, ?_⟩
    rw [actual]
    simp [RoceSpec.reply, response, sends, incoming, receiverState, answerTo, echo]

/-- The exact admission bound on packet size discharges the echo conversion. -/
theorem admitted_data {g : FlowGeneratorState} {r : RoceGenerator} {s : RoceReceiverState}
    {p : PacketDescriptor} {d : RoceDataHeader}
    (state : StateOk g r) (peer : peerOk g r s)
    (kind : p.kind = .RoceData d) (resident : packetOk p g r (some (s.expected_psn, s.ack_size_bytes))) :
    validReceiverState (receiverConfig s) (receiverState s) ∧
      d.psn.val + p.size_bytes.val ≤ s.total_bytes.val ∧ 0 < p.size_bytes.val ∧
      p.size_bytes.val < 2 ^ 32 := by
  have hp := peer.1
  simp only [RoceSpec.eligibleReceiver, Bool.and_eq_true, decide_eq_true_eq, and_assoc] at hp
  obtain ⟨total, _, _, _, valid, _⟩ := hp
  simp only [packetOk, kind, RoceSpec.dataAllowed, Bool.and_eq_true, decide_eq_true_eq] at resident
  obtain ⟨⟨_, less⟩, size⟩ := resident
  simp only [receiverConfig, senderConfig, packetSize] at total size
  have hi : g.bytes_emitted.val ≤ r.pacer.total_bytes.val := state.order.total
  have mtu : 0 < r.pacer.mtu_bytes.val := state.order.mtu
  have width := state.paced.narrow
  exact ⟨valid, by omega, by omega, by omega⟩

/-- Host data arrival on the side of the receiver. The call to record
stage progress consumes the proved delta and leaves the transport state
alone. Only the reply, if any, is offered to the host queue. -/
theorem data_arrival_refines (node : NodeId) (count : U64) (key : EventKey)
    (p : PacketDescriptor) (d : RoceDataHeader) (s : RoceReceiverState)
    (received next sourced : U64) (idle pending : Bool)
    (kind : p.kind = .RoceData d) (valid : validReceiverState (receiverConfig s) (receiverState s))
    (range : d.psn.val + p.size_bytes.val ≤ s.total_bytes.val) (width : p.size_bytes.val < 2 ^ 32)
    (room : received.val < maxU64) (capacity : (delivery s p d key.time_ns).action.sendsFeedback →
      space node count next sourced) :
    ∃ a t id received' next' sourced',
      qp.arrive s p d key.time_ns = ok (.Ok a, t) ∧ Arrived s p d key.time_ns a t ∧
      answered node count key p d t a received next sourced idle pending id received' next' sourced' ∧
      Issued p d t a id (delivery s p d key.time_ns) ∧
      ∀ line, let row := rowOf (receiveRecord node key p d t a id) line
        receiverOutput row = delivery s p d key.time_ns ∧
        (checkReceiverRow row = .ok () ↔ receiverInput row) := by
  obtain ⟨a, t, ha, arr⟩ := arrival_refines s p d key.time_ns valid range
  rw [← arr.result] at capacity
  obtain ⟨id, recd, n, src, ans⟩ :=
    answer_refines node count key p d t a received next sourced idle pending kind room capacity
  have sent := ans.2.2.1
  exact ⟨a, t, id, recd, n, src, ha, arr, ans, issued_reply p d s t a id _ arr sent width,
    fun line => (delivery_row node key p d s t a id arr sent line).2.2.2⟩

end RoceProof
