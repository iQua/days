import Proof.Dispatch.TcpData
import Proof.Tcp.Dispatch

/-! # The protocol step of a TCP receiver

`Acknowledges` is what a segment does to the host of its receiver, as a function of the
host's row and the packet that the run brings. `tcp_acknowledges` says that the shipped
handler takes this step. `Acknowledges.refines` says that the step is the receiver of the TCP
specification: it merges the segment, and answers with one cumulative acknowledgment. -/

namespace DispatchProof.HostArm

open Aeneas Aeneas.Std Result RustTime DaysExecutor DispatchSpec EventProof FelProof.Live
open Model Completion SwitchArm

variable {sentBits : SentBits}

/-- **What a TCP segment does to its host.** `brings` is the packet of the event, fixed by the
    run. The first receiver of the flow takes the segment (`Merges`), and one acknowledgment joins the
    queue. Under DCTCP it echoes the segment's CE bit, and with SACK it carries the blocks of the receiver (`Attached`). No timer is released. The step also tells what it read: the
    packet and its header, the place of the host, and the bytes that extend the prefix of the receiver. -/
inductive Acknowledges (brings : Raw → image.PacketDescriptor → Prop) (input : RoleState (family (Role Kept)) .host)
    (a : Raw) : image.PacketDescriptor → image.TcpDataHeader → stage_index.HostStageSlot → U64 → Plan Kept → Option ArmedTimer → Prop
  | takes {packet : image.PacketDescriptor} {header : image.TcpDataHeader} {flow : image.FlowDescriptor}
      {i : stage_index.HostStageSlot} {position : Usize} {r r' : image.TcpReceiverState} {advance : U64}
      {nodes count total cursor : U64} {id : event.PayloadId} {table : image.TcpReceivers} {found : Option sack.SackBlocks}
      {reply : image.PacketDescriptor} {blocks : Option image.SackReply}
      (brought : brings a packet) (kind : packet.kind = .TcpData header)
      (route : scalar.image_flow input.privateState.rest.net packet.flow = ok (.Ok flow))
      (index : input.privateState.rest.index = some i)
      (first : stage_index.HostStageIndex.first_receiver i.index packet.flow = ok (some position, i.index))
      (receiver : (tcpRows input.privateState.rest.state.tcp_receivers).val[position.val]? = some r)
      (receives : Merges a.target packet.flow header.sequence packet.size_bytes input.privateState.rest.state.tcp_receivers position r table r' advance found)
      (many : nodes.val = input.privateState.rest.net.nodes.val.length)
      (minted : event.PayloadId.from_node_sequence a.target nodes input.privateState.rest.state.next_payload_seq =
        ok (some id))
      (counts : count.val = input.privateState.rest.state.received_packets.val + 1 ∧
        total.val = input.privateState.rest.state.sourced_packets.val + 1 ∧
        cursor.val = input.privateState.rest.state.next_payload_seq.val + 1)
      (answers : Attached (acknowledgment flow.dctcp packet header.sent_time_ns r' id) found reply blocks) :
      Acknowledges brings input a packet header i advance
        (settles input a { input.privateState.rest.state with
            tcp_receivers := table
            received_packets := count, sourced_packets := total, next_payload_seq := cursor }
          (input.privateState.wake || input.committedService.isEmpty)
          (some (reply, input.committedService.isEmpty && !input.privateState.wake)) flow.dctcp (ends := some .Delivered) (blocks := blocks)) none

/-- **The step is the shipped handler's**, in the form that `answered` asks for. -/
theorem tcp_acknowledges {SPRAY : Bool} {x w x1 y : Rust} {node : image.NodeDescriptor} {a : Raw}
    {packet : image.PacketDescriptor} {header : image.TcpDataHeader} {blank mid children : Children}
    {s s₁ s' : image.HostState} {i : stage_index.HostStageSlot} {stages index causes} {position : Usize} {r r' : image.TcpReceiverState} {advance : U64}
    {id : event.PayloadId} {count total cursor : U64} {echoed : Option U32} {flow : image.FlowDescriptor} {table receivers : image.TcpReceivers}
    {found : Option sack.SackBlocks} {reply : image.PacketDescriptor} {blocks : Option image.SackReply}
    {brings : Raw → image.PacketDescriptor → Prop}
    (does : Receives SPRAY flow.dctcp x w x1 y node a packet header blank mid children s s₁ i stages index causes position r r' advance id count total
      cursor echoed table receivers found reply blocks)
    (owner : node.id = a.target) (brought : brings a packet) (kind : packet.kind = .TcpData header)
    (route : scalar.image_flow x.image packet.flow = ok (.Ok flow))
    (after : s' = { s₁ with queue := s'.queue, next_origin_seq := s'.next_origin_seq }) :
    let input := decode (R := Role Kept) (k := .host) ((hostStorage sentBits).table x)
      (row sentBits (indices x.hosts) x.tcp_sent_segments x.image node.state_slot.val s)
    Acknowledges brings input a packet header i advance (settles input a (erase s') s'.tx_ready_pending
      (some (reply, s.in_service.isNone && !s.tx_ready_pending))
      flow.dctcp (ends := some .Delivered) (blocks := blocks)) none := by
  intro input
  obtain ⟨nodes, many, minted⟩ := does.minted
  have step := Acknowledges.takes (brings := brings) (input := input) (a := a)
    brought kind route does.slot does.first (by change (tcpRows (withoutOptions _)).val[_]? = _; rw [tcpRows_withoutOptions]; exact does.receiver)
    (owner ▸ does.receives.erased) many (owner ▸ minted) does.counts does.answers
  have idle : ((s.in_service.map (·.val)).toList.isEmpty) = s.in_service.isNone := by cases s.in_service <;> rfl
  have ready : input.committedService.isEmpty = s.in_service.isNone := idle
  rw [ready] at step
  have state : erase s' = { erase s with
      tcp_receivers := withoutOptions table, received_packets := count, sourced_packets := total, next_payload_seq := cursor } := by
    rw [after, does.row, ← does.stripped]; rfl
  have wake : s'.tx_ready_pending = (s.tx_ready_pending || s.in_service.isNone) := by rw [after, does.row]
  rw [state, wake]
  exact step

/-- **The row, the event and the packet fix the step.** -/
theorem Acknowledges.once {brings : Raw → image.PacketDescriptor → Prop}
    (single : ∀ a p q, brings a p → brings a q → p = q) {input : RoleState (family (Role Kept)) .host} {a : Raw}
    {packet packet' header header' i i' advance advance'} {plan plan' : Plan Kept} {timer timer' : Option ArmedTimer}
    (one : Acknowledges brings input a packet header i advance plan timer) (two : Acknowledges brings input a packet' header' i' advance' plan' timer') :
    packet = packet' ∧ header = header' ∧ i = i' ∧ advance = advance' ∧ plan = plan' ∧ timer = timer' := by
  cases one with
  | takes brought kind route index first receiver receives many minted counts answers =>
  cases two with
  | takes brought' kind' route' index' first' receiver' receives' many' minted' counts' answers' =>
  obtain rfl := single _ _ _ brought brought'
  have e := kind.symm.trans kind'
  simp only [image.PacketKind.TcpData.injEq] at e
  subst e
  have e := same (route.symm.trans route')
  simp only [core.result.Result.Ok.injEq] at e
  subst e
  obtain rfl := Option.some.inj (index.symm.trans index')
  have e := same (first.symm.trans first')
  simp only [Prod.mk.injEq, Option.some.injEq, and_true] at e
  subst e
  obtain rfl := Option.some.inj (receiver.symm.trans receiver')
  obtain ⟨rfl, rfl, rfl, rfl⟩ := receives.once receives'
  obtain rfl := UScalar.eq_of_val_eq (many.trans many'.symm)
  obtain rfl := Option.some.inj (same (minted.symm.trans minted'))
  obtain rfl := UScalar.eq_of_val_eq (counts.1.trans counts'.1.symm)
  obtain rfl := UScalar.eq_of_val_eq (counts.2.1.trans counts'.2.1.symm)
  obtain rfl := UScalar.eq_of_val_eq (counts.2.2.trans counts'.2.2.symm)
  obtain ⟨rfl, rfl⟩ := answers.once answers'
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- **The whole step of a segment at a receiver.** The receiver at `position` is `r'` afterwards, the three counters are `total`, `next` and
    `sourced`, and `answer` joins the queue. An idle transmitter wakes up. Nothing else changes. -/
def answers (input : RoleState (family (Role Kept)) .host) (a : Raw) (position : Usize) (r' : image.TcpReceiverState)
    (answer : image.PacketDescriptor) (echoes : Bool) (total next sourced : U64) : Plan Kept :=
  settles input a { input.privateState.rest.state with
      tcp_receivers := rerowed ((tcpRows input.privateState.rest.state.tcp_receivers).set position r') input.privateState.rest.state.tcp_receivers
      received_packets := total, sourced_packets := sourced, next_payload_seq := next }
    (input.privateState.wake || input.committedService.isEmpty) (some (answer, input.committedService.isEmpty && !input.privateState.wake)) echoes
    (ends := some .Delivered)

/-- **The step of a receiver without SACK is the receiver of the TCP specification.** The segment is merged into the
    receiver's bytes, and the answer is the cumulative acknowledgment of the specification, with
    its CE echo under DCTCP. The premise is about the receiver before the call and the segment:
    its bytes are inside the transfer, and the receiver is in the validator's domain. The step
    keeps that domain (`Reception`). The last part fixes the whole step (`answers`). -/
theorem Acknowledges.refines {brings : Raw → image.PacketDescriptor → Prop}
    {input : RoleState (family (Role Kept)) .host} {a : Raw} {packet header i advance} {plan : Plan Kept} {timer : Option ArmedTimer}
    (does : Acknowledges brings input a packet header i advance plan timer)
    (plain : sacked input.privateState.rest.state.tcp_receivers packet.flow false = false) {bytes : image.TcpReceiverState → Nat → Prop}
    (ready : ∀ {position r}, brings a packet → packet.kind = .TcpData header → input.privateState.rest.index = some i →
      stage_index.HostStageIndex.first_receiver i.index packet.flow = ok (some position, i.index) →
      (tcpRows input.privateState.rest.state.tcp_receivers).val[position.val]? = some r → ∃ size, bytes r size ∧
        header.sequence.val + packet.size_bytes.val ≤ size ∧
        TcpStream.ReceiverAdmitted size r.next_expected_sequence.val (TcpProof.heldOf r.out_of_order)) :
    ∃ flow, brings a packet ∧ packet.kind = .TcpData header ∧
      scalar.image_flow input.privateState.rest.net packet.flow = ok (.Ok flow) ∧
    ∃ (position : Usize) (r r' : image.TcpReceiverState) (id : event.PayloadId) (size : Nat), bytes r size ∧
      (tcpRows input.privateState.rest.state.tcp_receivers).val[position.val]? = some r ∧
      plan.rest.state.tcp_receivers =
        rerowed ((tcpRows input.privateState.rest.state.tcp_receivers).set position r') input.privateState.rest.state.tcp_receivers ∧
      TcpProof.Host.Reception r r' header.sequence.val packet.size_bytes.val size advance.val ∧
      id.val = a.target.val + input.privateState.rest.net.nodes.val.length *
        input.privateState.rest.state.next_payload_seq.val ∧
      plan.join.fresh = [id.val] ∧
      let answer := acknowledgment flow.dctcp packet header.sent_time_ns r' id
      let spec := TcpSpec.Dctcp.reply id.val r.ack_size_bytes.val r'.next_expected_sequence.val
        (TcpProof.Host.data packet header) packet.ecn_marked
      TcpProof.Host.replyOf answer = some spec.1 ∧ answer.ecn_marked = (flow.dctcp && spec.2) ∧
        (plan.join.echo = [id.val] ↔ flow.dctcp = true) ∧ timer = none ∧
      ∃ total next sourced : U64, total.val = input.privateState.rest.state.received_packets.val + 1 ∧
        next.val = input.privateState.rest.state.next_payload_seq.val + 1 ∧ sourced.val = input.privateState.rest.state.sourced_packets.val + 1 ∧
        plan = answers input a position r' answer flow.dctcp total next sourced := by
  cases does with
  | @takes flow _ position r r' _ nodes count total cursor id _ _ _ _ brought kind route index first receiver
      receives many minted counts attached =>
  cases receives with
  | sack row => rw [plain] at row; cases row
  | plain _ receives =>
  cases attached with
  | plain =>
  obtain ⟨size, whole, within, domain⟩ := ready brought kind index first receiver
  have reception := TcpProof.Host.received domain within receives
  have label := EventProof.from_node_sequence_refines a.target nodes input.privateState.rest.state.next_payload_seq
  dsimp only at label
  refine ⟨flow, brought, kind, route, position, r, r', id, size, whole, receiver, rfl, reception, ?_, rfl,
    ?_, rfl, ?_, rfl, count, cursor, total, counts.1, counts.2.2, counts.2.1, rfl⟩
  · split at label
    · obtain ⟨p, made, value⟩ := label
      have := same (made.symm.trans minted)
      rw [← Option.some.inj this, value, many]
    · exact absurd (same (label.symm.trans minted)) (by simp)
  · simp only [TcpProof.Host.replyOf, acknowledgment, TcpSpec.Dctcp.reply, TcpHost.reply, TcpProof.Host.data, reception.2.1]
  · cases flow.dctcp <;> simp [settles, acknowledgment]

end DispatchProof.HostArm
