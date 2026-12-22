import Proof.Dispatch.TcpData
import Proof.Dispatch.Line
import Proof.Dispatch.HostCase
import Proof.Tcp.Dispatch

/-! # The protocol step of a TCP receiver

`acknowledges` is what a segment does to the host of its receiver, as a function of the
host's row and the packet that the run brings. `Receives.acknowledges` says that the shipped
handler takes this step. `acknowledges_refines` says that the step is the receiver of the TCP
specification: it merges the segment, and answers with one cumulative acknowledgment. -/

namespace DispatchProof.HostArm

open Aeneas Aeneas.Std Result RustTime DaysExecutor DispatchSpec EventProof FelProof.Live
open Model Completion SwitchArm

variable {sentBits : SentBits}

/-- The packets that wake an idle transmitter. -/
def rouses (idle : Bool) (node : event.NodeId) (id : event.PayloadId) (now : U64) : List scalar.ChildEmission :=
  if idle then [⟨node, .TxReady, id, now⟩] else []

/-- **What a TCP segment does to its host.** `brings` is the packet of the event, fixed by the
    run. The first receiver of the flow takes the segment, and one acknowledgment joins the
    queue. Under DCTCP it echoes the segment's CE bit. No timer is released. -/
inductive Acknowledges (brings : Raw → image.PacketDescriptor → Prop) (input : RoleState (family (Role Kept)) .host)
    (a : Raw) : Plan Kept → Option ArmedTimer → Prop
  | takes {packet : image.PacketDescriptor} {header : image.TcpDataHeader} {flow : image.FlowDescriptor}
      {i : stage_index.HostStageSlot} {position : Usize} {r r' : image.TcpReceiverState} {advance : U64}
      {nodes count total cursor : U64} {id : event.PayloadId}
      (brought : brings a packet) (kind : packet.kind = .TcpData header)
      (route : scalar.image_flow input.privateState.rest.net packet.flow = ok (.Ok flow))
      (index : input.privateState.rest.index = some i)
      (first : stage_index.HostStageIndex.first_receiver i.index packet.flow = ok (some position, i.index))
      (receiver : input.privateState.rest.state.tcp_receivers.val[position.val]? = some r)
      (receives : scalar.tcp.receive a.target r header.sequence packet.size_bytes = ok (.Ok advance, r'))
      (many : nodes.val = input.privateState.rest.net.nodes.val.length)
      (minted : event.PayloadId.from_node_sequence a.target nodes input.privateState.rest.state.next_payload_seq =
        ok (some id))
      (counts : count.val = input.privateState.rest.state.received_packets.val + 1 ∧
        total.val = input.privateState.rest.state.sourced_packets.val + 1 ∧
        cursor.val = input.privateState.rest.state.next_payload_seq.val + 1) :
      Acknowledges brings input a
        (let l := line a.key.time_ns (input.serviceQueue, input.privateState.waiting)
            [acknowledgment false packet header.sent_time_ns r' id]
         let idle := input.committedService.isEmpty && !input.privateState.wake
         { rest := { input.privateState.rest with state := { input.privateState.rest.state with
              tcp_receivers := input.privateState.rest.state.tcp_receivers.set position r'
              received_packets := count, sourced_packets := total, next_payload_seq := cursor } }
           wake := input.privateState.wake || input.committedService.isEmpty
           waiting := l.2
           join := ⟨false, [id.val], [], if flow.dctcp then [id.val] else [], l.1⟩
           ops := rouses idle a.target id a.key.time_ns }) none

/-- The CE bit of a packet does not change its place, nor what the queue shows. -/
theorem enter_unmarked {time : U64} {l : List Nat × List Seen} {p : image.PacketDescriptor} {b : Bool} :
    enter time l { p with ecn_marked := b } = enter time l p := rfl

/-- **The step is the shipped handler's**, in the form that `answering` asks for. `bare`: no HPCC
    record waits for the new id, because the ids of the run are fresh. -/
theorem acknowledges_of {x y : Rust} {node : image.NodeDescriptor} {a : Raw}
    {packet : image.PacketDescriptor} {header : image.TcpDataHeader} {blank children : Children}
    {s s' : image.HostState} {position : Usize} {r r' : image.TcpReceiverState} {advance : U64}
    {id : event.PayloadId} {count total cursor sent : U64} {flow : image.FlowDescriptor}
    {brings : Raw → image.PacketDescriptor → Prop}
    (does : Receives flow.dctcp x y node a packet header blank children s s' position r r' advance id count total cursor sent)
    (owner : node.id = a.target) (brought : brings a packet) (kind : packet.kind = .TcpData header)
    (route : scalar.image_flow x.image packet.flow = ok (.Ok flow))
    (bare : recordIn (recordsOf s.pfc) id.val = none) :
    let R := row sentBits (indices x.hosts) x.tcp_sent_segments x.image node.state_slot.val s
    let N := row sentBits (indices x.hosts) x.tcp_sent_segments x.image node.state_slot.val s'
    let l := line a.key.time_ns (R.queue, R.queue.map fun p => ((hostStorage sentBits).table x p).map Resident.seen)
      [acknowledgment flow.dctcp packet header.sent_time_ns r' id]
    Acknowledges brings (decode (R := Role Kept) (k := .host) ((hostStorage sentBits).table x) R) a
      { rest := N.rest, wake := N.wake, waiting := l.2
        join := ⟨false, [id.val], [], if flow.dctcp then [id.val] else [], l.1⟩
        ops := rouses (s.in_service.isNone && !s.tx_ready_pending) node.id id a.key.time_ns } none := by
  intro R N l
  obtain ⟨i, index, first⟩ := does.first
  obtain ⟨nodes, many, minted⟩ := does.minted
  obtain ⟨q, rfl, order⟩ := does.row
  have step := Acknowledges.takes (brings := brings)
    (input := decode (R := Role Kept) (k := .host) ((hostStorage sentBits).table x) R) (a := a)
    brought kind route index first does.receiver (owner ▸ does.receives) many (owner ▸ minted) does.counts
  have shows : shown (q.contents.map (·.val)) (recordsOf s.pfc) = shown (s.queue.contents.map (·.val)) (recordsOf s.pfc) := by
    funext p
    have mem : p ∈ q.contents.map (·.val) ↔ p = id.val ∨ p ∈ s.queue.contents.map (·.val) := by
      rw [order, ((TcpSend.placed_perm _ _ _ _).map (·.val)).mem_iff, List.map_cons, List.mem_cons]; rfl
    unfold shown
    by_cases eq : p = id.val
    · subst eq; rw [bare]; simp
    · simp only [mem, eq, false_or]
  have idle : ((s.in_service.map (·.val)).toList.isEmpty) = s.in_service.isNone := by cases s.in_service <;> rfl
  have rest : N.rest = { R.rest with state := { R.rest.state with
      tcp_receivers := R.rest.state.tcp_receivers.set position r', received_packets := count
      sourced_packets := total, next_payload_seq := cursor } } := by
    change Kept.mk _ _ _ _ _ = Kept.mk _ _ _ _ _
    congr 1
  have wake : N.wake = (R.wake || (s.in_service.map (·.val)).toList.isEmpty) := by rw [idle]; rfl
  rw [rest, wake, owner, ← idle]
  exact step

/-- **The step is the receiver of the TCP specification.** The segment is merged into the
    receiver's bytes, and the answer is the cumulative acknowledgment of the specification, with
    its CE echo under DCTCP. The premises are about the receiver before the call and the segment:
    its bytes are inside the transfer, and the receiver is in the validator's domain. The step
    keeps that domain (`Reception`). -/
theorem Acknowledges.refines {brings : Raw → image.PacketDescriptor → Prop}
    {input : RoleState (family (Role Kept)) .host} {a : Raw} {plan : Plan Kept} {timer : Option ArmedTimer}
    (does : Acknowledges brings input a plan timer) {size : U64}
    (within : ∀ packet header, brings a packet → packet.kind = .TcpData header →
      header.sequence.val + packet.size_bytes.val ≤ size.val)
    (admitted : ∀ r ∈ input.privateState.rest.state.tcp_receivers.val,
      TcpStream.ReceiverAdmitted size.val r.next_expected_sequence.val (TcpProof.heldOf r.out_of_order) ∧
        r.out_of_order.val.length < Usize.max) :
    ∃ packet header flow, brings a packet ∧ packet.kind = .TcpData header ∧
      scalar.image_flow input.privateState.rest.net packet.flow = ok (.Ok flow) ∧
    ∃ (position : Usize) (r r' : image.TcpReceiverState) (advance : U64) (id : event.PayloadId),
      input.privateState.rest.state.tcp_receivers.val[position.val]? = some r ∧
      plan.rest.state.tcp_receivers = input.privateState.rest.state.tcp_receivers.set position r' ∧
      TcpProof.Host.Reception r r' header.sequence.val packet.size_bytes.val size.val advance.val ∧
      id.val = a.target.val + input.privateState.rest.net.nodes.val.length *
        input.privateState.rest.state.next_payload_seq.val ∧
      plan.join.fresh = [id.val] ∧
      let answer := acknowledgment flow.dctcp packet header.sent_time_ns r' id
      let spec := TcpSpec.Dctcp.reply id.val r.ack_size_bytes.val r'.next_expected_sequence.val
        (TcpProof.Host.data packet header) packet.ecn_marked
      TcpProof.Host.replyOf answer = some spec.1 ∧ answer.ecn_marked = (flow.dctcp && spec.2) ∧
        (plan.join.echo = [id.val] ↔ flow.dctcp = true) ∧ timer = none := by
  cases does with
  | @takes packet header flow i position r r' advance nodes count total cursor id brought kind route index first receiver
      receives many minted counts =>
  obtain ⟨domain, small⟩ := admitted r (List.mem_of_getElem? receiver)
  obtain ⟨n, r2, run, reception⟩ := TcpProof.Host.receive a.target r header.sequence packet.size_bytes size domain
    (within packet header brought kind) small
  have eq := same (receives.symm.trans run)
  simp only [Prod.mk.injEq, core.result.Result.Ok.injEq] at eq
  obtain ⟨rfl, rfl⟩ := eq
  have label := EventProof.from_node_sequence_refines a.target nodes input.privateState.rest.state.next_payload_seq
  dsimp only at label
  refine ⟨packet, header, flow, brought, kind, route, position, r, r', advance, id, receiver, rfl, reception, ?_, rfl,
    ?_, rfl, ?_, rfl⟩
  · split at label
    · obtain ⟨p, made, value⟩ := label
      have := same (made.symm.trans minted)
      rw [← Option.some.inj this, value, many]
    · exact absurd (same (label.symm.trans minted)) (by simp)
  · simp only [TcpProof.Host.replyOf, acknowledgment, TcpSpec.Dctcp.reply, TcpHost.reply, TcpProof.Host.data, reception.2.1]
  · cases flow.dctcp <;> simp

end DispatchProof.HostArm
