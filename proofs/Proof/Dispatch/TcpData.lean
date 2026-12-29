import Proof.Dispatch.StageReceive
import Proof.Tcp.Arrival

/-! # TCP data at its receiver, on the shipped code

`host_tcp_data_arrival` merges the segment into the receiver, counts it and queues one
acknowledgment. The stages that wait for the flow count the segment, and those that are ready start after the
acknowledgment. `tcp_received` says what one successful call does to the run. DCTCP and
per-packet spraying may be on or off. -/

namespace DispatchProof.HostArm

open Aeneas Aeneas.Std Result RustTime DaysExecutor DispatchSpec EventProof FelProof.Live
open Model Completion SwitchArm

attribute [local simp] core.result.Result.Insts.CoreOpsTry.branch
  core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual

/-- The acknowledgment of a segment: the packet turned around, with the new frontier. -/
def acknowledgment (dctcp : Bool) (packet : image.PacketDescriptor) (sent : U64)
    (r : image.TcpReceiverState) (id : event.PayloadId) : image.PacketDescriptor :=
  { packet with
    id := id, size_bytes := r.ack_size_bytes, ecn_marked := dctcp && packet.ecn_marked
    kind := .TcpAck { acknowledgment := r.next_expected_sequence, acknowledged_bytes := packet.size_bytes
                      echoed_sent_time_ns := sent } }

private theorem one_more {node : event.NodeId} {n m : U64} (run : scalar.tcp.add node n 1#u64 = ok (.Ok m)) :
    m.val = n.val + 1 := by
  unfold scalar.tcp.add at run
  obtain ⟨o, sum, run⟩ := bound run
  have spec := U64.checked_add_bv_spec n 1#u64
  simp only [lift, ok.injEq] at sum
  rw [sum] at spec
  cases o with
  | none => simp [core.option.Option.ok_or] at run
  | some k =>
    simp only [core.option.Option.ok_or, ok.injEq, core.result.Result.Ok.injEq] at run
    subst run; exact spec.2.1

/-- A successful allocation takes the id of the cursor and moves the cursor by one. -/
private theorem allocated {node : event.NodeId} {nodes c c' : U64} {id : event.PayloadId}
    (run : scalar.tcp.allocate node nodes c = ok (.Ok id, c')) :
    event.PayloadId.from_node_sequence node nodes c = ok (some id) ∧ c'.val = c.val + 1 := by
  unfold scalar.tcp.allocate at run
  obtain ⟨o, alloc, run⟩ := bound run
  cases o with
  | none => simp [core.option.Option.ok_or] at run
  | some i =>
  simp only [core.option.Option.ok_or, bind_ok, core.result.Result.Insts.CoreOpsTry.branch, lift] at run
  have spec := U64.checked_add_bv_spec c 1#u64
  cases sum : U64.checked_add c 1#u64 with
  | none => rw [sum] at run; simp at run
  | some n =>
    rw [sum] at spec run
    simp only [bind_ok] at run
    cases same run
    exact ⟨alloc, spec.2.1⟩

/-- **A successful `reply`** takes the next id of the host and counts one packet in and one out. -/
theorem acknowledged {node : event.NodeId} {nodes : U64} {packet ack : image.PacketDescriptor} {sent : U64}
    {dctcp : Bool} {r : image.TcpReceiverState} {cursor received sourced cursor' received' sourced' : U64}
    (run : scalar.tcp.reply node nodes packet sent dctcp r cursor received sourced =
      ok (.Ok ack, cursor', received', sourced')) :
    ∃ id, event.PayloadId.from_node_sequence node nodes cursor = ok (some id) ∧
      ack = acknowledgment dctcp packet sent r id ∧ cursor'.val = cursor.val + 1 ∧
      received'.val = received.val + 1 ∧ sourced'.val = sourced.val + 1 := by
  unfold scalar.tcp.reply at run
  obtain ⟨⟨r0, c⟩, alloc, run⟩ := bound run
  cases r0 with
  | Err e => simp at run
  | Ok id =>
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, uncurry] at run
  obtain ⟨r1, first, run⟩ := bound run
  cases r1 with
  | Err e => simp at run
  | Ok m =>
  simp only [bind_ok] at run
  obtain ⟨r2, second, run⟩ := bound run
  cases r2 with
  | Err e => simp at run
  | Ok k =>
  simp only [bind_ok] at run
  cases same run
  obtain ⟨made, grown⟩ := allocated alloc
  exact ⟨id, made, rfl, grown, one_more first, one_more second⟩

/-- **What one TCP segment does to its host.** `r` is the receiver of the flow, `r'` the
    receiver after the segment, and `advance` the bytes that its frontier moved. The segment has
    ended in `w`, where the host is `s'` with the new counters of the stages. Then `send_reply` queues the
    acknowledgment, which leads to `x1`, and the stages that are ready start. -/
structure Receives (SPRAY dctcp : Bool) (x w x1 y : Rust) (node : image.NodeDescriptor) (a : Raw)
    (packet : image.PacketDescriptor) (header : image.TcpDataHeader) (blank mid children : Children)
    (s s' : image.HostState) (i : stage_index.HostStageSlot)
    (stages : stage_index.ProbedTable (Option image.CollectiveStage)) (index : stage_index.HostStageIndex)
    (causes : scalar.PendingCauses) (position : Usize) (r r' : image.TcpReceiverState) (advance : U64)
    (id : event.PayloadId) (count total cursor : U64) (echoed : Option U32) : Prop where
  slot : (indices x.hosts)[node.state_slot.val]? = some i
  first : stage_index.HostStageIndex.first_receiver i.index packet.flow = ok (some position, i.index)
  receiver : s.tcp_receivers.val[position.val]? = some r
  receives : scalar.tcp.receive node.id r header.sequence packet.size_bytes = ok (.Ok advance, r')
  minted : ∃ nodes : U64, nodes.val = x.image.nodes.val.length ∧
    event.PayloadId.from_node_sequence node.id nodes s.next_payload_seq = ok (some id)
  counts : count.val = s.received_packets.val + 1 ∧ total.val = s.sourced_packets.val + 1 ∧
    cursor.val = s.next_payload_seq.val + 1
  row : s' = { s with
      tcp_receivers := s.tcp_receivers.set position r', received_packets := count, sourced_packets := total
      next_payload_seq := cursor, tx_ready_pending := s.tx_ready_pending || s.in_service.isNone }
  tallies : scalar.record_inbound_progress (lentSenders s.generators) (lentStages s.stages) i.index packet.flow
    (.Segment header.sequence packet.size_bytes advance) node.id noCauses = ok (.Ok (), lentSenders s.generators, stages, index, causes)
  taken : Taken x w node.state_slot.val packet s { s' with stages := keptStages stages } (some { i with index := index })
  echo : scalar.host.TransitionState.echoed_choice SPRAY x packet.id = ok echoed
  sent : scalar.host.TransitionState.send_reply SPRAY w node a (acknowledgment dctcp packet header.sent_time_ns r' id)
    echoed (s.in_service.isNone && !s.tx_ready_pending) blank = ok (.Ok (), x1, mid)
  act : scalar.host.TransitionState.activate_causes SPRAY x1 node a causes mid = ok (.Ok (), y, children)
  wrote : Completion.Wrote [.arrived packet a.key .Delivered] x w

/-- A segment keeps the flow of its receiver and the size of its acknowledgments. -/
theorem received_fixed {node : event.NodeId} {r r' : image.TcpReceiverState} {start size advance : U64}
    (run : scalar.tcp.receive node r start size = ok (.Ok advance, r')) :
    r'.flow = r.flow ∧ r'.ack_size_bytes = r.ack_size_bytes := by
  unfold scalar.tcp.receive at run
  obtain ⟨r0, _, run⟩ := bound run
  cases r0 with
  | Err e => simp at run
  | Ok stop =>
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at run
  obtain ⟨r1, merge, run⟩ := bound run
  obtain ⟨_, _, run⟩ := bound run
  cases same run
  unfold scalar.tcp_receive_range at merge
  split at merge
  · cases same merge; exact ⟨rfl, rfl⟩
  split at merge
  · cases same merge; exact ⟨rfl, rfl⟩
  obtain ⟨_, _, merge⟩ := bound merge
  obtain ⟨_, _, merge⟩ := bound merge
  obtain ⟨_, _, merge⟩ := bound merge
  obtain ⟨_, _, merge⟩ := bound merge
  cases same merge; exact ⟨rfl, rfl⟩

/-- **What the host owes the run**: no sender changes, and each receiver keeps what is fixed. -/
theorem Receives.hears {SPRAY dctcp : Bool} {x w x1 y : Rust} {node : image.NodeDescriptor} {a : Raw}
    {packet : image.PacketDescriptor} {header : image.TcpDataHeader} {blank mid children : Children}
    {s s' : image.HostState} {i stages index causes} {position : Usize} {r r' : image.TcpReceiverState} {advance : U64}
    {id : event.PayloadId} {count total cursor : U64} {echoed : Option U32} (net : image.SimulationImage)
    (does : Receives SPRAY dctcp x w x1 y node a packet header blank mid children s s' i stages index causes position r r' advance id count total
      cursor echoed) : Reception net s s' := by
  obtain ⟨flow, size⟩ := received_fixed does.receives
  rw [does.row]
  refine ⟨rfl, rfl, fun all => all, ?_, rfl, ⟨rfl, fun _ => rfl⟩⟩
  have kept : (s.tcp_receivers.val.set position.val r').map (fun r => (r.flow, r.ack_size_bytes)) =
      s.tcp_receivers.val.map fun r => (r.flow, r.ack_size_bytes) := by
    obtain ⟨fits, at'⟩ := List.getElem?_eq_some_iff.mp does.receiver
    rw [List.map_set, flow, size, ← at', ← List.map_set, List.set_getElem_self]
  simp only [Receivers.fixed, receiversOf, List.cons.injEq, and_true]
  simpa using kept

/-- **`host_tcp_data_arrival` on the shipped code.** -/
theorem tcp_received {SPRAY DCTCP : Bool} {x y : Rust} {node : image.NodeDescriptor} {a : Raw}
    {packet : image.PacketDescriptor} {header : image.TcpDataHeader} {blank children : Children}
    (whole : x.local_node = none) (store : StoreProof.StoreInv StoreProof.payloadOf x.packets)
    (run : scalar.host.TransitionState.host_tcp_data_arrival SPRAY DCTCP x node a packet header blank =
      ok (.Ok (), y, children)) :
    ∃ w x1 mid s s' i stages index causes position r r' advance id count total cursor echoed,
      Receives SPRAY DCTCP x w x1 y node a packet header blank mid children s s' i stages index causes position r r' advance id count total cursor
        echoed := by
  unfold scalar.host.TransitionState.host_tcp_data_arrival at run
  obtain ⟨echoed, echo, run⟩ := bound run
  obtain ⟨conv, convert, run⟩ := bound run
  obtain ⟨nodes, many, run⟩ := bound run
  obtain ⟨causes, fresh, run⟩ := bound run
  obtain ⟨⟨r0, back⟩, borrow, run⟩ := bound run
  unfold scalar.TransitionState.host_parts_mut at borrow
  obtain ⟨r1, slot, borrow⟩ := bound borrow
  simp only [scalar.TransitionState.local_state_slot, scalar.state_slot, whole, lift, bind_ok] at slot
  obtain rfl := same slot
  dsimp only at borrow
  obtain ⟨⟨o, entry⟩, read, borrow⟩ := bound borrow
  cases o with
  | none => cases same borrow; simp at run
  | some p =>
  obtain ⟨s, i⟩ := p
  have E := entered read
  have at' : (UScalar.cast .Usize node.state_slot).val = node.state_slot.val := by simp
  simp only [stage_index.HostStageSlot.parts_mut, stage_index.ProbedTable.new, lift, bind_ok, uncurry,
    image.TcpReceivers.Insts.CoreOpsDerefDerefMutSliceTcpReceiverState.deref_mut] at borrow
  cases same borrow
  simp only [uncurry] at run
  obtain ⟨⟨o1, index1⟩, first, run⟩ := bound run
  have still : index1 = i.index := by
    unfold stage_index.HostStageIndex.first_receiver at first
    obtain ⟨_, _, first⟩ := bound first
    obtain ⟨_, note, first⟩ := bound first
    cases same note
    cases same first; rfl
  subst still
  cases o1 with
  | none => simp at run
  | some position =>
  obtain ⟨⟨r, putItem⟩, item, run⟩ := bound run
  unfold stage_index.ProbedTable.into_item at item
  obtain ⟨⟨r2, putBack⟩, taken', item⟩ := bound item
  cases same item
  unfold Slice.index_mut_usize at taken'
  obtain ⟨r2, look, taken'⟩ := bound taken'
  cases same taken'
  have item : s.tcp_receivers.val[position.val]? = some r := by
    unfold Slice.index_usize at look
    split at look
    · simp at look
    · rename_i found
      cases same look; exact found
  simp only [uncurry] at run
  obtain ⟨⟨r3, r'⟩, receives, run⟩ := bound run
  cases r3 with
  | Err e => simp at run
  | Ok advance =>
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, uncurry] at run
  obtain ⟨⟨r4, gens, stages, index2, causes'⟩, progress, onward⟩ := bound run
  clear run
  cases r4 with
  | Err e => simp at onward
  | Ok _ =>
  obtain rfl := no_causes fresh
  obtain ⟨rfl, -, -, -⟩ := noted (fixed := plannedOf) (fun _ _ => rfl) progress
  simp only [bind_ok, uncurry] at onward
  obtain ⟨⟨r5, cursor, count, total⟩, reply, onward⟩ := bound onward
  cases r5 with
  | Err e => simp at onward
  | Ok ack =>
  obtain ⟨id, minted, made, grown, received, sourced⟩ := acknowledged reply
  subst made
  simp only [bind_ok, uncurry] at onward
  obtain ⟨⟨ready, waiting⟩, claim, run⟩ := bound onward
  clear onward
  obtain ⟨rfl, rfl⟩ := claimed claim
  obtain ⟨⟨r6, x1⟩, ends, run⟩ := bound run
  cases r6 with
  | Err e => simp at run
  | Ok _ =>
  simp only [bind_ok, uncurry] at run
  obtain ⟨⟨r7, x2, kids⟩, answer, run⟩ := bound run
  cases r7 with
  | Err e => simp at run
  | Ok _ =>
  simp only [bind_ok, uncurry] at run
  exact ⟨x1, x2, kids, s, _, i, stages, index2, causes', position, r, r', advance, id, count, total, cursor, echoed,
    { slot := at' ▸ E.index
      first := first
      receiver := item
      receives := receives
      minted := ⟨nodes, Arrival.node_count convert many, minted⟩
      counts := ⟨received, sourced, grown⟩
      row := rfl
      tallies := progress
      taken := quiet (mark := some { i with index := index2 }) store (.inl rfl) (at' ▸ E.state)
        ⟨_, x.spray, x.mechanism_transitions, rfl⟩ (Prod.ext (at' ▸ E.indexed _ _) (E.formed _ _)) (at' ▸ E.stored _ _)
        (.of rfl rfl) ends
      echo := echo
      sent := answer
      act := run
      wrote := quiet_wrote store (.inl rfl) ⟨_, x.spray, x.mechanism_transitions, rfl⟩ ends }⟩

end DispatchProof.HostArm
