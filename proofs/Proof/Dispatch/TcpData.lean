import Proof.Dispatch.Inbound
import Proof.Tcp.Arrival

/-! # TCP data at its receiver, on the shipped code

`host_tcp_data_arrival` merges the segment into the receiver, counts it and queues one
acknowledgment. `tcp_received` says what one successful call does to the run, for a host
without stage records. DCTCP and per-packet spraying may be on or off. -/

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

private theorem counted {node : event.NodeId} {n m : U64} (run : scalar.tcp.add node n 1#u64 = ok (.Ok m)) :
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
  exact ⟨id, made, rfl, grown, counted first, counted second⟩

/-- **What one TCP segment does to its host.** `r` is the receiver of the flow, `r'` the
    receiver after the segment, and `advance` the bytes that its frontier moved. -/
structure Receives (dctcp : Bool) (x y : Rust) (node : image.NodeDescriptor) (a : Raw)
    (packet : image.PacketDescriptor) (header : image.TcpDataHeader) (blank children : Children)
    (s s' : image.HostState) (position : Usize) (r r' : image.TcpReceiverState) (advance : U64)
    (id : event.PayloadId) (count total cursor sent : U64) : Prop where
  host : (states x.hosts)[node.state_slot.val]? = some s
  first : ∃ i, (indices x.hosts)[node.state_slot.val]? = some i ∧
    stage_index.HostStageIndex.first_receiver i.index packet.flow = ok (some position, i.index)
  receiver : s.tcp_receivers.val[position.val]? = some r
  receives : scalar.tcp.receive node.id r header.sequence packet.size_bytes = ok (.Ok advance, r')
  minted : ∃ nodes : U64, nodes.val = x.image.nodes.val.length ∧
    event.PayloadId.from_node_sequence node.id nodes s.next_payload_seq = ok (some id)
  counts : count.val = s.received_packets.val + 1 ∧ total.val = s.sourced_packets.val + 1 ∧
    cursor.val = s.next_payload_seq.val + 1
  row : ∃ q, s' = { s with
      tcp_receivers := s.tcp_receivers.set position r', received_packets := count, sourced_packets := total
      next_payload_seq := cursor, tx_ready_pending := s.tx_ready_pending || s.in_service.isNone
      queue := q, next_origin_seq := sent } ∧
    q.contents = SourceTick.placed (fun p => StoreProof.storeView y.packets p.val)
      (acknowledgment dctcp packet header.sent_time_ns r' id) a.key.time_ns s.queue.contents
  hosts : states y.hosts = (states x.hosts).set node.state_slot.val s'
  indices : indices y.hosts = indices x.hosts
  switches : y.switch_states = x.switch_states ∧ y.switch_queue_bytes = x.switch_queue_bytes ∧
    y.switch_pfc_orders = x.switch_pfc_orders
  whole : y.local_node = none
  net : y.image = x.image
  ledger : y.tcp_sent_segments = x.tcp_sent_segments
  timers : y.superseded_timers = x.superseded_timers
  store : StoreProof.StoreInv StoreProof.payloadOf y.packets
  stock : ∃ m, StoreSpec.drop (SourceTick.entries x) packet.id.val false = .ok m ∧ m id.val = none ∧
    SourceTick.entries y = m.put id.val
      ⟨acknowledgment dctcp packet header.sent_time_ns r' id, some a.key.time_ns.val, ⟨0, false⟩⟩
  sends : if s.in_service.isNone && !s.tx_ready_pending then
      scalar.switch.ChildEmission.emit ⟨node.id, .TxReady, id, a.key.time_ns⟩ node.id s.next_origin_seq a blank =
        ok (.Ok (), sent, children)
    else sent = s.next_origin_seq ∧ children = blank

/-- **`host_tcp_data_arrival` on the shipped code.** `room` is the store's room for one more
    packet after the segment ends. It goes when the store proves it from the call. -/
theorem tcp_received {SPRAY DCTCP : Bool} {x y : Rust} {node : image.NodeDescriptor} {a : Raw}
    {packet : image.PacketDescriptor} {header : image.TcpDataHeader} {blank children : Children}
    (whole : x.local_node = none) (store : StoreProof.StoreInv StoreProof.payloadOf x.packets)
    (unstaged : ∀ s, (states x.hosts)[node.state_slot.val]? = some s → ∀ o ∈ s.stages.val, o = none)
    (room : ∀ {hs w}, scalar.host.TransitionState.deliver SPRAY { x with hosts := hs } node.id a packet .Delivered =
      ok (.Ok (), w) → StoreProof.storeRoom w.packets)
    (run : scalar.host.TransitionState.host_tcp_data_arrival SPRAY DCTCP x node a packet header blank =
      ok (.Ok (), y, children)) :
    ∃ s s' position r r' advance id count total cursor sent,
      Receives DCTCP x y node a packet header blank children s s' position r r' advance id count total cursor sent := by
  unfold scalar.host.TransitionState.host_tcp_data_arrival at run
  obtain ⟨echoed, _, run⟩ := bound run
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
  obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := no_stage (by exact unstaged s (at' ▸ E.state)) progress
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
  obtain ⟨rfl, rfl⟩ := no_cause fresh run
  have homed := rehomed E at'
  obtain ⟨settled, store1, dropped, _⟩ := HostReply.delivered (.inl rfl) (by exact store) ends
  have more := room ends
  have hosts1 := settled.hosts
  have rest1 : x1.image = x.image ∧ x1.local_node = none ∧ x1.tcp_sent_segments = x.tcp_sent_segments ∧
      x1.superseded_timers = x.superseded_timers ∧ (x1.switch_states = x.switch_states ∧
        x1.switch_queue_bytes = x.switch_queue_bytes ∧ x1.switch_pfc_orders = x.switch_pfc_orders) := by
    obtain ⟨_, ⟨_, _, _, _, _, rfl⟩, _, _, rfl⟩ := settled
    exact ⟨rfl, whole, rfl, rfl, rfl, rfl, rfl⟩
  obtain ⟨h, q, sent, w, host1, absent, store2, stock, order, settled2, ⟨hs2, rfl, index2, state2⟩, sends⟩ :=
    answered_at rest1.2.1 store1 (fun _ => more) answer
  have rest2 : w.image = x1.image ∧ w.local_node = x1.local_node ∧ w.tcp_sent_segments = x1.tcp_sent_segments ∧
      w.superseded_timers = x1.superseded_timers ∧ (w.switch_states = x1.switch_states ∧
        w.switch_queue_bytes = x1.switch_queue_bytes ∧ w.switch_pfc_orders = x1.switch_pfc_orders) := by
    obtain ⟨_, ⟨_, _, _, _, _, rfl⟩, _, _, rfl⟩ := settled2
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  obtain ⟨_, same0, index0, state0⟩ := homed { s with
    tcp_receivers := s.tcp_receivers.set position r', received_packets := count, sourced_packets := total
    next_payload_seq := cursor, tx_ready_pending := s.tx_ready_pending || s.in_service.isNone }
  have same0 := congrArg (·.hosts) same0
  dsimp only at same0
  subst same0
  have there : node.state_slot.val < (states x.hosts).length := (List.getElem?_eq_some_iff.mp (at' ▸ E.state)).1
  have hosts1' : states x1.hosts = _ := (congrArg states hosts1).trans state0
  have index1' : indices x1.hosts = _ := (congrArg indices hosts1).trans index0
  rw [hosts1', List.getElem?_set_self there] at host1
  obtain rfl := Option.some.inj host1
  exact ⟨s, _, position, r, r', advance, id, count, total, cursor, sent,
    { host := at' ▸ E.state
      first := ⟨i, at' ▸ E.index, first⟩
      receiver := item
      receives := receives
      minted := ⟨nodes, Arrival.node_count convert many, minted⟩
      counts := ⟨received, sourced, grown⟩
      row := ⟨q, rfl, order⟩
      hosts := by
        change states hs2 = _
        rw [state2, congrArg states settled2.hosts, hosts1', List.set_set]
      indices := by
        change indices hs2 = _
        rw [index2, congrArg indices settled2.hosts, index1']
      switches := ⟨rest2.2.2.2.2.1.trans rest1.2.2.2.2.1, rest2.2.2.2.2.2.1.trans rest1.2.2.2.2.2.1,
        rest2.2.2.2.2.2.2.trans rest1.2.2.2.2.2.2⟩
      whole := rest2.2.1.trans rest1.2.1
      net := rest2.1.trans rest1.1
      ledger := rest2.2.2.1.trans rest1.2.2.1
      timers := rest2.2.2.2.1.trans rest1.2.2.2.1
      store := store2
      stock := ⟨_, dropped, absent, stock⟩
      sends := sends }⟩

end DispatchProof.HostArm
