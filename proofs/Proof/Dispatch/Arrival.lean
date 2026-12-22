import Proof.Dispatch.SourceStore
import Proof.PacketStore.Sequence

/-! # A packet leaves its source, on the shipped code

`TransitionState::host_packet_arrival` (`executor/src/scalar/host.rs`) has
three cases (`arrived`): a packet no source here generates, a TCP sender's first
segment, and a constant-rate source. This file covers the first and the last on
runs without spraying, and the first step of the TCP case. -/

namespace DispatchProof.Arrival

open Aeneas Aeneas.Std Result RustTime
open Completion SourceTick

/-- The next arrival of a constant-rate source, for its next packet. -/
def arriving (node : event.NodeId) (n : Option (image.PacketDescriptor × U64)) :
    Option scalar.ChildEmission :=
  n.map fun p => { target := node, kind := .PacketArrival, payload := p.1.id, time_ns := p.2 }

theorem mapped (node : event.NodeId) (n : Option (image.PacketDescriptor × U64)) :
    core.option.Option.map
      scalar.host.TransitionState.constant_departure.closure.Insts.CoreOpsFunctionFnOnceTuplePairPacketDescriptorU64ChildEmission
      n node = ok (arriving node n) := by
  rcases n with _ | ⟨packet, time⟩ <;> simp [arriving, core.option.Option.map,
    scalar.host.TransitionState.constant_departure.closure.Insts.CoreOpsFunctionFnOnceTuplePairPacketDescriptorU64ChildEmission,
    scalar.host.TransitionState.constant_departure.closure.Insts.CoreOpsFunctionFnOnceTuplePairPacketDescriptorU64ChildEmission.call_once]

/-- One more sourced packet, when the counter has room. -/
theorem counted {s v : U64} {e : scalar.ExecutionError}
    (run : core.option.Option.ok_or (U64.checked_add s 1#u64) e = ok (.Ok v)) :
    v.val = s.val + 1 := by
  have spec := U64.checked_add_bv_spec s 1#u64
  cases sum : U64.checked_add s 1#u64 with
  | none => rw [sum] at run; simp [core.option.Option.ok_or] at run
  | some w =>
    rw [sum] at run spec
    simp only [core.option.Option.ok_or, ok.injEq, core.result.Result.Ok.injEq] at run
    subst run
    exact spec.2.1

/-- The LPs of the image, as the engine counts them for its packet ids. -/
theorem node_count {nodes : alloc.vec.Vec image.NodeDescriptor}
    {r : core.result.Result U64 RustTime.core.num.error.TryFromIntError} {count : U64}
    (convert : U64.Insts.CoreConvertTryFromUsizeTryFromIntError.try_from (alloc.vec.Vec.len nodes) = ok r)
    (read : lift (core.result.Result.unwrap_or r core.num.U64.MAX) = ok count) :
    count.val = nodes.val.length := by
  simp only [U64.Insts.CoreConvertTryFromUsizeTryFromIntError.try_from, lift, bind_ok] at convert
  cases same convert
  simp only [lift, core.result.Result.unwrap_or, ok.injEq] at read
  rw [← read]
  simp

/-- The next packet of a constant-rate source. -/
def Next (node : event.NodeId) (count : U64) (packet : image.PacketDescriptor) (before after : U64) :
    Option (image.PacketDescriptor × U64) → Prop
  | none => after = before
  | some (d, _) => after.val = before.val + 1 ∧
      event.PayloadId.from_node_sequence node count before = ok (some d.id) ∧
      d.flow = packet.flow ∧ d.kind = .Data ∧ d.ecn_marked = false

/-- The end of `source::constant`: the next packet gets the next id of its host. -/
private theorem issued {node : event.NodeId} {count seq seq' : U64} {packet : image.PacketDescriptor}
    {time : U64} {failed g' : image.FlowGeneratorState} {some' : event.PayloadId → image.FlowGeneratorState}
    {next : Option (image.PacketDescriptor × U64)} {size : U64} {g : image.FlowGeneratorState}
    (due : g.next_emission.status = .Scheduled)
    (run : (do
      let o3 ← scalar.allocate_payload_id node count seq
      let r3 ← core.option.Option.ok_or o3 (scalar.ExecutionError.PayloadSequenceOverflow node)
      let cf3 ← core.result.Result.Insts.CoreOpsTry.branch r3
      match cf3 with
      | core.ops.control_flow.ControlFlow.Continue val3 =>
        let o4 ← lift (U64.checked_add seq 1#u64)
        let r4 ← core.option.Option.ok_or o4 (scalar.ExecutionError.PayloadSequenceOverflow node)
        let cf4 ← core.result.Result.Insts.CoreOpsTry.branch r4
        match cf4 with
        | core.ops.control_flow.ControlFlow.Continue val4 =>
          ok (core.result.Result.Ok (some ({ packet with
            id := val3, size_bytes := size, ecn_marked := false, kind := image.PacketKind.Data }, time)),
            some' val3, val4)
        | core.ops.control_flow.ControlFlow.Break residual =>
          let r5 ← core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
            (Option (image.PacketDescriptor × Std.U64)) (core.convert.FromSame scalar.ExecutionError) residual
          ok (r5, failed, seq)
      | core.ops.control_flow.ControlFlow.Break residual =>
        let r4 ← core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
          (Option (image.PacketDescriptor × Std.U64)) (core.convert.FromSame scalar.ExecutionError) residual
        ok (r4, failed, seq)) = ok (.Ok next, g', seq'))
    (flow : ∀ id, (some' id).flow = g.flow) :
    Next node count packet seq seq' next ∧ g'.flow = g.flow ∧ g.next_emission.status = .Scheduled := by
  obtain ⟨o, issue, run⟩ := bound run
  cases o with
  | none => simp [core.option.Option.ok_or, core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at run
  | some id =>
  simp only [core.option.Option.ok_or, core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at run
  obtain ⟨o, more, run⟩ := bound run
  have spec := U64.checked_add_bv_spec seq 1#u64
  simp only [lift, ok.injEq] at more
  rw [more] at spec
  cases o with
  | none => simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at run
  | some seq2 =>
  simp only [bind_ok] at run
  cases same run
  exact ⟨⟨spec.2.1, issue, rfl, rfl, rfl⟩, flow _, due⟩

/-- **What one successful `source::constant` does**, whatever the generator's state
    was: it names the parent's packet, and it makes at most one packet, with the next
    id of its host. -/
theorem minted {node : event.NodeId} {count stop seq seq' : U64} {parent : event.Event}
    {packet : image.PacketDescriptor} {g g' : image.FlowGeneratorState}
    {next : Option (image.PacketDescriptor × U64)}
    (run : scalar.source.constant node count stop parent packet g seq = ok (.Ok next, g', seq')) :
    Next node count packet seq seq' next ∧ g'.flow = g.flow ∧ g.next_emission.status = .Scheduled := by
  unfold scalar.source.constant at run
  rw [SourceProof.ne_status, bind_ok] at run
  split at run
  · cases same run
  rename_i due
  have due : g.next_emission.status = .Scheduled := by
    revert due; cases g.next_emission.status <;> simp [SourceProof.status]
  split at run
  · cases same run
  obtain ⟨_, _, run⟩ := bound run
  split at run
  · cases same run
  obtain ⟨_, _, run⟩ := bound run
  obtain ⟨r, _, run⟩ := bound run
  cases r with
  | Err e => simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at run
  | Ok packets =>
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at run
  obtain ⟨_, _, run⟩ := bound run
  obtain ⟨r, _, run⟩ := bound run
  cases r with
  | Err e => simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at run
  | Ok bytes =>
  simp only [bind_ok] at run
  split at run <;> try (exfalso; revert run; simp; done)
  split at run
  · split at run
    · obtain ⟨_, _, run⟩ := bound run
      obtain ⟨r, _, run⟩ := bound run
      cases r with
      | Err e => simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at run
      | Ok time =>
      simp only [bind_ok] at run
      split at run
      · exact issued due run fun _ => rfl
      · cases same run; exact ⟨rfl, rfl, due⟩
    · cases same run; exact ⟨rfl, rfl, due⟩
  · obtain ⟨_, _, run⟩ := bound run
    obtain ⟨r, _, run⟩ := bound run
    cases r with
    | Err e => simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at run
    | Ok time =>
    simp only [bind_ok] at run
    obtain ⟨_, _, run⟩ := bound run
    obtain ⟨candidate, _, run⟩ := bound run
    cases candidate with
    | none => cases same run; exact ⟨rfl, rfl, due⟩
    | some next' =>
    dsimp only at run
    split at run
    · exact issued due run fun _ => rfl
    · cases same run; exact ⟨rfl, rfl, due⟩

/-- **A constant-rate source's packet leaves its host.** One host changes: its
    generator as `source::constant` says, its port as `Departs` says, and its
    count of sourced packets by one. The next packet's arrival is sent before
    the transmitter's `TxReady`. -/
theorem constant_departed {x y : Rust} {node : image.NodeDescriptor} {parent : event.Event}
    {packet : image.PacketDescriptor} {position : Usize} {before out : Children}
    {next : Option (image.PacketDescriptor × U64)} {t : scalar.HostTables} {look : Look}
    (whole : x.local_node = none) (table : tableOf x.hosts = some t) (owner : node.id = parent.target)
    (reads : SourceProof.Reads x.packets look)
    (run : scalar.host.TransitionState.constant_departure x node parent packet position before =
      ok (.Ok next, y, out)) :
    ∃ h h' g g' count seq sourced port,
      t.states.val[node.state_slot.val]? = some h ∧ h.generators.val[position.val]? = some g ∧
      count.val = x.image.nodes.val.length ∧
      scalar.source.constant node.id count x.image.stop_time_ns parent packet g
        h.next_payload_seq = ok (.Ok next, g', seq) ∧
      sourced.val = h.sourced_packets.val + 1 ∧
      Departs look parent packet true (arriving node.id next) (view h g x.packets).port port
        before out ∧
      Stored h h' position { generator := g', next_payload_seq := seq, sourced_packets := sourced
                             pfc := h.pfc, selective := h.roce_selective, port := port } ∧
      Rehosted x y t node.state_slot.val h' := by
  unfold scalar.host.TransitionState.constant_departure at run
  obtain ⟨r0, convert, run⟩ := bound run
  obtain ⟨count, read, run⟩ := bound run
  obtain ⟨⟨r1, back⟩, source, run⟩ := bound run
  dsimp only at run
  cases r1 with
  | Err e => cases same run
  | Ok v =>
  obtain ⟨h, g, hostAt, generatorAt, rfl, put⟩ := viewed whole table source
  obtain ⟨⟨r2, g', seq⟩, ticked, run⟩ := bound run
  cases r2 with
  | Err e =>
    simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at run
  | Ok val =>
  simp only [uncurry, core.result.Result.Insts.CoreOpsTry.branch, bind_ok, lift] at run
  obtain ⟨r3, count', run⟩ := bound run
  cases r3 with
  | Err e =>
    simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at run
  | Ok sourced =>
  simp only [mapped, bind_ok] at run
  obtain ⟨⟨r4, port, all⟩, leave, run⟩ := bound run
  cases r4 with
  | Err e =>
    simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at run
  | Ok u =>
  simp only [uncurry, bind_ok] at run
  have went := departs (look := look) owner reads leave
  have joined : { port with packets := (view h g x.packets).port.packets
                            in_service := (view h g x.packets).port.in_service } = port := by
    rw [← went.packets, ← went.busy]
  rw [joined] at run
  cases same run
  obtain ⟨h', stored, moved⟩ := put
    { generator := g', next_payload_seq := seq, sourced_packets := sourced, pfc := h.pfc
      selective := h.roce_selective, port := port }
  exact ⟨h, h', g, g', count, seq, sourced, port, hostAt, generatorAt, node_count convert read, ticked, counted count', went,
    stored, moved⟩

/-- A host's transmit port. -/
def portOf (h : image.HostState) (packets : packet_store.PacketStore scalar.ResidentPacket) :
    scalar.HostPort :=
  { queue := h.queue, packets := packets, in_service := h.in_service
    tx_ready_pending := h.tx_ready_pending, next_origin_seq := h.next_origin_seq }

/-- The host after a port and a count of sourced packets are written back. -/
def Ported (h : image.HostState) (port : scalar.HostPort) (sourced : U64) : image.HostState :=
  { h with queue := port.queue, tx_ready_pending := port.tx_ready_pending
           next_origin_seq := port.next_origin_seq, sourced_packets := sourced }

/-- `port_mut` reads one host's port and count, and the write-back changes that host only. -/
theorem port_viewed {x : Rust} {node : image.NodeDescriptor} {p : scalar.HostPort × U64}
    {t : scalar.HostTables}
    {back : core.result.Result (scalar.HostPort × U64) scalar.ExecutionError → Rust}
    (whole : x.local_node = none) (table : tableOf x.hosts = some t)
    (run : scalar.TransitionState.port_mut x node = ok (.Ok p, back)) :
    ∃ h, t.states.val[node.state_slot.val]? = some h ∧
      p = (portOf h x.packets, h.sourced_packets) ∧
      ∀ port sourced, Rehosted x (back (.Ok (port, sourced))) t node.state_slot.val
        (Ported h port sourced) := by
  unfold scalar.TransitionState.port_mut at run
  obtain ⟨r, slot, run⟩ := bound run
  simp only [scalar.TransitionState.local_state_slot, scalar.state_slot, whole, lift, bind_ok] at slot
  obtain rfl := same slot
  dsimp only at run
  obtain ⟨⟨o, entry⟩, read, run⟩ := bound run
  unfold scalar.HostStore.entry_mut at read
  rw [table] at read
  dsimp only at read
  split at read
  case isFalse => cases same read; simp at run
  split at read
  case isFalse => cases same read; simp at run
  obtain ⟨⟨h, putHost⟩, host, read⟩ := bound read
  obtain ⟨⟨i, putIndex⟩, index, read⟩ := bound read
  cases same read
  cases same run
  obtain ⟨hostAt, hostPut⟩ := SwitchArm.taken host
  obtain ⟨indexAt, indexPut⟩ := SwitchArm.taken index
  have at' : (UScalar.cast .Usize node.state_slot).val = node.state_slot.val := by simp
  rw [at'] at hostAt hostPut
  refine ⟨h, hostAt, rfl, fun port sourced => ?_⟩
  have indices : putIndex i = t.indices := by
    apply alloc.vec.Vec.ext
    rw [indexPut]
    obtain ⟨fits, eq⟩ := List.getElem?_eq_some_iff.mp indexAt
    rw [← eq, List.set_getElem_self]
  refine ⟨putHost _, ?_, hostPut _⟩
  simp only [indices, Ported]

/-- **A packet that no source here generates leaves its host.** The host counts
    it, and the port is as `Departs` says, with no further arrival. -/
theorem preloaded_departed {x y : Rust} {node : image.NodeDescriptor} {parent : event.Event}
    {packet : image.PacketDescriptor} {before out : Children} {t : scalar.HostTables} {look : Look}
    (whole : x.local_node = none) (table : tableOf x.hosts = some t) (owner : node.id = parent.target)
    (reads : SourceProof.Reads x.packets look)
    (run : scalar.host.TransitionState.preloaded_departure x node parent packet before =
      ok (.Ok (), y, out)) :
    ∃ h port sourced, t.states.val[node.state_slot.val]? = some h ∧
      sourced.val = h.sourced_packets.val + 1 ∧
      Departs look parent packet true none (portOf h x.packets) port before out ∧
      Rehosted x y t node.state_slot.val (Ported h port sourced) := by
  unfold scalar.host.TransitionState.preloaded_departure at run
  obtain ⟨⟨r1, back⟩, source, run⟩ := bound run
  dsimp only at run
  cases r1 with
  | Err e => cases same run
  | Ok p =>
  obtain ⟨h, hostAt, rfl, put⟩ := port_viewed whole table source
  simp only [uncurry, bind_ok, lift] at run
  obtain ⟨r2, count', run⟩ := bound run
  cases r2 with
  | Err e =>
    simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at run
  | Ok sourced =>
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at run
  obtain ⟨⟨r3, port, all⟩, leave, run⟩ := bound run
  cases same run
  have went := departs (look := look) owner reads leave
  have joined : { port with packets := (portOf h x.packets).packets
                            in_service := (portOf h x.packets).in_service } = port := by
    rw [← went.packets, ← went.busy]
  rw [joined]
  exact ⟨h, port, sourced, hostAt, counted count', went, put port sourced⟩

/-- A packet's descriptor is read, and the packet takes its source time. -/
theorem stamped {x y : Rust} {payload : event.PayloadId} {time : U64} {packet : image.PacketDescriptor}
    (inv : Inv x.packets)
    (run : scalar.TransitionState.source_packet x payload time = ok (.Ok packet, y)) :
    ∃ e, entries x payload.val = some e ∧ e.descriptor = packet ∧ Restored x y ∧ Inv y.packets ∧
      StoreProof.storeSize y.packets = StoreProof.storeSize x.packets ∧
      entries y = (entries x).put payload.val { e with sourceTime := some time.val } := by
  unfold scalar.TransitionState.source_packet at run
  obtain ⟨⟨o, back⟩, read, run⟩ := bound run
  have set : scalar.TransitionState.set_source_time x payload time = ok (.Ok (), y) := by
    unfold scalar.TransitionState.set_source_time
    rw [read, bind_ok]
    cases o with
    | none => cases same run
    | some r => cases same run; rfl
  obtain ⟨e, at', moved, inv', after⟩ := dated inv set
  refine ⟨e, at', ?_, moved, inv', ?_, after⟩
  rotate_left
  · cases o with
    | none => cases same run
    | some r =>
      cases same run
      have here := (Prod.mk.inj (same (read.symm.trans (StoreProof.packet_store_ops.get_mut x.packets payload inv).choose_spec.1))).1
      have here : StoreProof.storeView x.packets payload.val = some r := here.symm
      have named : r.descriptor.id = payload :=
        UScalar.eq_of_val_eq (StoreProof.packet_store_ops.keys _ inv _ _ here)
      exact StoreProof.shipped_sized.get_mut _ _ inv _ _ read _
        named (by rw [here]; simp)
  obtain ⟨back', read', _, _⟩ := StoreProof.packet_store_ops.get_mut x.packets payload inv
  change packet_store.PacketStore.get_mut _ _ x.packets payload = _ at read'
  rw [read] at read'
  obtain ⟨found, _⟩ := Prod.mk.inj (same read')
  cases o with
  | none => cases same run
  | some r =>
    cases same run
    have here : StoreProof.storeView x.packets payload.val = some r := found.symm
    have view : entries x payload.val = some (StoreProof.entryOf r) := by
      show (StoreProof.storeView x.packets payload.val).map StoreProof.entryOf = _
      rw [here]; rfl
    rw [view] at at'
    cases at'; rfl

/-- The host's index says which generator of the flow is the first here, if any. -/
def Looks (t : scalar.HostTables) (slot : Nat) (flow : event.FlowId) (found : Option Usize) : Prop :=
  ∃ i, t.indices.val[slot]? = some i ∧
    stage_index.HostStageIndex.first_generator i.index flow = ok (found, i.index)

/-- `source_position` finds the flow's first generator on this host and changes nothing. -/
theorem positioned {x y : Rust} {node : image.NodeDescriptor} {flow : event.FlowId}
    {found : Option Usize} {t : scalar.HostTables}
    (whole : x.local_node = none) (table : tableOf x.hosts = some t)
    (run : scalar.TransitionState.source_position x node flow = ok (.Ok found, y)) :
    y = x ∧ Looks t node.state_slot.val flow found := by
  unfold scalar.TransitionState.source_position at run
  obtain ⟨r, slot, run⟩ := bound run
  simp only [scalar.TransitionState.local_state_slot, scalar.state_slot, whole, lift, bind_ok] at slot
  obtain rfl := same slot
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at run
  obtain ⟨⟨o, entry⟩, read, run⟩ := bound run
  unfold scalar.HostStore.entry_mut at read
  rw [table] at read
  dsimp only at read
  split at read
  case isFalse => cases same read; simp at run
  split at read
  case isFalse => cases same read; simp at run
  obtain ⟨⟨h, putHost⟩, host, read⟩ := bound read
  obtain ⟨⟨i, putIndex⟩, index, read⟩ := bound read
  cases same read
  simp only [stage_index.HostStageSlot.parts_mut, bind_ok, uncurry] at run
  obtain ⟨⟨o1, index'⟩, first, run⟩ := bound run
  have still : index' = i.index := by
    unfold stage_index.HostStageIndex.first_generator at first
    obtain ⟨_, _, first⟩ := bound first
    obtain ⟨_, note, first⟩ := bound first
    cases same note
    cases same first; rfl
  subst still
  cases same run
  obtain ⟨hostAt, hostPut⟩ := SwitchArm.taken host
  obtain ⟨indexAt, indexPut⟩ := SwitchArm.taken index
  have at' : (UScalar.cast .Usize node.state_slot).val = node.state_slot.val := by simp
  rw [at'] at hostAt hostPut indexAt indexPut
  refine ⟨?_, i, indexAt, first⟩
  have indices : putIndex i = t.indices := by
    apply alloc.vec.Vec.ext
    rw [indexPut]
    obtain ⟨fits, eq⟩ := List.getElem?_eq_some_iff.mp indexAt
    rw [← eq, List.set_getElem_self]
  have states : putHost h = t.states := by
    apply alloc.vec.Vec.ext
    rw [hostPut]
    obtain ⟨fits, eq⟩ := List.getElem?_eq_some_iff.mp hostAt
    rw [← eq, List.set_getElem_self]
  simp only [indices, states]
  cases x; cases t; simp_all

/-- The injection of the packet `packet`, in a run with spraying. -/
def Injection (SPRAY : Bool) (w z : Rust) (packet : image.PacketDescriptor) (now : U64) : Prop :=
  if SPRAY then scalar.TransitionState.spray_commit_injection w packet.flow packet.id now = ok (.Ok (), z) else z = w

/-- **The store part of a packet that no source here generates**: after the host's part,
    the packet gets its path, and only observation fields change. -/
theorem preloaded_stored {SPRAY : Bool} {x y : Rust} {node : image.NodeDescriptor} {parent : event.Event}
    {packet : image.PacketDescriptor} {before out : Children} (data : image.PacketKind.is_data packet.kind = ok true)
    (run : scalar.host.TransitionState.host_preloaded_packet_arrival SPRAY x node parent packet
      before = ok (.Ok (), y, out)) :
    ∃ w z, scalar.host.TransitionState.preloaded_departure x node parent packet before =
        ok (.Ok (), w, out) ∧ Injection SPRAY w z packet parent.key.time_ns ∧ Recorded z y := by
  unfold scalar.host.TransitionState.host_preloaded_packet_arrival at run
  obtain ⟨⟨r, w, all⟩, leave, run⟩ := bound run
  cases r with
  | Err e =>
    simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at run
  | Ok u =>
  cases SPRAY with
  | false =>
    simp only [uncurry, core.result.Result.Insts.CoreOpsTry.branch, bind_ok, Bool.false_eq_true,
      ite_false] at run
    obtain ⟨⟨r1, z⟩, log, run⟩ := bound run
    cases same run
    exact ⟨w, w, leave, rfl, recorded log⟩
  | true =>
    simp only [uncurry, core.result.Result.Insts.CoreOpsTry.branch, bind_ok, ite_true, data] at run
    obtain ⟨⟨r0, v⟩, inject, run⟩ := bound run
    cases r0 with
    | Err e => simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at run
    | Ok u =>
    simp only [uncurry, bind_ok] at run
    obtain ⟨⟨r1, z⟩, log, run⟩ := bound run
    cases same run
    exact ⟨w, v, leave, inject, recorded log⟩

/-- **The store part of a constant-rate source's packet**: after the host's part the packet
    gets its path, and the source's next packet, if there is one, enters the store with its
    departure as its source time. -/
theorem constant_stored {SPRAY : Bool} {x y : Rust} {node : image.NodeDescriptor} {parent : event.Event}
    {packet : image.PacketDescriptor} {position : Usize} {before out : Children}
    (run : scalar.host.TransitionState.host_constant_arrival SPRAY x node parent packet position
      before = ok (.Ok (), y, out)) :
    ∃ w v next, scalar.host.TransitionState.constant_departure x node parent packet position before =
        ok (.Ok next, w, out) ∧ Injection SPRAY w v packet parent.key.time_ns ∧ (v.packets = w.packets → Inv w.packets →
        (∃ ps, Recorded { v with packets := ps } y) ∧ Inv y.packets ∧
        match next with
        | none => entries y = entries w
        | some (d, time) => entries w d.id.val = none ∧
            entries y = (entries w).put d.id.val ⟨d, some time.val, ⟨0, false⟩⟩) := by
  unfold scalar.host.TransitionState.host_constant_arrival at run
  obtain ⟨⟨r, w, all⟩, leave, run⟩ := bound run
  cases r with
  | Err e =>
    simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at run
  | Ok next =>
  obtain ⟨v, inject, run⟩ : ∃ v, Injection SPRAY w v packet parent.key.time_ns ∧ (do
      let (r1, z) ← scalar.record.sourced scalar.TransitionState.Insts.Days_executorScalarRecordSink v node.id packet
      let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
      match cf1 with
      | core.ops.control_flow.ControlFlow.Continue _ =>
        match next with
        | none => ok (core.result.Result.Ok (), z, all)
        | some p =>
          let (next, departure_ns) := p
          let (r2, z') ← scalar.TransitionState.insert_packet z next (some departure_ns)
          ok (r2, z', all)
      | core.ops.control_flow.ControlFlow.Break residual =>
        let r2 ← core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
          Unit (core.convert.FromSame scalar.ExecutionError) residual
        ok (r2, z, all)) = ok (.Ok (), y, out) := by
    cases SPRAY with
    | false =>
      simp only [uncurry, core.result.Result.Insts.CoreOpsTry.branch, bind_ok, Bool.false_eq_true, ite_false] at run
      exact ⟨w, rfl, run⟩
    | true =>
      simp only [uncurry, core.result.Result.Insts.CoreOpsTry.branch, bind_ok, ite_true] at run
      obtain ⟨⟨r0, v⟩, inject, run⟩ := bound run
      cases r0 with
      | Err e => simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at run
      | Ok u => simp only [uncurry, bind_ok] at run; exact ⟨v, inject, run⟩
  obtain ⟨⟨r1, z⟩, log, run⟩ := bound run
  have kept := recorded log
  cases r1 with
  | Err e =>
    simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at run
  | Ok u =>
  simp only [uncurry, core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at run
  cases next with
  | none =>
    cases same run
    refine ⟨w, v, none, leave, inject, fun packets inv => ?_⟩
    have still : y.packets = w.packets := kept.packets.trans packets
    refine ⟨⟨v.packets, kept⟩, still ▸ inv, ?_⟩
    simp only [entries, still]
  | some p =>
    obtain ⟨d, time⟩ := p
    dsimp only at run
    obtain ⟨⟨r2, z'⟩, enter, run⟩ := bound run
    cases same run
    refine ⟨w, v, some (d, time), leave, inject, fun packets inv => ?_⟩
    have still : z.packets = w.packets := kept.packets.trans packets
    obtain ⟨absent, ⟨ps, rfl⟩, inv', after⟩ :=
      entered (still ▸ inv) enter
    have same' : entries z = entries w := by simp only [entries, still]
    rw [same'] at absent after
    refine ⟨⟨ps, ?_⟩, inv', absent, after⟩
    obtain ⟨a, b, c, e, rfl⟩ := kept
    exact ⟨a, b, c, e, rfl⟩

/-- **A TCP sender's first segment, in its host.** `tcp::initial` works on the
    flow's generator and the host's count, and nothing else of the host changes. -/
theorem tcp_started {x y : Rust} {node : image.NodeDescriptor} {now : U64}
    {packet : image.PacketDescriptor} {header : image.TcpDataHeader} {position : Usize}
    {t : scalar.HostTables} (whole : x.local_node = none) (table : tableOf x.hosts = some t)
    (run : scalar.host.TransitionState.tcp_initial x node now packet header position =
      ok (.Ok (), y)) :
    ∃ h h' g g' sourced,
      t.states.val[node.state_slot.val]? = some h ∧ h.generators.val[position.val]? = some g ∧
      scalar.tcp.initial node.id now packet header g h.sourced_packets =
        ok (.Ok (), g', sourced) ∧
      Stored h h' position { view h g x.packets with generator := g', sourced_packets := sourced } ∧
      Rehosted x y t node.state_slot.val h' := by
  unfold scalar.host.TransitionState.tcp_initial at run
  obtain ⟨⟨r1, back⟩, source, run⟩ := bound run
  dsimp only at run
  cases r1 with
  | Err e => cases same run
  | Ok v =>
  obtain ⟨h, g, hostAt, generatorAt, rfl, put⟩ := viewed whole table source
  obtain ⟨⟨r2, g', sourced⟩, first, run⟩ := bound run
  cases same run
  obtain ⟨h', stored, moved⟩ := put
    { view h g x.packets with generator := g', sourced_packets := sourced }
  exact ⟨h, h', g, g', sourced, hostAt, generatorAt, first, stored, moved⟩

/-- What a packet's arrival at its source runs after the packet took its source time. -/
inductive Case (SPRAY : Bool) (x : Rust) (t : scalar.HostTables) (node : image.NodeDescriptor)
    (parent : event.Event) (packet : image.PacketDescriptor) (before : Children) (y : Rust)
    (out : Children) : Prop
  /-- No source on this host generates the packet's flow. -/
  | preloaded (none' : Looks t node.state_slot.val packet.flow none) (run : scalar.host.TransitionState.host_preloaded_packet_arrival SPRAY x node parent
      packet before = ok (.Ok (), y, out))
  /-- The flow's source is not a TCP sender. -/
  | constant (position : Usize) (found : Finds t node.state_slot.val packet.flow position)
      (kind : ∀ header, packet.kind ≠ .TcpData header)
      (run : scalar.host.TransitionState.host_constant_arrival SPRAY x node parent packet position
        before = ok (.Ok (), y, out))
  /-- The flow's source is a TCP sender, and this is a data segment. -/
  | tcp (position : Usize) (found : Finds t node.state_slot.val packet.flow position)
      (header : image.TcpDataHeader) (kind : packet.kind = .TcpData header)
      (run : scalar.host.TransitionState.host_tcp_initial_send SPRAY x node parent packet header
        position before = ok (.Ok (), y, out))

/-- **`host_packet_arrival` on the shipped code.** The packet takes this instant
    as its source time, the lookup of its source changes nothing, and one of the
    three cases does the rest. -/
theorem arrived {SPRAY : Bool} {x y : Rust} {node : image.NodeDescriptor} {parent : event.Event}
    {before out : Children} {t : scalar.HostTables} (inv : Inv x.packets)
    (whole : x.local_node = none) (table : tableOf x.hosts = some t)
    (run : scalar.host.TransitionState.host_packet_arrival SPRAY x node parent before =
      ok (.Ok (), y, out)) :
    ∃ e w, entries x parent.payload.val = some e ∧ Restored x w ∧ Inv w.packets ∧
      StoreProof.storeSize w.packets = StoreProof.storeSize x.packets ∧
      entries w = (entries x).put parent.payload.val
        { e with sourceTime := some parent.key.time_ns.val } ∧
      Case SPRAY w t node parent e.descriptor before y out := by
  unfold scalar.host.TransitionState.host_packet_arrival at run
  obtain ⟨⟨r, w⟩, stamp, run⟩ := bound run
  cases r with
  | Err e =>
    simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at run
  | Ok packet =>
  simp only [uncurry, core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at run
  obtain ⟨e, at', rfl, moved, inv', count, after⟩ := stamped inv stamp
  obtain ⟨⟨r1, w'⟩, lookup, run⟩ := bound run
  cases r1 with
  | Err e =>
    simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at run
  | Ok found =>
  simp only [uncurry, bind_ok] at run
  obtain ⟨ps, rfl⟩ := moved
  obtain ⟨rfl, finds⟩ := positioned (t := t) (by exact whole) (by exact table) lookup
  refine ⟨e, _, at', ⟨ps, rfl⟩, inv', count, after, ?_⟩
  cases found with
  | none => exact .preloaded finds run
  | some position =>
    have here : Finds t node.state_slot.val e.descriptor.flow position := finds
    cases kind : e.descriptor.kind with
    | TcpData header => rw [kind] at run; exact .tcp position here header kind run
    | _ => rw [kind] at run; exact .constant position here (by simp [kind]) run

end DispatchProof.Arrival
