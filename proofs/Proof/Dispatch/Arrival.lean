import Proof.Dispatch.SourceStore

/-! # A packet leaves its source, on the shipped code

`TransitionState::host_packet_arrival` (`executor/src/scalar/host.rs`) has
three cases: a packet no source here generates, a TCP sender's first segment,
and a constant-rate source. This file covers the host's own part of the first
and the last. -/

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

/-- **A constant-rate source's packet leaves its host.** One host changes: its
    generator as `source::constant` says, its port as `Departs` says, and its
    count of sourced packets by one. The next packet's arrival is sent before
    the transmitter's `TxReady`. -/
theorem constant_departed {x y : Rust} {node : image.NodeDescriptor} {parent : event.Event}
    {packet : image.PacketDescriptor} {position : Usize} {before out : Children}
    {next : Option (image.PacketDescriptor × U64)} {t : scalar.HostTables} {look : Look}
    (whole : x.local_node = none) (table : x.hosts = .Table t) (owner : node.id = parent.target)
    (reads : SourceProof.Reads x.packets look)
    (run : scalar.host.TransitionState.constant_departure x node parent packet position before =
      ok (.Ok next, y, out)) :
    ∃ h h' g g' count seq sourced port,
      t.states.val[node.state_slot.val]? = some h ∧ h.generators.val[position.val]? = some g ∧
      scalar.source.constant node.id count x.image.stop_time_ns parent packet g
        h.next_payload_seq = ok (.Ok next, g', seq) ∧
      sourced.val = h.sourced_packets.val + 1 ∧
      Departs look parent packet true (arriving node.id next) (view h g x.packets).port port
        before out ∧
      Stored h h' position { generator := g', next_payload_seq := seq, sourced_packets := sourced
                             pfc := h.pfc, port := port } ∧
      Rehosted x y t node.state_slot.val h' := by
  unfold scalar.host.TransitionState.constant_departure at run
  obtain ⟨r0, _, run⟩ := bound run
  obtain ⟨count, _, run⟩ := bound run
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
    { generator := g', next_payload_seq := seq, sourced_packets := sourced, pfc := h.pfc, port := port }
  exact ⟨h, h', g, g', count, seq, sourced, port, hostAt, generatorAt, ticked, counted count', went,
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
    (whole : x.local_node = none) (table : x.hosts = .Table t)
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
    (whole : x.local_node = none) (table : x.hosts = .Table t) (owner : node.id = parent.target)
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

end DispatchProof.Arrival
