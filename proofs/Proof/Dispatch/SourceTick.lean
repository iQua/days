import Proof.Dispatch.SwitchArm
import Proof.Dispatch.HostTable
import Proof.Source.Inject

/-! # Borrowing a sender and transmitting from its host

For a constant or preloaded arrival, `scalar::host::depart` schedules the next
arrival if due, queues the packet and wakes an idle transmitter.
`departs` proves this for every successful call. -/

namespace DispatchProof.SourceTick

open Aeneas Aeneas.Std Result RustTime
open Completion

abbrev Queue := alloc.collections.vec_deque.VecDeque event.PayloadId alloc.alloc.Global
abbrev Children := alloc.vec.Vec event.Event
abbrev Look := event.PayloadId → Option scalar.ResidentPacket

/-- The event that an emission proposes. Its phase, origin and sequence are
    replaced when it is stamped. -/
def proposal (parent : event.Event) (op : scalar.ChildEmission) : event.Event :=
  { key := { parent.key with time_ns := op.time_ns }, target := op.target, kind := op.kind
    payload := op.payload }

/-- One child event at the host's cursor: its phase is that of its kind, and
    it follows its parent in the event order. -/
def Sends (parent : event.Event) (op : scalar.ChildEmission) (seq last : U64)
    (before out : Children) : Prop :=
  seq.val < U64.max ∧ last.val = seq.val + 1 ∧
  ∃ phase : U16, phase.val = DaysExecutor.eventPhase (EventProof.kind op.kind) ∧
    EventProof.key parent.key <
      EventProof.key (EventProof.stamped parent (proposal parent op) seq phase).key ∧
    out.val = before.val ++ [EventProof.stamped parent (proposal parent op) seq phase]

theorem sends {parent : event.Event} {op : scalar.ChildEmission} {node : event.NodeId}
    {seq last : U64} {before out : Children} (owner : node = parent.target)
    (run : scalar.switch.ChildEmission.emit op node seq parent before = ok (.Ok (), last, out)) :
    Sends parent op seq last before out := by
  subst owner
  have send := PfcControl.Switch.emit_eq parent (proposal parent op) seq before
  change scalar.switch.ChildEmission.emit op parent.target seq parent before = _ at send
  rw [send] at run
  by_cases full : seq.val = U64.max
  · rw [EventProof.overflow _ _ _ _ full] at run; simp at run
  have room : seq.val < U64.max := by scalar_tac
  obtain ⟨n, ph, inc, _, phase, step⟩ :=
    EventProof.emit_exact parent (proposal parent op) seq before room
  dsimp only at step
  split at step
  · rename_i later
    split at step
    · obtain ⟨ch, sent, grown⟩ := step
      rw [sent] at run
      cases same run
      exact ⟨room, inc, ph, phase, later, grown⟩
    · rw [step] at run; simp at run
  · rw [step] at run; simp at run

/-- The queue after `packet` is sourced at `time`: `SourceProof.place` is the
    position the source queue's order gives. -/
def placed (look : Look) (packet : image.PacketDescriptor) (time : U64)
    (q : List event.PayloadId) : List event.PayloadId :=
  q.insertIdx (SourceProof.place look packet time q) packet.id

theorem place_le (look : Look) (packet : image.PacketDescriptor) (time : U64)
    (q : List event.PayloadId) : SourceProof.place look packet time q ≤ q.length := by
  unfold SourceProof.place
  split
  · exact (List.takeWhile_sublist _).length_le
  · omega

theorem enqueued {q q' : Queue} {packets : packet_store.PacketStore scalar.ResidentPacket}
    {look : Look} {packet : image.PacketDescriptor} {time : U64}
    (reads : SourceProof.Reads packets look)
    (run : scalar.host.enqueue q packets packet time = ok q') :
    q'.contents = placed look packet time q.contents := by
  unfold scalar.host.enqueue at run
  obtain ⟨⟨s, t⟩, slices, run⟩ := bound run
  unfold alloc.collections.vec_deque.VecDeque.as_slices at slices
  split at slices
  case isFalse => simp at slices
  rename_i fits
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (same slices)
  obtain ⟨p, position, run⟩ := bound run
  have whole : (q.contents.take q.ring) ++ (q.contents.drop q.ring) = q.contents :=
    List.take_append_drop _ _
  obtain ⟨r, at', value⟩ := SourceProof.position_eq reads
    (Slice.from (q.contents.take q.ring) ((List.length_take_le' _ _).trans fits))
    (Slice.from (q.contents.drop q.ring)
      ((List.length_drop.trans_le (Nat.sub_le _ _)).trans fits)) packet time (by
      have := congrArg List.length whole
      simp only [List.length_append] at this
      simp only [Slice.length, Slice.from_val]; omega)
  obtain rfl := same (at'.symm.trans position)
  simp only [Slice.from_val, whole] at value
  obtain ⟨n, count, run⟩ := bound run
  have size : n.val = q.contents.length := by
    have spec := UScalar.tryMk_eq .Usize q.contents.length
    unfold alloc.collections.vec_deque.VecDeque.len at count
    rw [count] at spec
    simpa using spec.1
  have le := place_le look packet time q.contents
  split at run
  · unfold alloc.collections.vec_deque.VecDeque.insert at run
    split at run
    · cases same run; simp [placed, value]
    · simp at run
  · rename_i past
    have past : ¬ r.val < n.val := past
    have last : SourceProof.place look packet time q.contents = q.contents.length := by omega
    unfold alloc.collections.vec_deque.VecDeque.push_back at run
    cases same run
    simp [placed, last]

/-- An idle transmitter with no wake pending. -/
def idle (port : scalar.HostPort) : Bool := port.in_service.isNone && !port.tx_ready_pending

/-- The `TxReady` of a sourced packet at the parent's instant. -/
def ready (node : event.NodeId) (parent : event.Event) (packet : image.PacketDescriptor) :
    scalar.ChildEmission :=
  { target := node, kind := .TxReady, payload := packet.id, time_ns := parent.key.time_ns }

/-- Sends an optional event. -/
def Offers (parent : event.Event) (op : Option scalar.ChildEmission) (seq last : U64)
    (before out : Children) : Prop :=
  match op with
  | none => last = seq ∧ out = before
  | some op => Sends parent op seq last before out

/-- The next arrival is emitted before `TxReady`, so it takes the smaller sequence number. -/
structure Departs (look : Look) (parent : event.Event) (packet : image.PacketDescriptor)
    (next : Option scalar.ChildEmission) (port after : scalar.HostPort)
    (before out : Children) : Prop where
  queue : after.queue.contents =
    placed look packet parent.key.time_ns port.queue.contents
  pending : after.tx_ready_pending = (port.tx_ready_pending || idle port)
  busy : after.in_service = port.in_service
  packets : after.packets = port.packets
  events : ∃ (mid : U64) (some' : Children), Offers parent next port.next_origin_seq mid before some' ∧
    Offers parent (if idle port then some (ready parent.target parent packet) else none)
      mid after.next_origin_seq some' out

/-- The queue insertion and wake-up after scheduling any next arrival. -/
private theorem leaves {look : Look} {parent : event.Event} {packet : image.PacketDescriptor}
    {node : event.NodeId} {port after : scalar.HostPort} {before out : Children}
    (owner : node = parent.target) (reads : SourceProof.Reads port.packets look)
    (run : scalar.host.depart port node parent packet none before = ok (.Ok (), after, out)) :
    Departs look parent packet none port after before out := by
  unfold scalar.host.depart at run
  obtain ⟨q, queue, run⟩ := bound run
  have contents := enqueued reads queue
  obtain ⟨⟨b, held⟩, claim, run⟩ := bound run
  have decided : b = idle port ∧ held = (port.tx_ready_pending || idle port) := by
    unfold scalar.source.claim at claim
    cases busy : port.in_service <;> cases wake : port.tx_ready_pending <;>
      simp only [busy, wake, core.option.Option.is_none, Option.isNone_none, Option.isNone_some,
        Bool.false_eq_true, ite_true, ite_false, ok.injEq, Prod.mk.injEq] at claim <;>
      obtain ⟨rfl, rfl⟩ := claim <;> simp [idle, busy, wake]
  obtain ⟨rfl, rfl⟩ := decided
  cases on : idle port with
  | false =>
    simp only [on, Bool.false_eq_true] at run
    cases same run
    exact ⟨by simp [contents], by simp [on], rfl, rfl, _, _, ⟨rfl, rfl⟩, by simp [on, Offers]⟩
  | true =>
    simp only [on, ite_true] at run
    obtain ⟨⟨r, last, all⟩, emit, run⟩ := bound run
    cases r with
    | Err e =>
      simp [core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at run
    | Ok u =>
      simp only [uncurry, core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at run
      cases same run
      refine ⟨by simp [contents], by simp [on], rfl, rfl, _, _, ⟨rfl, rfl⟩, ?_⟩
      simp only [on, ite_true, Offers]
      subst owner
      exact sends rfl emit

/-- A next arrival changes the sequence number and the list of emitted events. -/
private theorem split {parent : event.Event} {packet : image.PacketDescriptor}
    {node : event.NodeId} {op : scalar.ChildEmission} {port after : scalar.HostPort}
    {before out : Children}
    (run : scalar.host.depart port node parent packet (some op) before =
      ok (.Ok (), after, out)) :
    ∃ mid some', scalar.switch.ChildEmission.emit op node port.next_origin_seq parent before =
        ok (.Ok (), mid, some') ∧
      scalar.host.depart { port with next_origin_seq := mid } node parent packet none some' =
        ok (.Ok (), after, out) := by
  unfold scalar.host.depart at run ⊢
  obtain ⟨⟨r, mid, some'⟩, emit, run⟩ := bound run
  dsimp only at run ⊢
  cases r with
  | Err e =>
    simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at run
  | Ok u =>
    refine ⟨mid, some', emit, ?_⟩
    simpa only [uncurry, core.result.Result.Insts.CoreOpsTry.branch, bind_ok] using run

/-- **`depart` on the shipped code**, for the event of this host. -/
theorem departs {look : Look} {parent : event.Event} {packet : image.PacketDescriptor}
    {next : Option scalar.ChildEmission} {node : event.NodeId}
    {port after : scalar.HostPort} {before out : Children}
    (owner : node = parent.target) (reads : SourceProof.Reads port.packets look)
    (run : scalar.host.depart port node parent packet next before =
      ok (.Ok (), after, out)) :
    Departs look parent packet next port after before out := by
  cases next with
  | none => exact leaves owner reads run
  | some op =>
    obtain ⟨mid, some', emit, rest⟩ := split run
    obtain ⟨queue, pending, busy, packets, m, c, start, last⟩ :=
      leaves (port := { port with next_origin_seq := mid }) owner reads rest
    obtain ⟨rfl, rfl⟩ := start
    exact ⟨queue, pending, busy, packets, _, _, sends owner emit, last⟩

/-! ## The one-source view of a host -/

/-- `source_mut` reads one generator and the port of one host. -/
def view (h : image.HostState) (g : image.FlowGeneratorState)
    (packets : packet_store.PacketStore scalar.ResidentPacket) : scalar.SourceView :=
  { generator := g, next_payload_seq := h.next_payload_seq, sourced_packets := h.sourced_packets
    pfc := h.pfc, selective := h.roce_selective, swift_receivers := h.swift_receivers
    port := { queue := h.queue, packets := packets, in_service := h.in_service
              tx_ready_pending := h.tx_ready_pending, next_origin_seq := h.next_origin_seq } }

/-- The host after the view `v` is written back at `position`. -/
structure Stored (h h' : image.HostState) (position : Usize) (v : scalar.SourceView) : Prop where
  fields : ∃ generators, h' = { h with
    generators := generators, next_payload_seq := v.next_payload_seq
    sourced_packets := v.sourced_packets, pfc := v.pfc, roce_selective := v.selective, swift_receivers := v.swift_receivers
    queue := v.port.queue
    tx_ready_pending := v.port.tx_ready_pending, next_origin_seq := v.port.next_origin_seq }
  generators : h'.generators.val = h.generators.val.set position.val v.generator

/-- `y` is `x` with one host replaced. -/
def Rehosted (x y : Rust) (t : scalar.HostTables) (slot : Nat) (h' : image.HostState) : Prop :=
  ∃ states, y = { x with hosts := retable x.hosts { t with states := states } } ∧
    states.val = t.states.val.set slot h'

theorem viewed {x : Rust} {node : image.NodeDescriptor} {position : Usize} {v : scalar.SourceView}
    {t : scalar.HostTables} {back : core.result.Result scalar.SourceView scalar.ExecutionError → Rust}
    (whole : x.local_node = none) (table : tableOf x.hosts = some t)
    (run : scalar.TransitionState.source_mut x node position = ok (.Ok v, back)) :
    ∃ h g, t.states.val[node.state_slot.val]? = some h ∧
      h.generators.val[position.val]? = some g ∧ v = view h g x.packets ∧
      ∀ w, ∃ h', Stored h h' position w ∧ Rehosted x (back (.Ok w)) t node.state_slot.val h' := by
  unfold scalar.TransitionState.source_mut at run
  obtain ⟨r, slot, run⟩ := bound run
  simp only [scalar.TransitionState.local_state_slot, scalar.state_slot, whole, lift, bind_ok] at slot
  obtain rfl := same slot
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at run
  obtain ⟨⟨o, entry⟩, read, run⟩ := bound run
  cases o with
  | none => simp at run
  | some p =>
  obtain ⟨h, i⟩ := p
  obtain ⟨hostAt, indexAt, _, put⟩ := table_entry table read
  obtain ⟨⟨sv, putView⟩, source, run⟩ := bound run
  cases same run
  unfold scalar.source_view at source
  obtain ⟨⟨g, putGenerator⟩, generator, source⟩ := bound source
  cases same source
  obtain ⟨generatorAt, generatorPut⟩ := SwitchArm.taken generator
  have at' : (UScalar.cast .Usize node.state_slot).val = node.state_slot.val := by simp
  simp only [at'] at hostAt indexAt put
  refine ⟨h, g, hostAt, generatorAt, rfl, fun w => ?_⟩
  obtain ⟨states, eq, set⟩ := put _
  exact ⟨_, ⟨⟨_, rfl⟩, generatorPut w.generator⟩, states, by rw [← eq], set⟩

/-! ## The host part of a queue pair's tick -/

/-- The stage index of a host answers `flow` with `position`. -/
def Finds (t : scalar.HostTables) (slot : Nat) (flow : event.FlowId) (position : Usize) : Prop :=
  ∃ i, t.indices.val[slot]? = some i ∧
    stage_index.HostStageIndex.first_generator i.index flow = ok (some position, i.index)

theorem flow_viewed {x : Rust} {node : image.NodeDescriptor} {flow : event.FlowId}
    {position : Usize} {v : scalar.SourceView} {t : scalar.HostTables}
    {back : core.result.Result (Option (Usize × scalar.SourceView)) scalar.ExecutionError → Rust}
    (whole : x.local_node = none) (table : tableOf x.hosts = some t)
    (run : scalar.TransitionState.flow_source_mut x node flow = ok (.Ok (some (position, v)), back)) :
    ∃ h g, t.states.val[node.state_slot.val]? = some h ∧ Finds t node.state_slot.val flow position ∧
      h.generators.val[position.val]? = some g ∧ v = view h g x.packets ∧
      ∀ w, ∃ h', Stored h h' position w ∧
        Rehosted x (back (.Ok (some (position, w)))) t node.state_slot.val h' := by
  unfold scalar.TransitionState.flow_source_mut at run
  obtain ⟨r, slot, run⟩ := bound run
  simp only [scalar.TransitionState.local_state_slot, scalar.state_slot, whole, lift, bind_ok] at slot
  obtain rfl := same slot
  dsimp only at run
  obtain ⟨⟨o, entry⟩, read, run⟩ := bound run
  cases o with
  | none => simp at run
  | some p =>
  obtain ⟨h, i⟩ := p
  obtain ⟨hostAt, indexAt, _, put⟩ := table_entry table read
  simp only [stage_index.HostStageSlot.parts_mut, bind_ok, uncurry] at run
  obtain ⟨⟨o1, index'⟩, first, run⟩ := bound run
  have still : index' = i.index := by
    unfold stage_index.HostStageIndex.first_generator at first
    obtain ⟨_, _, first⟩ := bound first
    obtain ⟨_, note, first⟩ := bound first
    cases same note
    cases same first; rfl
  subst still
  cases o1 with
  | none => cases same run
  | some found =>
  obtain ⟨⟨sv, putView⟩, source, run⟩ := bound run
  cases same run
  unfold scalar.source_view at source
  obtain ⟨⟨g, putGenerator⟩, generator, source⟩ := bound source
  cases same source
  obtain ⟨generatorAt, generatorPut⟩ := SwitchArm.taken generator
  have at' : (UScalar.cast .Usize node.state_slot).val = node.state_slot.val := by simp
  simp only [at'] at hostAt indexAt put
  refine ⟨h, g, hostAt, ⟨i, indexAt, first⟩, generatorAt, rfl, fun w => ?_⟩
  obtain ⟨states, eq, set⟩ := put _
  exact ⟨_, ⟨⟨_, rfl⟩, generatorPut w.generator⟩, states, by rw [← eq], set⟩

end DispatchProof.SourceTick
