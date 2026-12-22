import Proof.Dispatch.SwitchArm
import Proof.Source.Inject
import Proof.Dcqcn.TickSpec

/-! # The host side of a source's pacing tick, on the shipped code

`scalar::host::depart` (`executor/src/scalar/host.rs`) is what the rate,
DCQCN and Go-back-N ticks do to their host after the source's own step. The
next tick is sent, the packet that leaves joins the host queue, and an idle
transmitter gets a `TxReady` at this instant. `Departs` states that, and
`departs` proves it of every successful call. -/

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

/-- **What a source's tick does to its host's port.** The next tick is sent
    before the `TxReady`, so its cursor value is the smaller one. -/
structure Departs (look : Look) (parent : event.Event) (packet : image.PacketDescriptor)
    (sent : Bool) (next : Option scalar.ChildEmission) (port after : scalar.HostPort)
    (before out : Children) : Prop where
  queue : after.queue.contents =
    if sent then placed look packet parent.key.time_ns port.queue.contents else port.queue.contents
  pending : after.tx_ready_pending = (port.tx_ready_pending || (sent && idle port))
  busy : after.in_service = port.in_service
  packets : after.packets = port.packets
  events : ∃ (mid : U64) (some' : Children), Offers parent next port.next_origin_seq mid before some' ∧
    Offers parent (if sent && idle port then some (ready parent.target parent packet) else none)
      mid after.next_origin_seq some' out

/-- The part of `depart` after the next tick is sent. -/
private theorem leaves {look : Look} {parent : event.Event} {packet : image.PacketDescriptor}
    {node : event.NodeId} {port after : scalar.HostPort} {before out : Children}
    (owner : node = parent.target) (reads : SourceProof.Reads port.packets look)
    (run : scalar.host.depart port node parent packet true none before = ok (.Ok (), after, out)) :
    Departs look parent packet true none port after before out := by
  unfold scalar.host.depart at run
  simp only [ite_true] at run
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
      simp only [on, Bool.and_true, ite_true, Offers]
      subst owner
      exact sends rfl emit

/-- The next tick is sent first. What is left is a departure without one. -/
private theorem split {parent : event.Event} {packet : image.PacketDescriptor} {sent : Bool}
    {node : event.NodeId} {op : scalar.ChildEmission} {port after : scalar.HostPort}
    {before out : Children}
    (run : scalar.host.depart port node parent packet sent (some op) before =
      ok (.Ok (), after, out)) :
    ∃ mid some', scalar.switch.ChildEmission.emit op node port.next_origin_seq parent before =
        ok (.Ok (), mid, some') ∧
      scalar.host.depart { port with next_origin_seq := mid } node parent packet sent none some' =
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
    {sent : Bool} {next : Option scalar.ChildEmission} {node : event.NodeId}
    {port after : scalar.HostPort} {before out : Children}
    (owner : node = parent.target) (reads : SourceProof.Reads port.packets look)
    (run : scalar.host.depart port node parent packet sent next before =
      ok (.Ok (), after, out)) :
    Departs look parent packet sent next port after before out := by
  have plain : ∀ {port : scalar.HostPort} {before : Children},
      SourceProof.Reads port.packets look →
      scalar.host.depart port node parent packet sent none before = ok (.Ok (), after, out) →
      Departs look parent packet sent none port after before out := by
    intro port before reads run
    cases sent with
    | true => exact leaves owner reads run
    | false =>
      unfold scalar.host.depart at run
      simp only [Bool.false_eq_true, ite_false] at run
      cases same run
      exact ⟨by simp, by simp, rfl, rfl, _, _, ⟨rfl, rfl⟩, by simp [Offers]⟩
  cases next with
  | none => exact plain reads run
  | some op =>
    obtain ⟨mid, some', emit, rest⟩ := split run
    obtain ⟨queue, pending, busy, packets, m, c, start, last⟩ :=
      plain (port := { port with next_origin_seq := mid }) reads rest
    obtain ⟨rfl, rfl⟩ := start
    exact ⟨queue, pending, busy, packets, _, _, sends owner emit, last⟩

/-! ## The one-source view of a host -/

/-- `source_mut` reads one generator and the port of one host. -/
def view (h : image.HostState) (g : image.FlowGeneratorState)
    (packets : packet_store.PacketStore scalar.ResidentPacket) : scalar.SourceView :=
  { generator := g, next_payload_seq := h.next_payload_seq, sourced_packets := h.sourced_packets
    pfc := h.pfc
    port := { queue := h.queue, packets := packets, in_service := h.in_service
              tx_ready_pending := h.tx_ready_pending, next_origin_seq := h.next_origin_seq } }

/-- The host after the view `v` is written back at `position`. -/
structure Stored (h h' : image.HostState) (position : Usize) (v : scalar.SourceView) : Prop where
  fields : ∃ generators, h' = { h with
    generators := generators, next_payload_seq := v.next_payload_seq
    sourced_packets := v.sourced_packets, pfc := v.pfc, queue := v.port.queue
    tx_ready_pending := v.port.tx_ready_pending, next_origin_seq := v.port.next_origin_seq }
  generators : h'.generators.val = h.generators.val.set position.val v.generator

/-- `y` is `x` with one host replaced. -/
def Rehosted (x y : Rust) (t : scalar.HostTables) (slot : Nat) (h' : image.HostState) : Prop :=
  ∃ states, y = { x with hosts := .Table { t with states := states } } ∧
    states.val = t.states.val.set slot h'

theorem viewed {x : Rust} {node : image.NodeDescriptor} {position : Usize} {v : scalar.SourceView}
    {t : scalar.HostTables} {back : core.result.Result scalar.SourceView scalar.ExecutionError → Rust}
    (whole : x.local_node = none) (table : x.hosts = .Table t)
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
  obtain ⟨⟨sv, putView⟩, source, run⟩ := bound run
  cases same run
  unfold scalar.source_view at source
  obtain ⟨⟨g, putGenerator⟩, generator, source⟩ := bound source
  cases same source
  obtain ⟨hostAt, hostPut⟩ := SwitchArm.taken host
  obtain ⟨indexAt, indexPut⟩ := SwitchArm.taken index
  obtain ⟨generatorAt, generatorPut⟩ := SwitchArm.taken generator
  have at' : (UScalar.cast .Usize node.state_slot).val = node.state_slot.val := by simp
  rw [at'] at hostAt hostPut
  refine ⟨h, g, hostAt, generatorAt, rfl, fun w => ?_⟩
  have indices : putIndex i = t.indices := by
    apply alloc.vec.Vec.ext
    rw [indexPut]
    obtain ⟨fits, eq⟩ := List.getElem?_eq_some_iff.mp indexAt
    rw [← eq, List.set_getElem_self]
  refine ⟨_, ⟨⟨_, rfl⟩, generatorPut w.generator⟩, putHost _, ?_, hostPut _⟩
  simp only [indices]

/-! ## The host part of the DCQCN tick -/

/-- The next tick of the token at its own payload and time. -/
def next (node : event.NodeId) (n : Option (event.PayloadId × U64)) : Option scalar.ChildEmission :=
  n.map fun p => { target := node, kind := .PacingTimer, payload := p.1, time_ns := p.2 }

theorem pacing (node : event.NodeId) (n : Option (event.PayloadId × U64)) :
    scalar.host.pacing_tick node n = ok (next node n) := by
  rcases n with _ | ⟨payload, time⟩ <;> simp [scalar.host.pacing_tick, next, core.option.Option.map,
    scalar.host.pacing_tick.closure.Insts.CoreOpsFunctionFnOnceTuplePairPayloadIdU64ChildEmission,
    scalar.host.pacing_tick.closure.Insts.CoreOpsFunctionFnOnceTuplePairPayloadIdU64ChildEmission.call_once]

/-- **What a DCQCN tick does to the Scalar state before the packet store is
    written.** One host changes: its generator as `dcqcn::tick` says, its
    port as `Departs` says, and its two counters. -/
theorem dcqcn_ticked {x y : Rust} {node : image.NodeDescriptor} {parent : event.Event}
    {packet : image.PacketDescriptor} {position : Usize} {before out : Children}
    {record record' : Option dcqcn.DcqcnTransitionRecord} {tick : scalar.dcqcn.Tick}
    {t : scalar.HostTables} {look : Look}
    (whole : x.local_node = none) (table : x.hosts = .Table t) (owner : node.id = parent.target)
    (reads : SourceProof.Reads x.packets look)
    (run : scalar.host.TransitionState.dcqcn_tick x node parent packet position record before =
      ok (.Ok (some tick), y, record', out)) :
    ∃ h h' g g' count full seq sourced port,
      t.states.val[node.state_slot.val]? = some h ∧ h.generators.val[position.val]? = some g ∧
      scalar.dcqcn.tick node.id count x.image.stop_time_ns full parent packet g
        h.next_payload_seq h.sourced_packets record =
        ok (.Ok (some tick), g', seq, sourced, record') ∧
      Departs look parent packet tick.emitted (next node.id tick.next)
        (view h g x.packets).port port before out ∧
      Stored h h' position { generator := g', next_payload_seq := seq, sourced_packets := sourced
                             pfc := h.pfc, port := port } ∧
      Rehosted x y t node.state_slot.val h' := by
  unfold scalar.host.TransitionState.dcqcn_tick at run
  obtain ⟨r0, _, run⟩ := bound run
  obtain ⟨count, _, run⟩ := bound run
  obtain ⟨full, _, run⟩ := bound run
  obtain ⟨⟨r1, back⟩, source, run⟩ := bound run
  dsimp only at run
  cases r1 with
  | Err e => cases same run
  | Ok v =>
  obtain ⟨h, g, hostAt, generatorAt, rfl, put⟩ := viewed whole table source
  obtain ⟨⟨r2, g', seq, sourced, rec⟩, ticked, run⟩ := bound run
  cases r2 with
  | Err e =>
    simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at run
  | Ok val =>
  simp only [uncurry, core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at run
  cases val with
  | none => cases same run
  | some step =>
  simp only [pacing, bind_ok] at run
  obtain ⟨⟨r3, port, all⟩, leave, run⟩ := bound run
  cases r3 with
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
  exact ⟨h, h', g, g', count, full, seq, sourced, port, hostAt, generatorAt, ticked, went, stored,
    moved⟩

/-- **The DCQCN tick on the Scalar state is the specification's tick.** At the
    due token of an admitted DCQCN source, the generator, the record and the
    two cursors are those of `DcqcnHostSpec.tick`, and the port departs. -/
theorem dcqcn_refines {x y : Rust} {node : image.NodeDescriptor} {parent : event.Event}
    {packet : image.PacketDescriptor} {position : Usize} {before out : Children}
    {record record' : Option dcqcn.DcqcnTransitionRecord} {tick : scalar.dcqcn.Tick}
    {t : scalar.HostTables} {look : Look} {h : image.HostState} {g : image.FlowGeneratorState}
    {d : image.DcqcnGenerator}
    (whole : x.local_node = none) (table : x.hosts = .Table t) (owner : node.id = parent.target)
    (reads : SourceProof.Reads x.packets look)
    (hostAt : t.states.val[node.state_slot.val]? = some h)
    (generatorAt : h.generators.val[position.val]? = some g)
    (due : DcqcnProof.TickDue g d parent) (admitted : DcqcnProof.Admitted g d x.image.stop_time_ns)
    (token : packet.size_bytes.val =
      min d.rate.packet_size_bytes.val (d.rate.total_bytes.val - g.bytes_emitted.val))
    (run : scalar.host.TransitionState.dcqcn_tick x node parent packet position record before =
      ok (.Ok (some tick), y, record', out)) :
    ∃ h' g' count full seq sourced port,
      DcqcnProof.Refined node.id count x.image.stop_time_ns full parent packet g d
        h.next_payload_seq h.sourced_packets record tick g' seq sourced record' ∧
      Departs look parent packet tick.emitted (next node.id tick.next)
        (view h g x.packets).port port before out ∧
      Stored h h' position { generator := g', next_payload_seq := seq, sourced_packets := sourced
                             pfc := h.pfc, port := port } ∧
      Rehosted x y t node.state_slot.val h' := by
  obtain ⟨h0, h', g0, g', count, full, seq, sourced, port, host0, generator0, ticked, went, stored,
    moved⟩ := dcqcn_ticked whole table owner reads run
  obtain rfl := Option.some.inj (hostAt.symm.trans host0)
  obtain rfl := Option.some.inj (generatorAt.symm.trans generator0)
  obtain ⟨res, a, b, c, r, ran, result⟩ := DcqcnProof.tick_refines node.id count x.image.stop_time_ns
    full parent packet g d h.next_payload_seq h.sourced_packets record due admitted token
  rw [ticked] at ran
  simp only [ok.injEq, Prod.mk.injEq] at ran
  obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := ran
  exact ⟨h', g', count, full, seq, sourced, port, result, went, stored, moved⟩

/-- What a rate source's tick does to the Scalar state before the packet
    store is written: as `dcqcn_ticked`, with `source::rate` as the step. -/
theorem rate_ticked {x y : Rust} {node : image.NodeDescriptor} {parent : event.Event}
    {packet : image.PacketDescriptor} {position : Usize} {before out : Children}
    {tick : scalar.source.Tick}
    {t : scalar.HostTables} {look : Look}
    (whole : x.local_node = none) (table : x.hosts = .Table t) (owner : node.id = parent.target)
    (reads : SourceProof.Reads x.packets look)
    (run : scalar.host.TransitionState.rate_tick x node parent packet position before =
      ok (.Ok (some tick), y, out)) :
    ∃ h h' g g' count seq sourced port,
      t.states.val[node.state_slot.val]? = some h ∧ h.generators.val[position.val]? = some g ∧
      scalar.source.rate node.id count x.image.stop_time_ns parent packet g
        h.next_payload_seq h.sourced_packets = ok (.Ok (some tick), g', seq, sourced) ∧
      Departs look parent packet tick.emitted (next node.id tick.next)
        (view h g x.packets).port port before out ∧
      Stored h h' position { generator := g', next_payload_seq := seq, sourced_packets := sourced
                             pfc := h.pfc, port := port } ∧
      Rehosted x y t node.state_slot.val h' := by
  unfold scalar.host.TransitionState.rate_tick at run
  obtain ⟨r0, _, run⟩ := bound run
  obtain ⟨count, _, run⟩ := bound run
  obtain ⟨⟨r1, back⟩, source, run⟩ := bound run
  dsimp only at run
  cases r1 with
  | Err e => cases same run
  | Ok v =>
  obtain ⟨h, g, hostAt, generatorAt, rfl, put⟩ := viewed whole table source
  obtain ⟨⟨r2, g', seq, sourced⟩, ticked, run⟩ := bound run
  cases r2 with
  | Err e =>
    simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at run
  | Ok val =>
  simp only [uncurry, core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at run
  cases val with
  | none => cases same run
  | some step =>
  simp only [pacing, bind_ok] at run
  obtain ⟨⟨r3, port, all⟩, leave, run⟩ := bound run
  cases r3 with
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
  exact ⟨h, h', g, g', count, seq, sourced, port, hostAt, generatorAt, ticked, went, stored,
    moved⟩

/-- **The DCQCN handler is its host tick, then its store part.** A stale token
    ends after the host tick and sends nothing. Otherwise a full trace adds one
    row, and `store_tick` writes the packet store and the run's records. What
    `store_tick` does is not proved here. -/
theorem dcqcn_handled {SPRAY : Bool} {x y : Rust} {node : image.NodeDescriptor}
    {parent : event.Event} {packet : image.PacketDescriptor} {position : Usize}
    {before out : Children}
    (run : scalar.host.TransitionState.host_dcqcn_pacing_timer SPRAY x node parent packet position
      before = ok (.Ok (), y, out)) :
    ∃ z record, (scalar.host.TransitionState.dcqcn_tick x node parent packet position none before =
        ok (.Ok none, y, record, out)) ∨
      ∃ tick w, scalar.host.TransitionState.dcqcn_tick x node parent packet position none before =
          ok (.Ok (some tick), z, record, out) ∧ Recorded z w ∧
        scalar.host.TransitionState.store_tick SPRAY w node.id parent packet tick.emitted
          tick.terminal tick.fresh = ok (.Ok (), y) := by
  unfold scalar.host.TransitionState.host_dcqcn_pacing_timer at run
  obtain ⟨⟨r, z, record, all⟩, ticked, run⟩ := bound run
  cases r with
  | Err e =>
    simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at run
  | Ok val =>
  simp only [uncurry, core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at run
  cases val with
  | none => cases same run; exact ⟨x, record, .inl ticked⟩
  | some tick =>
  obtain ⟨w, traced, run⟩ := bound run
  have kept : Recorded z w := by
    cases record with
    | none => cases same traced; exact .refl z
    | some row =>
      obtain ⟨_, _, traced⟩ := bound traced
      cases same traced; exact ⟨_, _, _, _, rfl⟩
  obtain ⟨⟨r1, v⟩, stored, run⟩ := bound run
  cases same run
  exact ⟨z, record, .inr ⟨tick, w, ticked, kept, stored⟩⟩

end DispatchProof.SourceTick
