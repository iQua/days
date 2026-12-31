import Proof.Dispatch.SwiftData
import Proof.Dispatch.Turn

/-! # The drain timer of a Swift receiver

`host_swift_drain_timer` gives the bytes of the oldest packet back to the receive buffer
(`swift::on_drain`), and sets the timer for the next one. `drain_turn` shows that the shipped
handler is a turn of the host. No packet joins the queue. -/

namespace DispatchProof.HostArm

open Aeneas Aeneas.Std Result RustTime DaysExecutor DispatchSpec EventProof FelProof.Live
open Model Completion SwitchArm Sizes
open SourceTick hiding Children

variable {sentBits : SentBits}

attribute [local simp] core.result.Result.Insts.CoreOpsTry.branch
  core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual

/-- `on_drain` is the drain step of the Swift specification. -/
theorem on_drain_shared : RustSwift.swift.on_drain = swift.on_drain := by
  with_unfolding_all rfl

/-- **What a drain timer does to its host**, on the flow of the timer. -/
def DrainTicks (flow : event.FlowId) (k : Kept) (a : Raw) (b : Born) : Prop :=
  ∃ (rs : image.SwiftHostReceivers) (position : Usize) (r r' : image.SwiftReceiverState) (due : Option U64),
    k.state.swift_receivers = some rs ∧
    scalar.flow_position image.SwiftReceiverState.Insts.Days_executorScalarOfFlow rs.receivers flow = ok (some position) ∧
    rs.receivers.val[position.val]? = some r ∧ r.drain_timer_payload = a.payload ∧
    swift.on_drain r k.net.stop_time_ns a.key.time_ns = ok (.Ok due, r') ∧
    b = ⟨{ k.state with swift_receivers := some { rs with receivers := rs.receivers.set position r' } }, k.segments, [], [],
      drainOps a.target a.payload due⟩

theorem DrainTicks.once {flow : event.FlowId} {k : Kept} {a : Raw} {b b' : Born} (one : DrainTicks flow k a b)
    (two : DrainTicks flow k a b') : b = b' := by
  obtain ⟨rs, position, r, r1, due, has, found, at', _, step, rfl⟩ := one
  obtain ⟨rs', position', r', r2, due', has', found', at2, _, step', rfl⟩ := two
  obtain rfl := Option.some.inj (has.symm.trans has')
  obtain rfl := Option.some.inj (same (found.symm.trans found'))
  obtain rfl := Option.some.inj (at'.symm.trans at2)
  have eq := same (step.symm.trans step')
  simp only [Prod.mk.injEq, core.result.Result.Ok.injEq] at eq
  obtain ⟨rfl, rfl⟩ := eq
  rfl

/-- **The tick is the drain step of the Swift specification**, if the ring of arrivals is in the
    usual state, and it stays so. -/
theorem drain_spec {r r' : image.SwiftReceiverState} {stop now : U64} {due : Option U64} (usual : SwiftProof.RingInv r)
    (step : swift.on_drain r stop now = ok (.Ok due, r')) :
    ∃ sr, SwiftSpec.onDrain (SwiftProof.receiverConfigOf r) (SwiftProof.receiverStateOf r) stop.val now.val = .ok sr ∧
      SwiftProof.receiverStateOf r' = sr.state ∧ due.map (·.val) = sr.nextDrainTimerNs ∧ SwiftProof.RingInv r' := by
  obtain ⟨res, r2, run, refines⟩ := SwiftProof.on_drain_refines r stop now usual
  rw [on_drain_shared] at run
  have eq := same (run.symm.trans step)
  simp only [Prod.mk.injEq] at eq
  obtain ⟨rfl, rfl⟩ := eq
  split at refines
  · rename_i ok' spec
    cases ok'
    exact ⟨_, spec, refines⟩
  · rename_i no _; cases no
  · exact refines.elim

/-- The tick keeps what a receiver never changes. -/
theorem on_drain_fixed {r : image.SwiftReceiverState} {stop now : U64} :
    Holds (swift.on_drain r stop now) fun v => swiftFixed v.2 = swiftFixed r := by
  unfold swift.on_drain
  dsimp only
  unwind
  all_goals rfl

/-- **The tick keeps what the run says of the host.** -/
theorem DrainTicks.renewed {flow : event.FlowId} {k : Kept} {a : Raw} {b : Born} (does : DrainTicks flow k a b) :
    Renewed k { k with state := b.state, segments := b.segments } := by
  obtain ⟨rs, position, r, r', due, has, _, at', _, step, rfl⟩ := does
  have fixed : swiftFixed r' = swiftFixed r := on_drain_fixed _ step
  have flow : r'.flow = r.flow := congrArg (·.1) fixed
  have size : r'.ack_size_bytes = r.ack_size_bytes := congrArg (·.2.1) fixed
  refine .receives rfl rfl rfl id ?_ (.still rfl rfl fun _ => id) rfl
  have drains : r'.drain_timer_payload = r.drain_timer_payload := congrArg (·.2.2) fixed
  simp only [Receivers.fixed, receiversOf, has, Option.map_some, Option.getD_some, Slice.set_val_eq]
  rw [set_view at' (fun r => (r.flow, r.ack_size_bytes)) (by simp only [flow, size]), set_view at' (·.drain_timer_payload) drains]
  rfl

/-- The parts of a host, lent to a drain timer. -/
theorem drain_parts {x : Rust} {node : image.NodeDescriptor} {v : scalar.HostView} {index : stage_index.HostStageIndex}
    {back : core.result.Result (scalar.HostView × stage_index.HostStageIndex) scalar.ExecutionError → Rust}
    (whole : x.local_node = none) (run : scalar.TransitionState.host_parts_mut x node = ok (.Ok (v, index), back)) :
    ∃ s, (states x.hosts)[node.state_slot.val]? = some s ∧ v.swift_receivers = s.swift_receivers ∧
      v.next_origin_seq = s.next_origin_seq ∧
      ∀ origin receivers, Rehomed x (back (.Ok ({ v with next_origin_seq := origin, swift_receivers := receivers }, index)))
        node.state_slot.val { s with next_origin_seq := origin, swift_receivers := receivers } := by
  unfold scalar.TransitionState.host_parts_mut at run
  obtain ⟨r0, slot, run⟩ := bound run
  simp only [scalar.TransitionState.local_state_slot, scalar.state_slot, whole, lift, bind_ok] at slot
  obtain rfl := same slot
  dsimp only at run
  obtain ⟨⟨o, entry⟩, read, run⟩ := bound run
  cases o with
  | none => cases same run
  | some p =>
  obtain ⟨s, i⟩ := p
  have E := entered read
  have at' : (UScalar.cast .Usize node.state_slot).val = node.state_slot.val := by simp
  have state := at' ▸ E.state
  have home := fun h => rehomed E at' h
  clear E read slot whole
  cases s
  cases ‹image.TcpReceivers› <;>
  · simp only [stage_index.HostStageSlot.parts_mut, stage_index.ProbedTable.new, lift, bind_ok, uncurry,
      image.TcpReceivers.Insts.CoreOpsDerefDerefMutSliceTcpReceiverState.deref_mut] at run
    cases same run
    exact ⟨_, state, rfl, rfl, fun _ _ => home _⟩

/-- **`host_swift_drain_timer` on the shipped code.** -/
theorem drain_does {x y : Rust} {node : image.NodeDescriptor} {a : Raw} {packet : image.PacketDescriptor}
    {before out : Children} (whole : x.local_node = none)
    (run : scalar.host.TransitionState.host_swift_drain_timer x node a packet before = ok (.Ok (), y, out)) :
    ∃ s rs position r r' due last z trace,
      (states x.hosts)[node.state_slot.val]? = some s ∧ s.swift_receivers = some rs ∧
      scalar.flow_position image.SwiftReceiverState.Insts.Days_executorScalarOfFlow rs.receivers packet.flow = ok (some position) ∧
      rs.receivers.val[position.val]? = some r ∧ r.drain_timer_payload = a.payload ∧
      swift.on_drain r x.image.stop_time_ns a.key.time_ns = ok (.Ok due, r') ∧
      Rehomed x z node.state_slot.val { s with
        next_origin_seq := last, swift_receivers := some { rs with receivers := rs.receivers.set position r' } } ∧
      y = { z with mechanism_transitions := trace } ∧
      match due with
      | none => last = s.next_origin_seq ∧ out = before
      | some t => scalar.switch.ChildEmission.emit ⟨node.id, .PacingTimer, a.payload, t⟩ node.id s.next_origin_seq a before =
          ok (.Ok (), last, out) := by
  unfold scalar.host.TransitionState.host_swift_drain_timer at run
  obtain ⟨⟨r0, z, record, mid⟩, step, run⟩ := bound run
  cases r0 with
  | Err e => simp at run
  | Ok _ =>
  simp only [uncurry, core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at run
  obtain ⟨trace, rfl, rfl⟩ : ∃ trace, y = { z with mechanism_transitions := trace } ∧ out = mid := by
    cases record with
    | none => cases same run; exact ⟨_, rfl, rfl⟩
    | some _ => obtain ⟨v, _, run⟩ := bound run; cases same run; exact ⟨v, rfl, rfl⟩
  clear run
  unfold scalar.host.TransitionState.swift_drain at step
  obtain ⟨full, _, step⟩ := bound step
  obtain ⟨⟨r2, back⟩, lend, step⟩ := bound step
  cases r2 with
  | Err e => cases same step
  | Ok p =>
  obtain ⟨v, index⟩ := p
  obtain ⟨s, host, receivers, origin, put⟩ := drain_parts whole lend
  simp only [uncurry] at step
  cases has : v.swift_receivers with
  | none => rw [has] at step; cases same step
  | some rs =>
  rw [has] at step
  obtain ⟨o, found, step⟩ := bound step
  cases o with
  | none => cases same step
  | some position =>
  obtain ⟨⟨r, putBack⟩, borrow, step⟩ := bound step
  unfold Slice.index_mut_usize at borrow
  obtain ⟨r', value, borrow⟩ := bound borrow
  cases same borrow
  have at' : rs.receivers.val[position.val]? = some r := by
    unfold Slice.index_usize at value
    split at value
    · simp at value
    · rename_i eq; cases same value; exact eq
  simp only [uncurry] at step
  obtain ⟨b, test, step⟩ := bound step
  split at step
  · cases same step
  rename_i no
  have token : r.drain_timer_payload = a.payload := by
    unfold core.cmp.PartialEq.ne.trait_default core.cmp.PartialEq.ne.default at test
    obtain ⟨c, test', test⟩ := bound test
    simp only [event.PayloadId.Insts.CoreCmpPartialEqPayloadId.eq] at test'
    obtain rfl := same test'
    have eq := same test
    simp only [Bool.not_eq_true] at no
    rw [no] at eq
    exact of_decide_eq_true (Classical.not_not.mp (of_decide_eq_false eq))
  obtain ⟨⟨r1, r'⟩, drain, step⟩ := bound step
  cases r1 with
  | Err e => simp at step
  | Ok answer =>
  obtain ⟨due, row⟩ := answer
  simp only [uncurry, core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at step
  obtain ⟨record1, _, step⟩ := bound step
  have drain : swift.on_drain r x.image.stop_time_ns a.key.time_ns = ok (.Ok due, r') := by
    unfold scalar.swift.drain at drain
    obtain ⟨⟨r3, r4⟩, on, drain⟩ := bound drain
    simp only [uncurry] at drain
    cases r3 with
    | Err e =>
      simp only [core.result.Result.map_err] at drain
      obtain ⟨_, eq, drain⟩ := bound drain
      obtain ⟨_, _, eq⟩ := bound eq
      cases same eq
      simp at drain
    | Ok next =>
      simp only [core.result.Result.map_err, core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at drain
      obtain ⟨level, _, drain⟩ := bound drain
      split at drain <;> (cases same drain; exact on)
  cases due with
  | none =>
    cases same step
    exact ⟨s, rs, position, r, r', none, _, _, _, host, receivers ▸ has, found, at', token, drain, origin ▸ put v.next_origin_seq _, rfl, rfl, rfl⟩
  | some t =>
    obtain ⟨⟨r5, last, mid'⟩, emit, step⟩ := bound step
    cases same step
    exact ⟨s, rs, position, r, r', some t, last, _, _, host, receivers ▸ has, found, at', token, drain, put last _, rfl, origin ▸ emit⟩

/-- **The shipped drain timer is a turn.** The timer's packet stays, and no packet joins the queue. -/
theorem drain_turn {SPRAY : Bool} {x y : Rust} {node : image.NodeDescriptor} {a : Raw} {packet : image.PacketDescriptor} {before out : Children}
    {h : image.HostState} (real : Real (hostStorage sentBits) x) (owner : node.id = a.target)
    (stateAt : (states x.hosts)[node.state_slot.val]? = some h)
    (token : ∀ e, packets x a.payload.val = some e → ¬Deferred (kindOf e.descriptor.kind))
    (run : scalar.host.TransitionState.host_swift_drain_timer x node a packet before = ok (.Ok (), y, out)) :
    ∃ h' b, Turn SPRAY x y node.state_slot.val a h h' none b before out ∧ b.ids = [] ∧ h'.generators = h.generators ∧
      DrainTicks packet.flow (rowOf sentBits x node.state_slot.val h).rest a b := by
  obtain ⟨s, rs, position, r, r', due, last, z, trace, host, has, found, at', named, step, ⟨hs, rfl, kept, put⟩, rfl, sent⟩ :=
    drain_does real.whole run
  obtain rfl : h = s := Option.some.inj (stateAt.symm.trans host)
  obtain ⟨rows, batch, wires, cursor, plain, few⟩ : ∃ rows, Batch a h.next_origin_seq before rows last out ∧
      rows.map Recorded.wire = emits a h.next_origin_seq.val (drainOps a.target a.payload due) ∧
      last.val = h.next_origin_seq.val + (drainOps a.target a.payload due).length ∧
      (∀ r ∈ rows, r.event.target = a.target ∧ r.marked = false ∧ r.event.kind = .PacingTimer ∧ r.event.payload = a.payload) ∧
      ∀ r ∈ rows, ∀ r' ∈ rows, r = r' := by
    cases due with
    | none => obtain ⟨rfl, rfl⟩ := sent; exact ⟨[], .nil _ _, rfl, rfl, nofun, nofun⟩
    | some t =>
      rw [owner] at sent
      obtain ⟨phase, is, wrote⟩ := emitted_one rfl sent
      refine ⟨[⟨_, none, false⟩], .cons wrote (.nil _ _), ?_, ?_, ?_, ?_⟩
      · simp [drainOps, emits, Recorded.wire, EventProof.wire, EventProof.key, is]
      · simpa [drainOps] using (wrote_spec wrote).2.1
      · intro r mem; rw [List.mem_singleton] at mem; subst mem; exact ⟨rfl, rfl, rfl, rfl⟩
      · intro r mem r' mem'; rw [List.mem_singleton] at mem mem'; rw [mem, mem']
  let hN : image.HostState := { h with
    next_origin_seq := last, swift_receivers := some { rs with receivers := rs.receivers.set position r' } }
  let privateRows : image.SwiftHostReceivers := { rs with falcon := rs.falcon.map fun f => { f with live := ⟨[]⟩ } }
  have visible : (erase h).swift_receivers = some privateRows := by
    change withoutBitmaps h.swift_receivers = _
    rw [has]; rcases rs with ⟨_, _ | _⟩ <;> rfl
  refine ⟨hN, ⟨erase hN, (rowOf sentBits x node.state_slot.val h).rest.segments, [], [], drainOps a.target a.payload due⟩, ?_, rfl, rfl,
    privateRows, position, r, r', due, visible, found, at', named, step, by rcases rs with ⟨_, _ | _⟩ <;> rfl⟩
  exact
    { old := stateAt, states := put, index := kept, other := ⟨rfl, rfl, rfl, rfl⟩, tables := ⟨rfl, rfl⟩
      calm := Calm.wrote ⟨rfl, rfl, congrArg Prod.snd kept⟩ rfl, erased := rfl, flows := rfl, line := rfl, wake := by cases due <;> simp [drainOps, waking, hN]
      busy := rfl, departed := rfl, records := rfl, options := rfl
      bitmaps := by simp only [hN, has]; rcases rs with ⟨_, _ | _⟩ <;> rfl
      lengths := fun _ _ => rfl
      names := fun o mem is => absurd is (drainOps_timer mem)
      sends := ⟨rows, last, batch, wires, cursor, fun j later => by
          rw [List.filterMap_eq_nil_iff]
          intro r mem
          unfold Join.brings
          rw [(plain r mem).2.2.1]
          simp [later],
        fun r mem => .inl ⟨(plain r mem).1, (plain r mem).2.1, .inr (.inr ⟨(plain r mem).2.2.1,
          .inr (.inl ⟨rfl, congrArg _ (plain r mem).2.2.2⟩)⟩)⟩,
        fun r mem r' mem' _ _ _ _ => few r mem r' mem', .same rfl fun e stored deferred => absurd deferred (token e stored)⟩
      due := drainOps_due
      mine := nofun, inv := real.store, distinct := .nil, absent := nofun, enters := nofun, kept := fun _ _ _ => rfl
      grows := Nat.le_refl _, numbered := nofun, paths := .of rfl rfl, noted := fun _ now => .inl now, chosen := nofun
      booked := .silent rfl, fresh := nofun
      drives := .none (.of (x := x) rfl rfl) (fun _ => False.elim) nofun }

end DispatchProof.HostArm
