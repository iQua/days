import Proof.Dispatch.SwiftDrain
import Proof.Dispatch.SwiftRoutes
import Proof.Dispatch.Paces
import Proof.Dispatch.RoceArrival

/-! # The two timers of Swift, in the plan of the pacing timers

A Swift pair ticks like the other queue pairs: `PairTicks` covers it, so it is the case `pair` of
`Paced`. A Swift receiver has a timer of its own, the drain timer. `SwiftPaces` is the plan with
both. `swift_turn` shows that each of the two shipped handlers is a turn with this plan. -/

namespace DispatchProof.HostArm

open Aeneas Aeneas.Std Result RustTime DaysExecutor DispatchSpec EventProof FelProof.Live
open Model Completion SwitchArm
open SourceTick hiding Children

variable {sentBits : SentBits}

/-- No sender of this host has the flow. -/
def Kept.silent (k : Kept) (flow : event.FlowId) : Prop :=
  ∀ {position : Usize} {g}, k.finds flow (some position) → k.state.generators.val[position.val]? = some g → False

/-- **One tick of a host in a run with Swift.** The timer of a pair and the drain timer of a receiver
    have packets of the same kind. They differ in who has the flow. -/
inductive SwiftPaced (image : SimulationImage (family (Role Kept))) (timed : Nat → Option Content) (st : Source) (a : Raw) :
    Option RustTime.image.PacketDescriptor → Born → Option stage_index.HostStageSlot → Prop
  | sender {own b mark} (does : Paced false image timed st a own b mark) : SwiftPaced image timed st a own b mark
  | drain {flow b} (token : ¬Deferred (image.packetIdentity a.payload.val).kind)
      (named : flow.val = (image.packetIdentity a.payload.val).flow) (silent : st.privateState.rest.silent flow)
      (does : DrainTicks flow st.privateState.rest a b) : SwiftPaced image timed st a none b none

/-- A flow without a sender has no tick of a sender. -/
private theorem undrained {HPCC : Bool} {image : SimulationImage (family (Role Kept))} {timed : Nat → Option Content} {st : Source}
    {a : Raw} {flow : event.FlowId} {own : Option RustTime.image.PacketDescriptor} {b : Born} {mark : Option stage_index.HostStageSlot}
    (token : ¬Deferred (image.packetIdentity a.payload.val).kind) (named : flow.val = (image.packetIdentity a.payload.val).flow)
    (silent : st.privateState.rest.silent flow) (does : Paced HPCC image timed st a own b mark) : False := by
  cases does with
  | pair _ named' does =>
    obtain rfl := UScalar.eq_of_val_eq (named.trans named'.symm)
    obtain ⟨_, _, _, _, _, _, _, _, _, _, finds, at', _⟩ := does
    exact silent finds at'
  | source carries => exact token carries
  | alone carries => exact token carries
  | compute carries => exact token carries
  | message carries => exact token carries

theorem SwiftPaced.once {image : SimulationImage (family (Role Kept))} {timed : Nat → Option Content} {st : Source} {a : Raw}
    {own own' : Option RustTime.image.PacketDescriptor} {b b' : Born} {mark mark' : Option stage_index.HostStageSlot}
    (one : SwiftPaced image timed st a own b mark) (two : SwiftPaced image timed st a own' b' mark') :
    own = own' ∧ b = b' ∧ mark = mark' := by
  cases one with
  | sender does =>
    cases two with
    | sender does' => exact does.once does'
    | drain token named silent => exact (undrained token named silent does).elim
  | drain token named silent does =>
    cases two with
    | sender does' => exact (undrained token named silent does').elim
    | drain _ named' _ does' =>
      obtain rfl := UScalar.eq_of_val_eq (named.trans named'.symm)
      exact ⟨rfl, does.once does', rfl⟩

/-- **The plan of the pacing timers in a run with Swift.** -/
def SwiftPaces (image : SimulationImage (family (Role Kept))) (timed : Nat → Option Content) : Plans (Role Kept)
  | .switch, _, _, _ => False
  | .host, st, a, plan => ∃ own b mark, SwiftPaced image timed st a own b mark ∧ plan = takes st a own b mark

theorem SwiftPaces.once {image : SimulationImage (family (Role Kept))} {timed : Nat → Option Content} {k : NodeKind}
    {st : RoleState (family (Role Kept)) k} {a : Raw} {plan plan' : Plan (Role Kept k)}
    (one : SwiftPaces image timed k st a plan) (two : SwiftPaces image timed k st a plan') : plan = plan' := by
  cases k with
  | switch => exact one.elim
  | host =>
    obtain ⟨own, b, mark, does, rfl⟩ := one
    obtain ⟨own', b', mark', does', rfl⟩ := two
    obtain ⟨rfl, rfl, rfl⟩ := does.once does'
    rfl

/-- **No host sends the flow of its own Swift receiver.** It is a fact about the image. -/
def OneSided (net : RustTime.image.SimulationImage) : Prop :=
  ∀ h ∈ net.host_states.val, ∀ r ∈ (receiversOf h).swift, ∀ g ∈ h.generators.val, g.flow ≠ r.flow

/-- No call changes the flow of a sender or a receiver. -/
theorem OneSided.here {net : RustTime.image.SimulationImage} {x : Rust} (apart : OneSided net) (still : Still net x) {slot : Nat}
    {h : RustTime.image.HostState} (at' : (states x.hosts)[slot]? = some h) {r : RustTime.image.SwiftReceiverState}
    (receiver : r ∈ (receiversOf h).swift) {g : RustTime.image.FlowGeneratorState} (sender : g ∈ h.generators.val) :
    g.flow ≠ r.flow := by
  obtain ⟨h0, first, gens, _⟩ := still.host_at at'
  have replies := congrArg (·[slot]?) still.replies
  simp only [others, List.getElem?_map, List.getElem?_mapIdx, at', first, Option.map_some, Option.some.injEq,
    Receivers.fixed, Prod.mk.injEq, List.cons.injEq, and_true] at replies
  obtain ⟨g0, there, eq⟩ := List.mem_map.mp (gens ▸ List.mem_map_of_mem sender : fixedOf g ∈ h0.generators.val.map fixedOf)
  obtain ⟨r0, there', eq'⟩ := List.mem_map.mp
    (replies.1.2.2.2 ▸ List.mem_map_of_mem receiver : (r.flow, r.ack_size_bytes) ∈ (receiversOf h0).swift.map fun r => (r.flow, r.ack_size_bytes))
  have one : g0.flow = g.flow := congrArg Prod.fst eq
  have two : r0.flow = r.flow := congrArg Prod.fst eq'
  exact one ▸ two ▸ apart h0 (List.mem_of_getElem? first) r0 there' g0 there

/-- A fact about the senders of each host, at one host. -/
private theorem at_slot {P} {x : Rust} (each : Each P x) {slot : Nat} {s : RustTime.image.HostState}
    (host : (states x.hosts)[slot]? = some s) : P s.generators.val
      ⟨s.roce_selective, (indices x.hosts)[slot]?.map fun i => i.index.generators_by_flow, receiversOf s, s.stages.val,
        (indices x.hosts)[slot]?.map fun i => i.index.stage_views,
        (indices x.hosts)[slot]?.map fun i => i.index.receivers_by_flow, s.next_payload_seq.val⟩ :=
  each.at' (slot := slot) (by unfold senders; rw [List.getElem?_map, host]; rfl)
    (by unfold others; rw [List.getElem?_mapIdx, host]; rfl)

/-- **What the shipped dispatcher runs for the two timers of Swift.** -/
def SwiftRuns (x y : Rust) (node : RustTime.image.NodeDescriptor) (a : Raw) (d : RustTime.image.PacketDescriptor)
    (before out : Children) : Prop :=
  d.kind = .SwiftPacingTimer ∧ scalar.host.TransitionState.host_swift_pacing_timer x node a d before = ok (.Ok (), y, out) ∨
  d.kind = .SwiftDrainTimer ∧ scalar.host.TransitionState.host_swift_drain_timer x node a d before = ok (.Ok (), y, out)

/-- **Each of the two Swift timers is a turn with the plan `SwiftPaced`**, and it keeps what the run
    says of the host. These are the obligations of `turn_arm` for this call. -/
theorem swift_turn {image : SimulationImage (family (Role Kept))} {net : RustTime.image.SimulationImage}
    {timed : Nat → Option Content} {x y : Rust} {n : RustTime.image.NodeDescriptor} {a : Raw} {h : RustTime.image.HostState}
    {e : StoreSpec.Entry RustTime.image.PacketDescriptor} {blank out : Children}
    (real : Real (hostStorage sentBits) x) (still : Still net x) (single : Edges.Single net) (apart : OneSided net)
    (owner : n.id = a.target) (low : a.target.val < x.image.nodes.val.length)
    (stateAt : (states x.hosts)[n.state_slot.val]? = some h) (older : Older x a h) (stored : packets x a.payload.val = some e)
    (named : image.packetIdentity a.payload.val =
      ⟨a.payload.val, e.descriptor.flow.val, e.descriptor.size_bytes.val, kindOf e.descriptor.kind⟩)
    (alone : ∀ {p q : Nat} {g g' : RustTime.image.FlowGeneratorState}, h.generators.val[p]? = some g →
      h.generators.val[q]? = some g' → g.flow = g'.flow → p = q)
    (bare : ∀ {p}, p % x.image.nodes.val.length = a.target.val → h.next_payload_seq.val ≤ p / x.image.nodes.val.length → ¬Noted x p)
    (ran : SwiftRuns x y n a e.descriptor blank out) :
    ∃ h' b, (∀ p ∈ b.ids, ∀ e, packets y p = some e → Edges.Fits net (factsOf e.descriptor)) ∧
      Turn false x y n.state_slot.val a h h' none b blank out ∧
      SwiftPaced image timed (hostOf sentBits x n.state_slot.val h) a none b none ∧
      Renewed (rowOf sentBits x n.state_slot.val h).rest (takes (hostOf sentBits x n.state_slot.val h) a none b).rest := by
  have search : ∀ {i : stage_index.HostStageSlot} {position : Usize} {g}, (indices x.hosts)[n.state_slot.val]? = some i →
      stage_index.HostStageIndex.first_generator i.index e.descriptor.flow = ok (some position, i.index) →
      h.generators.val[position.val]? = some g → g.flow = e.descriptor.flow := fun index first at' =>
    at_slot still.finds stateAt (by rw [index]; rfl) (first_position_of first) at'
  have counted := at_slot still.counted stateAt
  have token : kindOf e.descriptor.kind = .rocePacingTimer := by rcases ran with ⟨kind, _⟩ | ⟨kind, _⟩ <;> rw [kind] <;> rfl
  have undeferred : ¬Deferred (image.packetIdentity a.payload.val).kind := by rw [named]; simp [token, Deferred]
  rcases ran with ⟨kind, ran⟩ | ⟨kind, ran⟩
  · obtain ⟨found, look⟩ := record_search_ends h.roce_selective e.descriptor.flow
    obtain ⟨h', b, turn, does, now⟩ := pair_turn (HPCC := false) (S := false) (SPRAY := false) real owner low stateAt older stored (by simp [token, Deferred]) look (.inr (.inl rfl)) search
      ⟨still.choosing, nofun, nofun⟩ bare (.inl rfl) ran
    refine ⟨h', b, fun p inside e now' => ?_, turn, .sender (.pair undeferred (by rw [named]) does), ?_⟩
    · obtain ⟨_, _, at', busy, flow, made⟩ := does.new search counted now p inside e now'
      exact Edges.fits_data still single (l := h.generators.val) (by unfold senders; rw [List.getElem?_map, stateAt]; rfl) at' busy flow made
    · have keep := does
      obtain ⟨_, at0, g0, _, _, _, _, _, _, _, ⟨i0, index0, first0⟩, at', _⟩ := keep
      refine does.renewed (fun {i position} index first {j g} there => ?_) counted
      obtain rfl := Option.some.inj (index0.symm.trans index)
      obtain rfl := Option.some.inj (Prod.mk.inj (same (first0.symm.trans first))).1
      have own := search index0 first0 at'
      exact ⟨fun flow => alone there at' (flow.trans own.symm), fun eq => by
        subst eq; rw [Option.some.inj (there.symm.trans at')]; exact own⟩
  · obtain ⟨h', b, turn, new, _, does⟩ := drain_turn (sentBits := sentBits) real owner stateAt
      (fun e' at' => by obtain rfl := Option.some.inj (at'.symm.trans stored); simp [token, Deferred]) ran
    refine ⟨h', b, by rw [new]; nofun, turn, .drain undeferred (by rw [named]) (fun {position g} finds at' => ?_) does, does.renewed⟩
    obtain ⟨rs, position', r, _, _, has, found, there, _⟩ := does
    obtain ⟨i, index, first⟩ := finds
    have flow := search index first at'
    obtain ⟨r0, there', called⟩ := position_flow found
    obtain rfl : r0 = r := Option.some.inj (there'.symm.trans there)
    have has : h.swift_receivers = some rs := has
    exact apart.here still stateAt (r := r0) (by simp only [receiversOf, has, Option.map_some, Option.getD_some]; exact List.mem_of_getElem? there)
      (List.mem_of_getElem? at') (flow.trans (Result.ok_injective called).symm)

/-- `on_pace` is the pacing step of the Swift specification. -/
theorem on_pace_shared : RustSwift.swift.on_pace = swift.on_pace := by
  with_unfolding_all rfl

/-- **The tick of a Swift pair is the pacing step of the Swift specification**, if the pair is in the usual
    state, and it stays so. `blocked` is the answer of the link. -/
theorem swift_tick_spec {c : scalar.host.pair.Context} {g g' : RustTime.image.FlowGeneratorState} {next seq v sourced : U64}
    {link pfc : Option RustTime.image.HostPfcState} {rows rows' : scalar.host.RoceRows} {step : scalar.host.pair.Tick}
    {q : RustTime.image.SwiftGenerator} (kind : g.kind = .Swift q) (usual : SwiftProof.SenderInv q)
    (run : scalar.host.pair.swift c g next v link rows = ok (.Ok step, g', seq, sourced, pfc, rows')) :
    ∃ blocked q' sr, scalar.swift.link_blocked c.network c.flow q link = ok (.Ok blocked) ∧ g'.kind = .Swift q' ∧
      SwiftSpec.onPace (SwiftProof.senderConfigOf q)
        (SwiftProof.senderStateOf q g.bytes_emitted g.packets_emitted g.next_emission.departure_time_ns g.next_emission.status)
        c.network.stop_time_ns.val c.parent.key.time_ns.val blocked = .ok sr ∧
      SwiftProof.senderConfigOf q' = SwiftProof.senderConfigOf q ∧
      SwiftProof.senderStateOf q' g'.bytes_emitted g'.packets_emitted g'.next_emission.departure_time_ns g'.next_emission.status =
        sr.state ∧
      step.data.isSome = sr.emitted.isSome ∧ step.tick_ns.map (·.val) = sr.paceTimerNs ∧
      step.timer_ns.map (·.val) = sr.rtoTimerNs ∧ SwiftProof.SenderInv q' := by
  obtain ⟨q1, blocked, out, q', kind1, _, gate, pace, rfl, _⟩ := PairTick.swift_ticked run
  obtain rfl : q = q1 := image.FlowGeneratorKind.Swift.inj (kind.symm.trans kind1)
  obtain ⟨res, s', be, pe, nt, st, call, refines⟩ := SwiftProof.on_pace_refines q g.bytes_emitted g.packets_emitted
    g.next_emission.departure_time_ns g.next_emission.status c.network.stop_time_ns c.parent.key.time_ns blocked usual
  rw [on_pace_shared] at call
  have pace := PairTick.swift_pace_plain pace
  unfold scalar.swift.pace at pace
  rw [call, bind_ok] at pace
  simp only [uncurry] at pace
  cases res with
  | Err e =>
    obtain ⟨_, mapped, pace⟩ := bound pace
    obtain ⟨_, _, mapped⟩ := bound mapped
    cases same mapped
    simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at pace
  | Ok sent =>
  simp only [core.result.Result.map_err, core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at pace
  split at refines
  · rename_i _ sr ok' spec
    cases ok'
    obtain ⟨config, state, emitted, tick, timer, inv⟩ := refines
    cases has : sent.emitted with
    | none =>
      rw [has] at pace emitted
      dsimp only at pace
      obtain ⟨_, _, pace⟩ := bound pace
      simp only [Bool.false_eq_true, ite_false] at pace
      have eq := same pace
      simp only [Prod.mk.injEq, core.result.Result.Ok.injEq] at eq
      obtain ⟨rfl', rfl, rfl, rfl, rfl⟩ := eq
      obtain ⟨data, paced, late, record⟩ := out
      cases rfl'
      exact ⟨blocked, s', sr, gate, rfl, spec, config, state, by rw [← emitted]; rfl, tick, timer, inv⟩
    | some e =>
      rw [has] at pace emitted
      dsimp only at pace
      obtain ⟨⟨r2, n1, s1⟩, _, pace⟩ := bound pace
      simp only [uncurry] at pace
      cases r2 with
      | Err e => simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at pace
      | Ok id =>
      simp only [bind_ok] at pace
      obtain ⟨d, _, pace⟩ := bound pace
      obtain ⟨_, _, pace⟩ := bound pace
      simp only [Bool.false_eq_true, ite_false] at pace
      have eq := same pace
      simp only [Prod.mk.injEq, core.result.Result.Ok.injEq] at eq
      obtain ⟨rfl', rfl, rfl, rfl, rfl⟩ := eq
      obtain ⟨data, paced, late, record⟩ := out
      cases rfl'
      exact ⟨blocked, s', sr, gate, rfl, spec, config, state, by rw [← emitted]; rfl, tick, timer, inv⟩
  · rename_i no _; cases no
  · exact refines.elim

/-- What the scheduling results need of this arm. -/
theorem swift_pacing_lawful {image : SimulationImage (family (Role Kept))} {choice : Choice (family (Role Kept))}
    {timed : Nat → Option Content} (machine : MachineState (family (Role Kept))) :
    Lawful image choice (Queues image (SwiftPaces image timed)) :=
  Queues.lawful SwiftPaces.once machine

end DispatchProof.HostArm
