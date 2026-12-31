import Proof.Dispatch.OnSpec.SwiftStates

/-! # The steps of a Swift receiver in a whole run

`swift_segment` is about data at the receiver, and `swift_drained` about the timer that empties its receive buffer. Each
says that the step of the shipped engine is the one of `Swift/Spec.lean`, on the state that the run has.

A concrete case is checked for data only ([SwiftFirst.lean](SwiftFirst.lean)). None is checked for the drain. -/

namespace DispatchProof.OnSpec

open Aeneas Aeneas.Std Result RustTime DaysExecutor DispatchSpec EventProof FelProof.Live
open Model Completion SwitchArm HostArm Assembly
open SwiftProof (RingInv receiverConfigOf receiverStateOf feedbackHeaderOf dataHeaderOf ackMetaValidNat)

attribute [local simp] core.result.Result.Insts.CoreOpsTry.branch
  core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual

/-- The image gave the receiver `r` its configuration. -/
def Listed (net : image.SimulationImage) (r : image.SwiftReceiverState) : Prop :=
  ∃ s ∈ net.host_states.val, ∃ r₀ ∈ (receiversOf s).swift, setup r = setup r₀

/-- **The packet `d` is the answer of the specification**: an ACK, a NACK or a resource NACK with this header, on the way
    back. It has no departure time yet. -/
def Answer (flow : event.FlowId) (size : U64) (d : image.PacketDescriptor) (h : SwiftSpec.FeedbackHeader) : Prop :=
  d.flow = flow ∧ d.size_bytes = size ∧ d.ecn_marked = false ∧
    ∃ said header, Into.SwiftSays d.kind said header ∧ ackMetaValidNat header.meta.val = true ∧ feedbackHeaderOf said header = h

/-- **The answer wakes the transmitter** if no packet is in service and no wake-up is pending. -/
def rouses (input : RoleState Rows .host) (answer : Option image.PacketDescriptor) : Bool :=
  answer.isSome && input.committedService.isEmpty && !input.privateState.wake

/-- An answer has the next packet number of its host, and the counter of the host moves by one. Without an answer the counter stays. -/
def AnswerIssued (node : event.NodeId) (count next next' : U64) : Option event.PayloadId → Prop
  | none => next' = next
  | some id => id.val = idOf count.val node.val next.val ∧ next'.val = next.val + 1

/-- **Data at a Swift receiver.** `onData` is the step of the specification: it reserves the receive buffer or refuses,
    it moves the frontier, and it says what the answer is. The answer joins the queue at once, and the step arms the
    drain timer of the specification. No sender changes. The receiver keeps its reservations in a ring: `receiverStateOf` reads them in their
    order. The place in the ring where they begin and the unused places are left out. The length of the ring is fixed by the configuration in each
    state of a run (`Ringed`). -/
def SwiftSegment (net : image.SimulationImage) (content : Nat → Nat → Option Content) (a : Raw) (mark : Bool) (seq : Nat) (input : RoleState Rows .host)
    (res : TransitionResult Rows .host) : Prop :=
  let st := input.privateState.rest.state
  ∃ (packet : image.PacketDescriptor) (header : image.SwiftDataHeader) (rs : image.SwiftHostReceivers) (position : Usize)
    (r r' : image.SwiftReceiverState) (sr : SwiftSpec.ReceiverStepResult) (answer : Option image.PacketDescriptor) (due : Option U64)
    (count total next sourced : U64),
    Brings content a packet ∧ packet.kind = .SwiftData header ∧ st.swift_receivers = some rs ∧
    rs.receivers.val[position.val]? = some r ∧ r.flow = packet.flow ∧ Listed net r ∧
    SwiftSpec.onData (receiverConfigOf r) (receiverStateOf r) net.stop_time_ns.val a.key.time_ns.val packet.size_bytes.val
      (dataHeaderOf header) = .ok sr ∧
    receiverStateOf r' = sr.state ∧ setup r' = setup r ∧
    Option.Rel (Answer packet.flow r.ack_size_bytes) answer sr.feedback ∧ due.map (·.val) = sr.drainTimerNs ∧
    count.val = net.nodes.val.length ∧ AnswerIssued a.target count st.next_payload_seq next (answer.map (·.id)) ∧
    total.val = st.received_packets.val + 1 ∧ sourced.val = st.sourced_packets.val + answer.toList.length ∧
    Follows input a mark seq { settles input a { st with
        swift_receivers := some { rs with receivers := rs.receivers.set position r' }, received_packets := total
        next_payload_seq := next, sourced_packets := sourced } (input.privateState.wake || rouses input answer) (answer.map (·, rouses input answer))
        (ends := some .Delivered) with
      ops := HostArm.wakes a (answer.map (·, rouses input answer)) ++ drainOps a.target r.drain_timer_payload due } res

open Sizes in
/-- The step that names a packet counts it. -/
private theorem allocates_one {node : event.NodeId} {count next sourced : U64} :
    Sizes.Holds (scalar.swift.allocate node count next sourced) fun res => ∀ id, res.1 = .Ok id → res.2.2.val = sourced.val + 1 := by
  unfold scalar.swift.allocate
  unwind
  all_goals intro id eq
  all_goals first
    | (simp at eq; done)
    | (cases eq
       rename_i grown _ room _ _ one
       cases present one room
       simpa using plus (Completion.same grown))

/-- **The step of the receiver**: its state, its answer and its drain timer are those of `onData`. -/
theorem swift_takes {node : event.NodeId} {count stop received next sourced received' next' sourced' : U64}
    {a : Raw} {packet : image.PacketDescriptor} {header : image.SwiftDataHeader} {full idle pending wake : Bool}
    {r r' : image.SwiftReceiverState} {out : scalar.swift.DataOut} (usual : RingInv r)
    (run : scalar.swift.receive_data node count a packet header stop full r received next sourced idle pending =
      ok (.Ok out, r', received', next', sourced', wake)) :
    ∃ sr, SwiftSpec.onData (receiverConfigOf r) (receiverStateOf r) stop.val a.key.time_ns.val packet.size_bytes.val (dataHeaderOf header) =
        .ok sr ∧ receiverStateOf r' = sr.state ∧ Option.Rel (Answer packet.flow r.ack_size_bytes) out.reply sr.feedback ∧
      out.drain_timer_ns.map (·.val) = sr.drainTimerNs ∧ out.drain_token = r.drain_timer_payload ∧
      AnswerIssued node count next next' (out.reply.map (·.id)) ∧ received'.val = received.val + 1 ∧
      sourced'.val = sourced.val + out.reply.toList.length ∧ out.schedule_ready = (out.reply.isSome && idle && !pending) ∧
      wake = (pending || out.schedule_ready) := by
  have ⟨fixed, token, issued⟩ := swift_received run
  replace issued : AnswerIssued node count next next' (out.reply.map (·.id)) := by
    revert issued
    cases out.reply with
    | none => exact _root_.id
    | some f => exact fun it => ⟨it.1, it.2.1⟩
  have size : r'.ack_size_bytes = r.ack_size_bytes := congrArg (·.2.1) fixed
  have run := swift_received_plain run
  obtain ⟨reply, ready, drain, token', record⟩ := out
  obtain ⟨res, r2, step, refines⟩ := SwiftProof.on_data_refines r stop a.key.time_ns packet.size_bytes header usual
  rw [on_data_shared] at step
  unfold scalar.swift.receive_data at run
  rw [step, bind_ok] at run
  simp only [uncurry] at run
  cases res with
  | Err e =>
    simp only [core.result.Result.map_err] at run
    obtain ⟨_, eq, run⟩ := bound run
    obtain ⟨_, _, eq⟩ := bound eq
    cases same eq
    simp at run
  | Ok took =>
  simp only [core.result.Result.map_err, core.result.Result.Insts.CoreOpsTry.branch, bind_ok, lift] at run
  split at refines
  · rename_i o sr ok' spec
    cases ok'
    obtain ⟨state, -, -, timer, answer, inv⟩ := refines
    refine ⟨sr, spec, ?_⟩
    obtain ⟨r4, counts, run⟩ := bound run
    cases r4 with
    | Err e => simp at run
    | Ok total =>
    have counted : total.val = received.val + 1 := by
      cases sum : U64.checked_add received 1#u64 with
      | none => rw [sum] at counts; simp [core.option.Option.ok_or] at counts
      | some t =>
        rw [sum] at counts
        cases same counts
        have := U64.checked_add_bv_spec received 1#u64
        rw [sum] at this
        simpa using this.2.1
    simp only [bind_ok] at run
    cases word : took.feedback with
    | none =>
      simp only [word, Bool.false_eq_true, ite_false] at run answer
      obtain ⟨level, _, run⟩ := bound run
      cases same run
      refine ⟨state, ?_, timer, token, issued, counted, rfl, rfl, by simp⟩
      cases said : sr.feedback with
      | none => exact .none
      | some _ => rw [said] at answer; exact answer.elim
    | some fb =>
      simp only [word, Bool.false_eq_true, ite_false] at run answer
      obtain ⟨⟨r5, n1, s1⟩, alloc, run⟩ := bound run
      simp only [uncurry] at run
      cases r5 with
      | Err e => simp at run
      | Ok id =>
      have one := allocates_one _ alloc _ rfl
      simp only [bind_ok] at run
      obtain ⟨f, made, run⟩ := bound run
      obtain ⟨ready, wakes, run⟩ := bound run
      obtain ⟨_, pends, run⟩ := bound run
      obtain ⟨_, _, run⟩ := bound run
      have ready' : ready = (idle && !pending) := by cases idle <;> cases pending <;> simpa using (same wakes).symm
      cases same run
      refine ⟨state, ?_, timer, token, issued, counted, one, by simpa using ready',
        by cases ready <;> simpa using (same pends).symm⟩
      cases said : sr.feedback with
      | none => rw [said] at answer; exact answer.elim
      | some h =>
        rw [said] at answer
        refine .some ?_
        unfold scalar.swift.feedback_packet at made
        split at made <;> (rename_i word'; cases same made; refine ⟨rfl, size, rfl, fb.kind, fb.header, ?_, answer.1, answer.2⟩; rw [word']; rfl)
  · rename_i no _; cases no
  · exact refines.elim

variable {net : image.SimulationImage} {content : Nat → Nat → Option Content} {a : Raw} {mark : Bool} {seq : Nat} {id slot : Nat}
  {input : RoleState Rows .host} {res : TransitionResult Rows .host}

private theorem listed {k : HostArm.Kept} {rs : image.SwiftHostReceivers} {position : Usize} {r : image.SwiftReceiverState}
    (all : Rings net k) (has : k.state.swift_receivers = some rs) (here : rs.receivers.val[position.val]? = some r) :
    RingInv r ∧ Listed net r :=
  all r (by simpa [receiversOf, has] using List.mem_of_getElem? here)

/-- **Each data packet at a Swift receiver is a step of the specification.** -/
theorem swift_segment {plan : Plan HostArm.Kept} {timer : Option ArmedTimer} (now : OccursAt net slot input.privateState.rest)
    (all : Rings net input.privateState.rest) (does : swiftDataReplies content .host input a plan timer) (follows : Follows input a mark seq plan res timer) :
    SwiftSegment net content a mark seq input res := by
  obtain ⟨packet, header, rs, position, r, r', count, busy, out, total, next, sourced, wake, brought, kind, has, found, here, size, serves, step,
    rfl, rfl⟩ := does
  obtain ⟨inv, config⟩ := listed all has here
  have fixed := received_setup step
  obtain ⟨sr, spec, state, answer, due, token, issued, counted, one, ready, wakes⟩ := swift_takes inv step
  rw [now.occurs.image] at spec size
  have ready : out.schedule_ready = rouses input out.reply := by
    rw [ready, rouses, ← serves]; cases busy <;> rfl
  rw [token, wakes, ready] at follows
  have named : r.flow = packet.flow := by
    obtain ⟨r0, there, called⟩ := position_flow found
    obtain rfl : r0 = r := Option.some.inj (there.symm.trans here)
    exact Result.ok_injective called
  exact ⟨packet, header, rs, position, r, r', sr, out.reply, out.drain_timer_ns, count, total, next, sourced,
    brought, kind, has, here, named, config, spec, state, fixed, answer, due, size, issued, counted, one, follows⟩

/-- **The drain timer of a Swift receiver.** `token` is the flow of the packet that the timer carries. `onDrain` is the step of the specification:
    the oldest reservation leaves the receive buffer, and the next drain timer is armed. The host sends nothing else, and nothing else changes. The same parts of
    the ring are left out as in `SwiftSegment`. -/
def SwiftDrained (net : image.SimulationImage) (token : Nat) (a : Raw) (mark : Bool) (seq : Nat) (input : RoleState Rows .host)
    (res : TransitionResult Rows .host) : Prop :=
  let k := input.privateState.rest
  ∃ (rs : image.SwiftHostReceivers) (position : Usize) (r r' : image.SwiftReceiverState) (sr : SwiftSpec.DrainStepResult) (due : Option U64),
    k.state.swift_receivers = some rs ∧ rs.receivers.val[position.val]? = some r ∧ r.flow.val = token ∧ r.drain_timer_payload = a.payload ∧
    Listed net r ∧ SwiftSpec.onDrain (receiverConfigOf r) (receiverStateOf r) net.stop_time_ns.val a.key.time_ns.val = .ok sr ∧
    receiverStateOf r' = sr.state ∧ setup r' = setup r ∧ due.map (·.val) = sr.nextDrainTimerNs ∧
    Follows input a mark seq { still input { k with state := { k.state with swift_receivers := some { rs with receivers := rs.receivers.set position r' } } } with
      ops := drainOps a.target a.payload due } res

/-- **Each drain timer is a step of the specification.** -/
theorem swift_drained {flow : event.FlowId} {token : Nat} {b : Born} (own : flow.val = token) (now : OccursAt net slot input.privateState.rest)
    (all : Rings net input.privateState.rest) (does : DrainTicks flow input.privateState.rest a b)
    (follows : Follows input a mark seq (tickPlan input a none b none) res) : SwiftDrained net token a mark seq input res := by
  obtain ⟨rs, position, r, r', due, has, found, here, token, step, rfl⟩ := does
  obtain ⟨inv, config⟩ := listed all has here
  obtain ⟨sr, spec, state, due', _⟩ := drain_spec inv step
  have still : ∀ {i : Option stage_index.HostStageSlot}, reindex i none = i := by intro i; cases i <;> rfl
  have named : r.flow = flow := by
    obtain ⟨r0, there, called⟩ := position_flow found
    obtain rfl : r0 = r := Option.some.inj (there.symm.trans here)
    exact Result.ok_injective called
  rw [now.occurs.image] at spec
  refine ⟨rs, position, r, r', sr, due, has, here, by rw [named]; exact own, token, config, spec, state, on_drain_setup _ step, due',
    follows.state.trans ?_, follows.sends, follows.cancels⟩
  have quiet : (drainOps a.target a.payload due).any waking = false := by cases due <;> rfl
  simp [follow, OnSpec.still, HostArm.tickPlan, HostArm.joining, HostArm.line, quiet, still, Join.marks, moved]

end DispatchProof.OnSpec
