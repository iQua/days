import Proof.Dispatch.OnSpec.HostStands
import Proof.Dispatch.OnSpec.State
import Proof.Dispatch.SelectiveData
import Proof.Selective.Receiver
import Proof.Selective.Send
import Proof.Dispatch.AnswerCase
import Proof.Dispatch.ReceiverLaws

/-! # RoCE data at a receiver with selective recovery

`Received` says that the reaction of the receiver is the one of the specification: it keeps each packet inside its window, moves
its frontier over the packets without a gap, and answers with the bitmap of what it holds. -/

namespace DispatchProof.OnSpec

open Aeneas Aeneas.Std Result RustTime DaysExecutor DispatchSpec EventProof FelProof.Live
open Model Completion SwitchArm HostArm Assembly
open SelectiveSpec SelectiveProof

/-- **The reaction of the receiver `r` to a data packet**, for each configuration with the packet size, the length of the message
    and the window of the receiver. Nothing else of the receiver changes, and `expected_psn` is the frontier in bytes. -/
def Received (r : roce_selective.RoceSelectiveReceiverState) (packet : image.PacketDescriptor) (header : image.RoceDataHeader)
    (arrival : scalar.selective.SelectiveArrival) (r' : roce_selective.RoceSelectiveReceiverState) : Prop :=
  r' = { r with expected_ord := r'.expected_ord, expected_psn := r'.expected_psn, high_ord := r'.high_ord, received := r'.received } ∧
  r'.expected_psn.val = frontierBytes r.mtu_bytes.val r.total_bytes.val r'.expected_ord.val ∧
  ∀ c : Config, c.sender.mtuBytes = r.mtu_bytes.val → c.sender.totalBytes = r.total_bytes.val → c.reorderPackets = r.reorder_packets.val →
    ∃ out, onData c (receiverState r) ⟨header.psn.val, packet.size_bytes.val, packet.ecn_marked⟩ = some out ∧
      receiverState r' = out.state ∧ receiverAction arrival.outcome.action = out.action ∧
      arrival.outcome.frontier_advance.val = out.frontierAdvance ∧
      match arrival.outcome.reply, out.reply with
      | none, none => True
      | some h, some a => ackMatches out.state.expectedOrd h a
      | _, _ => False

/-- **What a packet leaves of the receiver**: its flow, its message, its window and the size of its answers. -/
theorem arrive_keeps {r r' : roce_selective.RoceSelectiveReceiverState} {packet : image.PacketDescriptor} {header : image.RoceDataHeader}
    {arrival : scalar.selective.SelectiveArrival} (run : scalar.selective.arrive r packet header = ok (.Ok arrival, r')) :
    r' = { r with expected_ord := r'.expected_ord, expected_psn := r'.expected_psn, high_ord := r'.high_ord, received := r'.received } := by
  refine (?_ : Sizes.Holds _ fun v : core.result.Result scalar.selective.SelectiveArrival scalar.ExecutionError ×
    roce_selective.RoceSelectiveReceiverState => v.2 = { r with expected_ord := v.2.expected_ord, expected_psn := v.2.expected_psn, high_ord := v.2.high_ord, received := v.2.received }) _ run
  unfold scalar.selective.arrive
  refine Sizes.Holds.bind fun _ _ => Sizes.Holds.bind fun _ _ => Sizes.Holds.bind fun _ _ => Sizes.Holds.bind fun v receive => ?_
  have kept : v.2 = { r with expected_ord := v.2.expected_ord, expected_psn := v.2.expected_psn, high_ord := v.2.high_ord, received := v.2.received } := by
    refine (?_ : Sizes.Holds _ fun v : Option roce_selective.SelectiveReceiveOutcome × roce_selective.RoceSelectiveReceiverState =>
      v.2 = { r with expected_ord := v.2.expected_ord, expected_psn := v.2.expected_psn, high_ord := v.2.high_ord, received := v.2.received }) _ receive
    unfold roce_selective.receive_selective
    follow
    all_goals rfl
  follow
  all_goals exact kept

theorem arrive_received {r r' : roce_selective.RoceSelectiveReceiverState} {packet : image.PacketDescriptor} {header : image.RoceDataHeader}
    {arrival : scalar.selective.SelectiveArrival} (inv : ReceiverInv r) (data : packet.kind = .RoceData header)
    (run : scalar.selective.arrive r packet header = ok (.Ok arrival, r')) : Received r packet header arrival r' ∧ ReceiverInv r' := by
  have keeps := arrive_keeps run
  unfold scalar.selective.arrive at run
  obtain ⟨_, _, run⟩ := bound run
  obtain ⟨point, code, run⟩ := bound run
  obtain ⟨ce, mark, run⟩ := bound run
  obtain ⟨⟨o, r1⟩, receive, run⟩ := bound run
  obtain rfl : packet.ecn_marked = ce := by
    unfold image.PacketDescriptor.ecn_codepoint at code
    cases marked : packet.ecn_marked <;> simp [marked, data, image.PacketKind.is_data] at code <;> subst code <;>
      simpa [image.EcnCodepoint.Insts.CoreCmpPartialEqEcnCodepoint.eq, image.EcnCodepoint.read_discriminant] using mark
  cases o with
  | none => simp [core.option.Option.ok_or, core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at run
  | some o =>
  simp only [core.option.Option.ok_or, core.result.Result.Insts.CoreOpsTry.branch, bind_ok, uncurry] at run
  cases same run
  have all : ∀ c : Config, c.sender.mtuBytes = r.mtu_bytes.val → c.sender.totalBytes = r.total_bytes.val →
      c.reorderPackets = r.reorder_packets.val → ReceiverInv r' ∧
        ∃ out, onData c (receiverState r) ⟨header.psn.val, packet.size_bytes.val, packet.ecn_marked⟩ = some out ∧
          receiverState r' = out.state ∧ receiverAction o.action = out.action ∧ o.frontier_advance.val = out.frontierAdvance ∧
          match o.reply, out.reply with
          | none, none => True
          | some h, some a => ackMatches out.state.expectedOrd h a
          | _, _ => False := fun c mtu total reorder => by
    obtain ⟨out, r2, run, spec⟩ := receive_selective_refines mtu total reorder inv header.psn packet.size_bytes packet.ecn_marked
    have eq := same (receive.symm.trans run)
    simp only [Prod.mk.injEq] at eq
    obtain ⟨rfl, rfl⟩ := eq
    split at spec
    · rename_i eq; cases eq
    · rename_i res out here eq
      obtain rfl := Option.some.inj eq
      obtain ⟨inv, _, state, action, advance, reply⟩ := spec
      exact ⟨inv, res, here, state, action, advance, reply⟩
    · exact spec.elim
  refine (fun good => ⟨⟨keeps, ?_, fun c mtu total reorder => (all c mtu total reorder).2⟩, good⟩) (all ⟨⟨r.mtu_bytes.val, r.total_bytes.val, 0, 0, 0, false, 0, 0, .none⟩, 0, r.reorder_packets.val, 0⟩
    rfl rfl rfl).1
  have bytes := good.2.2.2.2.2.2.2.1
  rw [keeps] at bytes
  exact bytes

/-- **The answer of the receiver.** The host counts the packet. An answer gets the next id of the host, carries the header that the
    receiver made, and wakes a transmitter that is idle. -/
def SelectiveAnswered (node : event.NodeId) (count : U64) (r : roce_selective.RoceSelectiveReceiverState)
    (arrival : scalar.selective.SelectiveArrival) (idle pending : Bool) (received next sourced received' next' sourced' : U64)
    (answer : Option scalar.selective.SelectiveFeedback) (ready pending' : Bool) : Prop :=
  received'.val = received.val + 1 ∧ pending' = (pending || ready) ∧
  match arrival.outcome.reply with
  | none => answer = none ∧ ready = false ∧ next' = next ∧ sourced' = sourced
  | some header => ∃ id, RoceProof.freshPayload node count next sourced id next' sourced' ∧ answer = some ⟨id, r.ack_size_bytes, header⟩ ∧
      ready = (idle && !pending)

theorem selective_answered {node : event.NodeId} {count : U64} {key : event.EventKey} {packet : image.PacketDescriptor}
    {header : image.RoceDataHeader} {r : roce_selective.RoceSelectiveReceiverState} {arrival : scalar.selective.SelectiveArrival}
    {idle pending : Bool} {received next sourced received' next' sourced' : U64} {answer : Option scalar.selective.SelectiveFeedback}
    {ready pending' : Bool} (run : scalar.selective.answer node count key packet header r arrival received next sourced idle pending false =
      ok (.Ok (answer, ready, none), received', next', sourced', pending')) :
    SelectiveAnswered node count r arrival idle pending received next sourced received' next' sourced' answer ready pending' := by
  unfold scalar.selective.answer at run
  obtain ⟨o, add, run⟩ := bound run
  cases same add
  cases more : U64.checked_add received 1#u64 with
  | none => rw [more] at run; simp [core.option.Option.ok_or, core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at run
  | some total =>
  have grown := Sizes.plus more
  rw [more] at run
  simp only [core.option.Option.ok_or, core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at run
  obtain ⟨_, _, run⟩ := bound run
  obtain ⟨_, _, run⟩ := bound run
  unfold SelectiveAnswered
  cases reply : arrival.outcome.reply with
  | none =>
    simp only [reply, Bool.false_eq_true, ite_false] at run
    cases same run
    exact ⟨grown, by simp, rfl, rfl, rfl, rfl⟩
  | some h =>
    simp only [reply] at run
    obtain ⟨⟨r1, n1, s1⟩, issue, run⟩ := bound run
    cases r1 with
    | Err e => simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at run
    | Ok id =>
    simp only [uncurry, bind_ok, Bool.false_eq_true, ite_false] at run
    have fresh : RoceProof.freshPayload node count next sourced id n1 s1 := by
      obtain ⟨_, _, _, issue', fresh⟩ := allocate_cases node count next sourced
      cases same (issue.symm.trans issue')
      exact fresh id rfl
    cases idle <;> cases pending <;> simp at run <;> obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := run <;>
      exact ⟨grown, rfl, id, fresh, rfl, rfl⟩

/-- **RoCE data at a receiver with selective recovery.** `Received` is the step of the specification. `SelectiveAnswered` gives the
    answer an id and counts it, and `Returned` is the packet that carries it. No other receiver and no sender changes. `index` is the
    look-up table of the stages, as in `RoceData`. -/
def SelectiveSegment (net : image.SimulationImage) (content : Nat → Nat → Option Content) (a : Raw) (mark : Bool) (seq : Nat)
    (input : RoleState Rows .host) (res : TransitionResult Rows .host) : Prop :=
  let st := input.privateState.rest.state
  ∃ (packet : image.PacketDescriptor) (header : image.RoceDataHeader) (sel : roce_selective.HostSelectiveRoceState) (position : Usize)
    (r r' : roce_selective.RoceSelectiveReceiverState) (count total next sourced : U64) (idle : Bool)
    (arrival : scalar.selective.SelectiveArrival) (answer : Option scalar.selective.SelectiveFeedback) (ready wake : Bool)
    (out : Option (image.PacketDescriptor × Bool)) (index : Option stage_index.HostStageSlot) (first plan : Plan HostArm.Kept),
    Brings content a packet ∧ packet.kind = .RoceData header ∧ st.roce_selective = some sel ∧
    sel.receivers.val[position.val]? = some r ∧ r.flow = packet.flow ∧ count.val = net.nodes.val.length ∧
    (idle = true ↔ input.committedService = []) ∧ Received r packet header arrival r' ∧
    SelectiveAnswered a.target count r' arrival idle input.privateState.wake st.received_packets st.next_payload_seq st.sourced_packets
      total next sourced answer ready wake ∧ HostArm.Returned packet ready answer out ∧
    first = settles input a { st with
      roce_selective := some { sel with receivers := sel.receivers.set position r' }, received_packets := total, next_payload_seq := next
      sourced_packets := sourced } wake out (ends := some .Delivered) ∧
    plan = { first with rest := { first.rest with index := index } } ∧
    Follows input a mark seq plan res

/-- **Each RoCE data packet at a receiver with selective recovery is a step of the specification**, in a run without stages. -/
theorem selective_segment {net : image.SimulationImage} {content : Nat → Nat → Option Content} {a : Raw} {mark : Bool} {seq : Nat} {slot : Nat}
    {input : RoleState Rows .host} {plan : Plan HostArm.Kept} {timer : Option ArmedTimer} {res : TransitionResult Rows .host}
    (flat : Unstaged net) (now : OccursAt net slot input.privateState.rest)
    (good : ∀ state, input.privateState.rest.state.roce_selective = some state → ∀ p ∈ state.receivers.val, ReceiverInv p)
    (does : selectiveDataReplies content .host input a plan timer) (follows : Follows input a mark seq plan res timer) :
    SelectiveSegment net content a mark seq input res := by
  obtain ⟨packet, header, sel, position, r, r', count, busy, arrival, answer, ready, total, next, sourced, wake, out, i, ms, c, first,
    brought, kind, has, chosen, size, serves, arrive, respond, returned, index, rfl, arrived, rfl, rfl⟩ := does
  obtain ⟨rfl, index', rfl⟩ := unstaged_arrived (now.unstaged flat) rfl arrived
  rw [withStarts_indexed rfl] at follows
  rw [now.occurs.image] at size
  refine ⟨packet, header, sel, position, r, r', count, total, next, sourced, busy.isNone, arrival, answer, ready, wake, out, _, _, _, brought,
    kind, has, chosen.2, ?_, size, ?_, (arrive_received (good sel has r (List.mem_of_getElem? chosen.2)) kind arrive).1,
    selective_answered respond, returned, rfl, rfl, follows⟩
  · obtain ⟨t, here, named⟩ := position_flow chosen.1
    cases Option.some.inj (chosen.2.symm.trans here)
    exact same named
  · rw [← serves]; cases busy <;> simp

end DispatchProof.OnSpec
