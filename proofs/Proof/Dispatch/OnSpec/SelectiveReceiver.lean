import Proof.Dispatch.OnSpec.Stageless
import Proof.Dispatch.SelectiveData
import Proof.Selective.Receiver
import Proof.Selective.Send
import Proof.Trim.Reply
import Proof.Dispatch.AnswerCase
import Proof.Dispatch.ReceiverLaws

/-! # RoCE data at a receiver with selective recovery

`Received` says that the reaction of the receiver is the one of the specification: it keeps each packet inside its window, moves
its frontier over the packets without a gap, and answers with the bitmap of what it holds. -/

namespace DispatchProof.OnSpec

open Aeneas Aeneas.Std Result RustTime DaysExecutor DispatchSpec EventProof FelProof.Live
open Model Completion SwitchArm HostArm Assembly
open SelectiveSpec SelectiveProof

/-- **The reaction of the receiver `r` to a data packet**, with the packet size, the length of the message and the window of the
    receiver. Nothing else of the receiver changes, and `expected_psn` is the frontier in bytes. -/
def Received (r : roce_selective.RoceSelectiveReceiverState) (packet : image.PacketDescriptor) (header : image.RoceDataHeader)
    (arrival : scalar.selective.SelectiveArrival) (r' : roce_selective.RoceSelectiveReceiverState) : Prop :=
  r' = { r with expected_ord := r'.expected_ord, expected_psn := r'.expected_psn, high_ord := r'.high_ord, received := r'.received } ∧
  r'.expected_psn.val = frontierBytes r.mtu_bytes.val r.total_bytes.val r'.expected_ord.val ∧
  ∃ out, onData r.mtu_bytes.val r.total_bytes.val r.reorder_packets.val (receiverState r)
      ⟨header.psn.val, packet.size_bytes.val, packet.ecn_marked⟩ = some out ∧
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
    cases marked : packet.ecn_marked <;> simp [marked, data, image.PacketKind.travels_forward, image.PacketKind.is_data] at code <;>
      subst code <;>
      simpa [image.EcnCodepoint.Insts.CoreCmpPartialEqEcnCodepoint.eq, image.EcnCodepoint.read_discriminant] using mark
  cases o with
  | none => simp [core.option.Option.ok_or, core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at run
  | some o =>
  simp only [core.option.Option.ok_or, core.result.Result.Insts.CoreOpsTry.branch, bind_ok, uncurry] at run
  cases same run
  let c : Config := ⟨⟨r.mtu_bytes.val, r.total_bytes.val, 0, 0, false, 0, 0, .none⟩, 0, r.reorder_packets.val, 0⟩
  obtain ⟨out, r2, run, spec⟩ := receive_selective_refines (c := c) rfl rfl rfl inv header.psn packet.size_bytes packet.ecn_marked
  have eq := same (receive.symm.trans run)
  simp only [Prod.mk.injEq] at eq
  obtain ⟨rfl, rfl⟩ := eq
  split at spec
  · rename_i eq; cases eq
  swap
  · exact spec.elim
  rename_i res out here eq
  obtain rfl := Option.some.inj eq
  obtain ⟨good, _, state, action, advance, reply⟩ := spec
  refine ⟨⟨keeps, ?_, res, here, state, action, advance, reply⟩, good⟩
  have bytes := good.2.2.2.2.2.2.2.1
  rw [keeps] at bytes
  exact bytes

/-- **The answer of the receiver.** The host counts the packet. An answer gets the next id of the host, carries the header that the
    receiver made, and wakes a transmitter that is idle. -/
def SelectiveAnswered (key : event.EventKey) (packet : image.PacketDescriptor) (data : image.RoceDataHeader)
    (counted counted' : Option U64) (node : event.NodeId) (count : U64) (r : roce_selective.RoceSelectiveReceiverState)
    (arrival : scalar.selective.SelectiveArrival) (idle pending : Bool) (received next sourced received' next' sourced' : U64)
    (answer : Option scalar.selective.SelectiveFeedback) (ready pending' : Bool) : Prop :=
  received'.val = received.val + 1 ∧ pending' = (pending || ready) ∧
  match arrival.outcome.reply with
  | none => answer = none ∧ ready = false ∧ next' = next ∧ sourced' = sourced ∧ counted' = counted
  | some header => ∃ id, RoceProof.freshPayload node count next sourced id next' sourced' ∧
      ∃ kind, answer = some ⟨id, r.ack_size_bytes, kind⟩ ∧ ready = (idle && !pending) ∧
        Packed key packet data r arrival counted counted' header kind

theorem selective_answered {node : event.NodeId} {count : U64} {key : event.EventKey} {packet : image.PacketDescriptor}
    {header : image.RoceDataHeader} {r : roce_selective.RoceSelectiveReceiverState} {arrival : scalar.selective.SelectiveArrival}
    {idle pending : Bool} {received next sourced received' next' sourced' : U64} {answer : Option scalar.selective.SelectiveFeedback}
    {ready pending' : Bool} {counted counted' : Option U64}
    (run : scalar.selective.answer node count key packet header r arrival counted received next sourced idle pending false =
      ok (.Ok (answer, ready, none), counted', received', next', sourced', pending')) :
    SelectiveAnswered key packet header counted counted' node count r arrival idle pending received next sourced received' next' sourced' answer ready pending' := by
  have packed := (answer_packed run).2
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
    exact ⟨grown, by simp, rfl, rfl, rfl, rfl, rfl⟩
  | some h =>
    simp only [reply] at run
    obtain ⟨⟨r1, n1, s1⟩, issue, run⟩ := bound run
    cases r1 with
    | Err e => simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at run
    | Ok id =>
    simp only [uncurry, bind_ok, Bool.false_eq_true, ite_false] at run
    have fresh : RoceProof.freshPayload node count next sourced id n1 s1 := RoceProof.allocated issue
    obtain ⟨w, send, run⟩ := bound run
    obtain ⟨p, keep, run⟩ := bound run
    obtain ⟨⟨_, _, _, kind, _⟩, _, run⟩ := bound run
    simp only [uncurry] at run
    cases same run
    rw [reply] at packed
    cases idle <;> cases pending <;> simp at send <;> subst send <;> simp at keep <;> subst keep <;>
      exact ⟨grown, rfl, id, fresh, kind, rfl, rfl, packed⟩

/-- **RoCE data at a receiver with selective recovery.** `Received` is the step of the specification. `SelectiveAnswered` gives the
    answer an id and counts it, and `Returned` is the packet that carries it. No other receiver and no sender changes. `index` is the
    look-up table of the stages, as in `RoceData`. -/
def SelectiveSegment (net : image.SimulationImage) (content : Nat → Nat → Option Content) (a : Raw) (mark : Bool) (seq : Nat)
    (input : RoleState Rows .host) (res : TransitionResult Rows .host) : Prop :=
  let st := input.privateState.rest.state
  ∃ (packet : image.PacketDescriptor) (header : image.RoceDataHeader) (sel sel' : roce_selective.HostSelectiveRoceState)
    (position : Usize) (counted' : Option U64)
    (r r' : roce_selective.RoceSelectiveReceiverState) (count total next sourced : U64) (idle : Bool)
    (arrival : scalar.selective.SelectiveArrival) (answer : Option scalar.selective.SelectiveFeedback) (ready wake : Bool)
    (out : Option (image.PacketDescriptor × Bool)) (index : Option stage_index.HostStageSlot) (first plan : Plan HostArm.Kept),
    Brings content a packet ∧ packet.kind = .RoceData header ∧ st.roce_selective = some sel ∧
    sel.receivers.val[position.val]? = some r ∧ r.flow = packet.flow ∧ count.val = net.nodes.val.length ∧
    (idle = true ↔ input.committedService = []) ∧ Received r packet header arrival r' ∧
    SelectiveProof.ReceiverPut sel packet.flow (sel.receivers.set position r') counted' sel' ∧
    SelectiveAnswered a.key packet header (SelectiveProof.receivedOf sel packet.flow) counted' a.target count r' arrival idle input.privateState.wake st.received_packets st.next_payload_seq st.sourced_packets
      total next sourced answer ready wake ∧ HostArm.Returned packet ready answer out ∧
    first = settles input a { st with
      roce_selective := some sel', received_packets := total, next_payload_seq := next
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
  obtain ⟨packet, header, counted, counted', back, r, r', count, busy, arrival, answer, ready, total, next, sourced, wake, out, i, ms, c, first,
    brought, kind, look, size, serves, arrive, respond, returned, index, rfl, arrived, rfl, rfl⟩ := does
  obtain ⟨sel, position, has, chosen, rfl, put⟩ := selective_lent look
  obtain ⟨sel', wrote, updated⟩ := put r' counted' (answer_packed respond).1
  obtain ⟨rfl, index', rfl⟩ := unstaged_arrived (now.unstaged flat) rfl arrived
  rw [withStarts_indexed rfl] at follows
  rw [now.occurs.image] at size
  refine ⟨packet, header, sel, sel', position, counted', r, r', count, total, next, sourced, busy.isNone, arrival, answer, ready, wake, out, _, _, _, brought,
    kind, has, chosen.2, ?_, size, ?_, (arrive_received (good sel has r (List.mem_of_getElem? chosen.2)) kind arrive).1,
    updated, selective_answered respond, returned, by rw [wrote], rfl, follows⟩
  · obtain ⟨t, here, named⟩ := position_flow chosen.1
    cases Option.some.inj (chosen.2.symm.trans here)
    exact same named
  · rw [← serves]; cases busy <;> simp

/-! ## The header of a cut packet -/

/-- The NACK names the original attempt. Its byte count is the size before cutting, as a 32-bit field. -/
def NamesAttempt (r : roce_selective.RoceSelectiveReceiverState) (header : image.RoceTrimmedHeader)
    (choice : Option Nat) (h : image.RoceSelectiveNackHeader) (n : TrimSpec.Nack) : Prop :=
  TrimProof.Says r.mtu_bytes.val h n ∧ n.choice = choice ∧ h.echoed_sent_time_ns = header.sent_time_ns ∧
    h.acknowledged_bytes.val = sizeOfOrd r.mtu_bytes.val r.total_bytes.val n.target.targetOrd % 2 ^ 32

/-- For an MTU that fits the field there is no truncation. -/
theorem NamesAttempt.bytes {r header choice h n} (named : NamesAttempt r header choice h n)
    (small : r.mtu_bytes.val < 2 ^ 32) :
    h.acknowledged_bytes.val = sizeOfOrd r.mtu_bytes.val r.total_bytes.val n.target.targetOrd :=
  named.2.2.2.trans (Nat.mod_eq_of_lt (lt_of_le_of_lt (Nat.min_le_left ..) small))

/-- The window and the reason of a successful answer, including silence on either side of the window. -/
private theorem trimmed_answer {r : roce_selective.RoceSelectiveReceiverState} {header : image.RoceTrimmedHeader}
    {ce : Bool} {answer : trim.TrimmedAnswer} (ask : trim.answer_trimmed r header ce = ok answer) (valid : answer ≠ .Invalid)
    (choice : Option Nat) :
    ∃ reply, TrimSpec.onTrimmed r.mtu_bytes.val r.total_bytes.val r.reorder_packets.val (receiverState r)
        (TrimProof.arrivalOf header ce choice) = some ⟨receiverState r, 0, reply⟩ ∧
      match answer, reply with
      | .Silent, none => True
      | .Nack h, some n => NamesAttempt r header choice h n
      | _, _ => False := by
  unfold trim.answer_trimmed at ask
  split at ask
  · exact absurd (same ask).symm valid
  rename_i nonzero
  split at ask
  · exact absurd (same ask).symm valid
  rename_i inside
  have zero : r.mtu_bytes.val ≠ 0 := by simpa [UScalar.eq_equiv] using nonzero
  have past : ¬r.total_bytes.val ≤ header.psn.val := inside
  obtain ⟨rem, hrem, vrem⟩ := Protocols.success (U64.rem_spec header.psn (y := r.mtu_bytes) zero)
  rw [hrem, bind_ok] at ask
  split at ask
  · exact absurd (same ask).symm valid
  rename_i aligned
  have edge : header.psn.val % r.mtu_bytes.val = 0 := by simpa [UScalar.eq_equiv, vrem] using aligned
  obtain ⟨ord, hord, vord⟩ := Protocols.success (U64.div_spec header.psn (y := r.mtu_bytes) zero)
  have wide : (UScalar.cast .U64 r.reorder_packets).val = r.reorder_packets.val := by
    rw [UScalar.cast_val_eq, UScalarTy.U64_numBits_eq]
    exact Nat.mod_eq_of_lt (by have := U32.le_max r.reorder_packets; omega)
  have window := TrimProof.outside_refines r.expected_ord (UScalar.cast .U64 r.reorder_packets) ord
  rw [wide, vord] at window
  simp only [hord, bind_ok, lift, window] at ask
  have named : (receiverState r).expectedOrd = r.expected_ord.val := rfl
  simp only [TrimSpec.onTrimmed, TrimProof.arrivalOf, zero, past, edge, ne_eq, not_true_eq_false,
    decide_false, Bool.false_or, Bool.false_eq_true, ite_false, named]
  split at ask
  · rename_i outside
    cases same ask
    exact ⟨none, by rw [ite_eq_left outside], trivial⟩
  rename_i near
  rw [ite_eq_right near]
  have fits : ord.val * r.mtu_bytes.val ≤ r.total_bytes.val := by
    rw [vord]; exact (Nat.div_mul_le_self ..).trans (Nat.le_of_not_ge past)
  obtain ⟨size, read, bytes⟩ := size_of_ord_refines _ _ _ fits
  have field : (UScalar.cast .U32 size).val = sizeOfOrd r.mtu_bytes.val r.total_bytes.val (header.psn.val / r.mtu_bytes.val) % 2 ^ 32 := by
    rw [UScalar.cast_val_eq, UScalarTy.U32_numBits_eq, bytes, vord]
  simp only [read, bind_ok] at ask
  split at ask <;> rename_i hop <;> cases same ask <;>
    exact ⟨_, rfl, ⟨rfl, rfl, rfl, by simp [hop], rfl⟩, rfl, rfl, field⟩

/-- A header never delivers data or advances a stage. The reply, when due, takes a fresh id and wakes
    an idle transmitter. The choice travels beside the packet, so the result holds for any path choice. -/
def TrimmedReply (node : event.NodeId) (count : U64) (st next : image.HostState) (packet : image.PacketDescriptor)
    (header : image.RoceTrimmedHeader) (r : roce_selective.RoceSelectiveReceiverState)
    (out : Option (image.PacketDescriptor × Bool)) : Prop :=
  ∀ choice, ∃ reply, TrimSpec.onTrimmed r.mtu_bytes.val r.total_bytes.val r.reorder_packets.val (receiverState r)
      (TrimProof.arrivalOf header packet.ecn_marked choice) = some ⟨receiverState r, 0, reply⟩ ∧
    match reply, out with
    | none, none => next.next_payload_seq = st.next_payload_seq ∧ next.sourced_packets = st.sourced_packets ∧
        next.tx_ready_pending = st.tx_ready_pending
    | some n, some (d, wake) => ∃ h, NamesAttempt r header choice h n ∧
        d = { packet with id := d.id, size_bytes := r.ack_size_bytes, ecn_marked := false, kind := .RoceSelectiveNack h } ∧
        RoceProof.freshPayload node count st.next_payload_seq st.sourced_packets d.id next.next_payload_seq next.sourced_packets ∧
        wake = (st.in_service.isNone && !st.tx_ready_pending) ∧ next.tx_ready_pending = (st.tx_ready_pending || wake)
    | _, _ => False

theorem trimmed_reply {st next : image.HostState} {node : event.NodeId} {count : U64} {packet : image.PacketDescriptor}
    {header : image.RoceTrimmedHeader} {out : Option (image.PacketDescriptor × Bool)}
    (run : scalar.selective.trimmed_reply st node count packet header = ok (.Ok out, next)) :
    ∃ sel position r, st.roce_selective = some sel ∧ Selects sel packet.flow position r ∧
      TrimmedReply node count st next packet header r out := by
  unfold scalar.selective.trimmed_reply at run
  cases has : st.roce_selective with
  | none => simp [has] at run
  | some sel =>
  simp only [has, SelectiveProof.deref_refines, bind_ok] at run
  obtain ⟨o, search, run⟩ := bound run
  cases o with
  | none => simp at run
  | some position =>
  obtain ⟨r, here, _⟩ := position_flow search
  have chosen : Selects sel packet.flow position r := ⟨search, here⟩
  simp only [PfcControl.Validated.at_index here, bind_ok] at run
  obtain ⟨answer, ask, run⟩ := bound run
  refine ⟨sel, position, r, rfl, chosen, fun choice => ?_⟩
  have valid : answer ≠ .Invalid := by rintro rfl; simp at run
  obtain ⟨reply, rule, spec⟩ := trimmed_answer ask valid choice
  refine ⟨reply, rule, ?_⟩
  cases answer with
  | Invalid => exact absurd rfl valid
  | Silent =>
    cases reply with
    | some => exact spec.elim
    | none => cases same run; exact ⟨rfl, rfl, rfl⟩
  | Nack nack =>
    cases reply with
    | none => exact spec.elim
    | some n =>
    obtain ⟨⟨status, seq, sourced⟩, alloc, run⟩ := bound run
    cases status with
    | Err => simp [core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at run
    | Ok id =>
    have fresh := RoceProof.allocated (node := node) (count := count) (next := st.next_payload_seq)
      (sourced := st.sourced_packets) (id := id) (next' := seq) (sourced' := sourced) alloc
    cases idle : st.in_service <;> cases waits : st.tx_ready_pending <;>
      simp [core.result.Result.Insts.CoreOpsTry.branch, core.option.Option.is_none, idle, waits] at run <;>
      obtain ⟨rfl, rfl⟩ := run <;> exact ⟨nack, spec, rfl, fresh, by simp, by simp⟩

/-- The complete receiver step for the header of a cut packet, with or without stages. -/
def TrimmedSegment (net : image.SimulationImage) (content : Sent) (a : Raw) (mark : Bool) (seq : Nat)
    (input : RoleState Rows .host) (res : TransitionResult Rows .host) : Prop :=
  let st := input.privateState.rest.state
  ∃ (packet : image.PacketDescriptor) (header : image.RoceTrimmedHeader) (sel : roce_selective.HostSelectiveRoceState)
    (position : Usize) (r : roce_selective.RoceSelectiveReceiverState) (count : U64) (busy : Option event.PayloadId)
    (out : Option (image.PacketDescriptor × Bool)) (next : image.HostState) (plan : Plan HostArm.Kept),
    Brings content a packet ∧ packet.kind = .RoceTrimmed header ∧ st.roce_selective = some sel ∧
    sel.receivers.val[position.val]? = some r ∧ r.flow = packet.flow ∧ count.val = net.nodes.val.length ∧
    (busy.map (·.val)).toList = input.committedService ∧
    TrimmedReply a.target count { st with in_service := busy, tx_ready_pending := input.privateState.wake } next packet header r out ∧
    plan = settles input a { st with next_payload_seq := next.next_payload_seq, sourced_packets := next.sourced_packets }
      next.tx_ready_pending out (ends := some .Trimmed) ∧
    headerReplies content .host input a plan none ∧ Follows input a mark seq plan res

theorem trimmed_segment {net : image.SimulationImage} {content : Sent} {a : Raw} {mark : Bool} {seq slot : Nat}
    {input : RoleState Rows .host} {plan : Plan HostArm.Kept} {timer : Option ArmedTimer} {res : TransitionResult Rows .host}
    (now : OccursAt net slot input.privateState.rest) (does : headerReplies content .host input a plan timer)
    (follows : Follows input a mark seq plan res timer) : TrimmedSegment net content a mark seq input res := by
  have row := does
  obtain ⟨packet, header, count, busy, out, next, came, kind, size, serves, run, made, rfl⟩ := does
  obtain ⟨sel, position, r, has, chosen, step⟩ := trimmed_reply run
  rw [now.occurs.image] at size
  refine ⟨packet, header, sel, position, r, count, busy, out, next, plan, came, kind, has, chosen.2, ?_,
    size, serves, step, made, row, follows⟩
  obtain ⟨t, here, named⟩ := position_flow chosen.1
  cases Option.some.inj (chosen.2.symm.trans here)
  exact same named

end DispatchProof.OnSpec
