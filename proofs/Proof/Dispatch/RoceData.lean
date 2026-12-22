import Proof.Dispatch.AnswerCase
import Proof.Dispatch.RoceFeedback

/-! # RoCE data, as a case of `host_remote_arrival`

The Go-back-N receiver of the flow reacts to the packet (`qp::arrive`), and the host counts
it. The packet ends. If the receiver sends an ACK or a NACK (`qp::answer`, `qp::reply`), it
takes its place in the source order of the queue and wakes an idle transmitter. The flow is
no stage of a collective (`Fits.unstaged`). -/

namespace DispatchProof.HostArm

open Aeneas Aeneas.Std Result RustTime DaysExecutor DispatchSpec EventProof FelProof.Live
open Model Completion SwitchArm

variable {sentBits : SentBits}

attribute [local simp] core.result.Result.Insts.CoreOpsTry.branch
  core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual

/-- The packet that carries the receiver's answer. -/
def Carries (packet : RustTime.image.PacketDescriptor) (header : RustTime.image.RoceDataHeader) (ready : Bool) :
    Option scalar.qp.Feedback → Option (RustTime.image.PacketDescriptor × Bool) → Prop
  | none, out => out = none
  | some answer, out => ∃ r, scalar.qp.reply packet header answer = ok (.Ok r) ∧ out = some (r, ready)

/-- The host keeps no selective receiver for the flow. -/
def Unselective (selective : Option RustTime.roce_selective.HostSelectiveRoceState) (flow : event.FlowId) : Prop :=
  ∀ s, selective = some s →
    scalar.flow_position roce_selective.RoceSelectiveReceiverState.Insts.Days_executorScalarOfFlow s.receivers flow =
      ok none

/-- **What RoCE data does to a host.** `out` is the ACK or NACK, if the receiver sends one,
    with the word whether it wakes the transmitter. -/
def roceDataReplies (sent : Sent) : Replies (Role Kept)
  | .switch, _, _, _, _ => False
  | .host, input, a, plan, timer =>
    let st := input.privateState.rest.state
    ∃ (packet : RustTime.image.PacketDescriptor) (header : RustTime.image.RoceDataHeader)
      (rs : Slice RustTime.image.RoceReceiverState) (position : Usize) (receiver r' : RustTime.image.RoceReceiverState)
      (count : U64) (busy : Option event.PayloadId) (arrival : scalar.qp.Arrival) (answer : Option scalar.qp.Feedback)
      (ready : Bool) (record : mechanism_trace.MechanismTransitionRecord) (total next sourced : U64) (wake : Bool)
      (out : Option (RustTime.image.PacketDescriptor × Bool)),
      Brings sent a packet ∧ packet.kind = .RoceData header ∧ Unselective st.roce_selective packet.flow ∧
      st.roce_receivers = some rs ∧
      scalar.flow_position image.RoceReceiverState.Insts.Days_executorScalarOfFlow rs packet.flow = ok (some position) ∧
      rs.val[position.val]? = some receiver ∧ count.val = input.privateState.rest.net.nodes.val.length ∧
      (busy.map (·.val)).toList = input.committedService ∧
      scalar.qp.arrive receiver packet header a.key.time_ns = ok (.Ok arrival, r') ∧
      scalar.qp.answer a.target count a.key packet header r' arrival st.received_packets st.next_payload_seq
        st.sourced_packets busy.isNone input.privateState.wake =
          ok (.Ok (answer, ready, record), total, next, sourced, wake) ∧
      Carries packet header ready answer out ∧
      plan = settles input a { st with
        roce_receivers := some (rs.set position r'), received_packets := total, next_payload_seq := next
        sourced_packets := sourced } wake out ∧ timer = none

/-- The packet of the event is RoCE data for a Go-back-N receiver. -/
def RoceData (x : Rust) (n : RustTime.image.NodeDescriptor) (a : Raw) : Prop :=
  ∃ e header s, packets x a.payload.val = some e ∧ e.descriptor.kind = .RoceData header ∧
    (states x.hosts)[n.state_slot.val]? = some s ∧ Unselective s.roce_selective e.descriptor.flow

/-- **`host_remote_arrival` gives RoCE data to its handler**, at the flow's target. -/
theorem roce_data_routed {HPCC SPRAY : Bool} {x y : Rust} {node : image.NodeDescriptor} {a : Raw}
    {blank out : Children} {e : StoreSpec.Entry image.PacketDescriptor} {header : image.RoceDataHeader}
    {s : image.HostState} (whole : x.local_node = none) (store : StoreProof.StoreInv StoreProof.payloadOf x.packets)
    (stored : packets x a.payload.val = some e) (data : e.descriptor.kind = .RoceData header)
    (host : (states x.hosts)[node.state_slot.val]? = some s) (free : Unselective s.roce_selective e.descriptor.flow)
    (run : scalar.host.TransitionState.host_remote_arrival HPCC SPRAY x node a blank = ok (.Ok (), y, out)) :
    (∃ f, flowOf x.image e.descriptor.flow = some f ∧ node.id = f.target) ∧
      scalar.host.TransitionState.host_roce_data_arrival x node a e.descriptor header blank = ok (.Ok (), y, out) := by
  unfold scalar.host.TransitionState.host_remote_arrival at run
  obtain ⟨r, read, run⟩ := bound run
  cases r with
  | Err e => simp at run
  | Ok packet =>
  obtain ⟨e', stored', rfl⟩ := packet_read store read
  obtain rfl : e' = e := Option.some.inj (stored'.symm.trans stored)
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at run
  split at run
  · obtain ⟨⟨r1, x1, out1⟩, selective, run⟩ := bound run
    unfold scalar.host.TransitionState.host_remote_arrival_maybe_selective at selective
    rw [data] at selective
    dsimp only at selective
    obtain ⟨r0, _, selective⟩ := bound selective
    cases r0 with
    | Err e => simp at selective; obtain ⟨rfl, rfl, rfl⟩ := selective; simp at run
    | Ok f0 =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at selective
    obtain ⟨b, _, selective⟩ := bound selective
    split at selective
    · obtain ⟨rfl, rfl, rfl⟩ : _ ∧ _ ∧ _ := by simpa using selective
      simp at run
    obtain ⟨r0, test, selective⟩ := bound selective
    cases r0 with
    | Err e => simp at selective; obtain ⟨rfl, rfl, rfl⟩ := selective; simp at run
    | Ok chosen =>
    have not' : chosen = false := by
      unfold scalar.host.TransitionState.has_selective_receiver at test
      obtain ⟨t, read', test⟩ := bound test
      cases t with
      | Err e => simp at test
      | Ok t =>
      obtain rfl := Option.some.inj (host.symm.trans (state_read whole read'))
      simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at test
      split at test
      · simpa using test.symm
      · rename_i sel some'
        rw [free sel some', bind_ok] at test
        simpa using test.symm
    subst not'
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, Bool.false_eq_true, ite_false] at selective
    cases same selective
    simp only [uncurry, core.result.Result.Insts.CoreOpsTry.branch, bind_ok, Bool.false_eq_true, ite_false] at run
    obtain ⟨r2, look, run⟩ := bound run
    cases r2 with
    | Err e => simp at run
    | Ok flow =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, data] at run
    obtain ⟨r3, ends, run⟩ := bound run
    cases r3 with
    | Err e => simp at run
    | Ok _ =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at run
    exact ⟨⟨flow, at_end look ends⟩, run⟩
  · obtain ⟨r2, look, run⟩ := bound run
    cases r2 with
    | Err e => simp at run
    | Ok flow =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, data] at run
    obtain ⟨r3, ends, run⟩ := bound run
    cases r3 with
    | Err e => simp at run
    | Ok _ =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at run
    exact ⟨⟨flow, at_end look ends⟩, run⟩

/-- **What the receiver leaves.** The packet ended in `w`. -/
theorem roce_data_does {x y : Rust} {node : image.NodeDescriptor} {a : Raw} {packet : image.PacketDescriptor}
    {header : image.RoceDataHeader} {blank children : Children} (whole : x.local_node = none)
    (store : StoreProof.StoreInv StoreProof.payloadOf x.packets)
    (unstaged : ∀ s, (states x.hosts)[node.state_slot.val]? = some s → Unstaged s)
    (run : scalar.host.TransitionState.host_roce_data_arrival x node a packet header blank = ok (.Ok (), y, children)) :
    ∃ s rs position receiver r' count arrival answer ready record total next sourced wake out w,
      s.roce_receivers = some rs ∧
      scalar.flow_position image.RoceReceiverState.Insts.Days_executorScalarOfFlow rs packet.flow = ok (some position) ∧
      rs.val[position.val]? = some receiver ∧ count.val = x.image.nodes.val.length ∧
      scalar.qp.arrive receiver packet header a.key.time_ns = ok (.Ok arrival, r') ∧
      scalar.qp.answer node.id count a.key packet header r' arrival s.received_packets s.next_payload_seq
        s.sourced_packets s.in_service.isNone s.tx_ready_pending =
          ok (.Ok (answer, ready, record), total, next, sourced, wake) ∧
      Carries packet header ready answer out ∧
      Taken x w node.state_slot.val packet s { s with
        tx_ready_pending := wake, next_payload_seq := next, sourced_packets := sourced, received_packets := total
        roce_receivers := some (rs.set position r') } ∧
      match out with
      | none => y = w ∧ children = blank
      | some (reply, ready) => scalar.host.TransitionState.send_reply false w node a reply none ready blank =
          ok (.Ok (), y, children) := by
  unfold scalar.host.TransitionState.host_roce_data_arrival at run
  obtain ⟨r, convert, run⟩ := bound run
  obtain ⟨count, read, run⟩ := bound run
  obtain ⟨causes, blank', run⟩ := bound run
  obtain ⟨⟨r1, back⟩, lend, run⟩ := bound run
  simp only [uncurry] at run
  cases r1 with
  | Err e => simp at run
  | Ok p =>
  obtain ⟨v, index⟩ := p
  obtain ⟨s, host, stages, pfc, receivers, received, seq, sourced0, busy, pending, put⟩ := parts_lent whole lend
  obtain ⟨⟨o, restore⟩, look, run⟩ := bound run
  simp only [uncurry] at run
  cases o with
  | none => simp at run
  | some receiver =>
  obtain ⟨rs, position, has, found, at', wrote⟩ := receiver_lent look
  dsimp only at run
  obtain ⟨⟨r2, r'⟩, arrive, run⟩ := bound run
  simp only [uncurry] at run
  cases r2 with
  | Err e => simp at run
  | Ok arrival =>
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at run
  obtain ⟨⟨r3, gs, st, index', causes'⟩, progress, run⟩ := bound run
  simp only [uncurry] at run
  cases r3 with
  | Err e => simp at run
  | Ok _ =>
  obtain ⟨-, rfl, rfl, eq, eq'⟩ := no_stage (stages ▸ unstaged s host) progress
  obtain rfl := eq.symm
  obtain rfl := eq'.symm
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at run
  obtain ⟨⟨r4, total, next, sourced, wake⟩, respond, run⟩ := bound run
  simp only [uncurry] at run
  cases r4 with
  | Err e => simp at run
  | Ok q =>
  obtain ⟨answer, ready, record⟩ := q
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, wrote] at run
  obtain ⟨⟨r5, w⟩, ends, run⟩ := bound run
  simp only [uncurry] at run
  cases r5 with
  | Err e => simp at run
  | Ok _ =>
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at run
  obtain ⟨b, _, run⟩ := bound run
  obtain ⟨trace, _, run⟩ := bound run
  rw [received, seq, sourced0, busy, pending] at respond
  obtain ⟨hs, eq, kept, state⟩ := put wake next sourced total v.pfc (some (rs.set position r'))
  have ends : scalar.host.TransitionState.deliver false { x with hosts := hs } node.id a packet .Delivered =
      ok (.Ok (), w) := eq ▸ ends
  rw [pfc] at state
  have T := (quiet store (.inl rfl) host ⟨hs, x.spray, x.mechanism_transitions, rfl⟩ kept state (.of rfl rfl) ends).traced trace
  have facts := And.intro found (And.intro at' (And.intro (Arrival.node_count convert read) (And.intro arrive respond)))
  cases answer with
  | none =>
    obtain ⟨rfl, rfl⟩ := no_cause blank' run
    exact ⟨s, rs, position, receiver, r', count, arrival, none, ready, record, total, next, sourced, wake, none, _,
      receivers ▸ has, facts.1, facts.2.1, facts.2.2.1, facts.2.2.2.1, facts.2.2.2.2, rfl, T, rfl, rfl⟩
  | some answer =>
    dsimp only at run
    obtain ⟨r6, made, run⟩ := bound run
    cases r6 with
    | Err e => simp at run
    | Ok reply =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at run
    obtain ⟨⟨r7, z, children'⟩, send, run⟩ := bound run
    simp only [uncurry] at run
    cases r7 with
    | Err e => simp at run
    | Ok _ =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at run
    obtain ⟨rfl, rfl⟩ := no_cause blank' run
    exact ⟨s, rs, position, receiver, r', count, arrival, some answer, ready, record, total, next, sourced, wake,
      some (reply, ready), _, receivers ▸ has, facts.1, facts.2.1, facts.2.2.1, facts.2.2.2.1, facts.2.2.2.2,
      ⟨reply, made, rfl⟩, T, send⟩

/-- **A receiver that takes a packet with boundaries at both ends expects a boundary again**,
    and it keeps its flow and the size of its answers. Lane D1m proves this for the shipped
    function (`Edges.lean`). Until that is merged, `roce_data` takes it as a premise. -/
def ReceivesAtEdges : Prop :=
  ∀ {r r' : image.RoceReceiverState} {psn bytes now : U64} {out}, roce.receive r psn bytes now = ok (out, r') →
    (r'.flow = r.flow ∧ r'.ack_size_bytes = r.ack_size_bytes) ∧
      ∀ size total, Edge size total r.expected_psn.val → Edge size total (psn.val + bytes.val) →
        Edge size total r'.expected_psn.val

/-- **The receiver keeps its flow and the size of its answers**, and it expects a packet
    boundary again. -/
theorem arrive_edges (receives : ReceivesAtEdges) {receiver r' : image.RoceReceiverState} {packet : image.PacketDescriptor}
    {header : image.RoceDataHeader} {now : U64} {arrival : scalar.qp.Arrival}
    (run : scalar.qp.arrive receiver packet header now = ok (.Ok arrival, r')) :
    (r'.flow = receiver.flow ∧ r'.ack_size_bytes = receiver.ack_size_bytes) ∧
      ∀ size total, Edge size total receiver.expected_psn.val → Edge size total (header.psn.val + packet.size_bytes.val) →
        Edge size total r'.expected_psn.val := by
  unfold scalar.qp.arrive at run
  obtain ⟨o, _, run⟩ := bound run
  obtain ⟨b, _, run⟩ := bound run
  split at run
  · cases same run
  obtain ⟨_, _, run⟩ := bound run
  obtain ⟨⟨_, r1⟩, receive, run⟩ := bound run
  obtain ⟨_, _, run⟩ := bound run
  cases same run
  exact receives receive

/-- A fresh id comes from the counter of the host. -/
theorem allocated {node : event.NodeId} {count next sourced next' sourced' : U64} {id : event.PayloadId}
    (run : scalar.qp.allocate node count next sourced = ok (.Ok id, next', sourced')) :
    id.val = idOf count.val node.val next.val ∧ next'.val = next.val + 1 := by
  unfold scalar.qp.allocate at run
  obtain ⟨o1, alloc, run⟩ := bound run
  cases o1 with
  | none => simp [core.option.Option.ok_or] at run
  | some made =>
  simp only [core.option.Option.ok_or, bind_ok, core.result.Result.Insts.CoreOpsTry.branch, lift] at run
  cases sum : U64.checked_add next 1#u64 with
  | none => rw [sum] at run; simp at run
  | some more =>
  rw [sum] at run
  simp only [bind_ok] at run
  cases sum' : U64.checked_add sourced 1#u64 with
  | none => rw [sum'] at run; simp at run
  | some again =>
  rw [sum'] at run
  simp only [bind_ok] at run
  cases same run
  have step := U64.checked_add_bv_spec next 1#u64
  rw [sum] at step
  exact ⟨DispatchProof.made alloc, step.2.1⟩

/-- **The receiver's answer has a new id**, and a call without an answer makes none. -/
theorem answer_made {node : event.NodeId} {count received next sourced received' next' sourced' : U64}
    {key : event.EventKey} {packet : image.PacketDescriptor} {header : image.RoceDataHeader}
    {receiver : image.RoceReceiverState} {arrival : scalar.qp.Arrival} {idle pending ready wake : Bool}
    {answer : Option scalar.qp.Feedback} {record : mechanism_trace.MechanismTransitionRecord}
    (run : scalar.qp.answer node count key packet header receiver arrival received next sourced idle pending =
      ok (.Ok (answer, ready, record), received', next', sourced', wake)) :
    match answer with
    | none => next' = next
    | some f => f.payload.val = idOf count.val node.val next.val ∧ next'.val = next.val + 1 := by
  unfold scalar.qp.answer at run
  obtain ⟨o, _, run⟩ := bound run
  obtain ⟨r1, _, run⟩ := bound run
  cases r1 with
  | Err e => simp at run
  | Ok _ =>
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at run
  obtain ⟨_, _, run⟩ := bound run
  obtain ⟨_, _, run⟩ := bound run
  obtain ⟨send, _, run⟩ := bound run
  cases send with
  | false =>
    simp only [Bool.false_eq_true, ite_false, bind_ok, core.option.Option.map] at run
    obtain ⟨_, _, run⟩ := bound run
    cases same run
    rfl
  | true =>
  simp only [ite_true] at run
  obtain ⟨⟨r2, next1, sourced1⟩, alloc, run⟩ := bound run
  simp only [uncurry] at run
  cases r2 with
  | Err e => simp at run
  | Ok id =>
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at run
  obtain ⟨⟨next2, sourced2, ready2⟩, claim, run⟩ := bound run
  simp only [uncurry] at run
  obtain ⟨_, _, claim⟩ := bound claim
  cases same claim
  obtain ⟨_, _, run⟩ := bound run
  obtain ⟨_, _, run⟩ := bound run
  obtain ⟨_, _, run⟩ := bound run
  obtain ⟨_, _, run⟩ := bound run
  obtain ⟨feedback, made, run⟩ := bound run
  cases same run
  simp only [core.option.Option.map] at made
  obtain ⟨f, call, made⟩ := bound made
  cases same made
  unfold scalar.qp.answer.closure_2.Insts.CoreOpsFunctionFnOnceTuplePayloadIdFeedback.call_once at call
  obtain ⟨_, _, call⟩ := bound call
  cases same call
  exact allocated alloc

/-- The reply is unmarked feedback of the packet's flow, with the id that the answer took. -/
theorem reply_made {packet reply : image.PacketDescriptor} {header : image.RoceDataHeader} {answer : scalar.qp.Feedback}
    (run : scalar.qp.reply packet header answer = ok (.Ok reply)) :
    reply.id = answer.payload ∧ reply.ecn_marked = false ∧ kindOf reply.kind = .feedback ∧ reply.flow = packet.flow := by
  unfold scalar.qp.reply at run
  obtain ⟨_, _, run⟩ := bound run
  obtain ⟨r1, _, run⟩ := bound run
  cases r1 with
  | Err e => simp at run
  | Ok _ =>
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at run
  split at run <;> (cases same run; exact ⟨rfl, rfl, rfl, rfl⟩)

section
variable {image : SimulationImage (family (Role Kept))} {HPCC SPRAY : Bool} {A Y : Type}
    {d : Driver A Rust Y} {net : RustTime.image.SimulationImage} {fits : SwitchArm.Facts → Prop}
    {fix : Fixed SwitchArm.Facts (Option Hops) (Option spray.DecodedPath)} {replies : Replies (Role Kept)}
    {course : Course} {good : SwitchArm.Kept → Prop} {reached : Reached Kept}

/-- **RoCE data at a host** is the step `roceDataReplies`, on the shipped
    `host_remote_arrival`, in every run whose flows are no stages. -/
theorem roce_data
    (owned : ExactStateOwnership image) (ids : UniqueNodeIds image) (distinct : ∀ p, (course p).Nodup)
    (routes : Routes d .HostRemoteArrival (scalar.host.TransitionState.host_remote_arrival HPCC SPRAY))
    (rooms : Rooms) (bounded : Bounded net fits) (receives : ReceivesAtEdges)
    (listed : Listed image fix.identity) (returns : Returns image net fix.identity course)
    (sized : ∀ {x y s n a old out}, reached x s →
      Call d image fix.marks (reads (H := Kept) SPRAY net fits payloads).timers x y s n .HostRemoteArrival a old out →
      ∀ p t, (reads (H := Kept) SPRAY net fits payloads).identity y p = some t →
        ¬Below image (reads (H := Kept) SPRAY net fits payloads).counter s p → fits t)
    (includes : ∀ {input a plan timer}, roceDataReplies fix.content .host input a plan timer →
      replies .host input a plan timer)
    (run : InRun d image (reads SPRAY net fits payloads) course fix .HostRemoteArrival
      (Answers image replies) reached)
    (given : Fits image net reached)
    (buf : TimerBuffer d (view (hostStorage sentBits) image (Inv sentBits image (hosts sentBits) good course payloads reached)))
    (held : buf.held = (hostStorage sentBits).timers)
    (rest' : buf.rest = Rest (hostStorage sentBits) image (Inv sentBits image (hosts sentBits) good course payloads reached)) :
    HandlesCase buf image (Answers image replies) fix.marks .HostRemoteArrival RoceData := by
  intro x shown before n h a old children slot this case sync wf live mem owner role _ _ ran
  subst this
  have call := arrives role
  have there := sync.valid.2.2.2.2.2.2.2.2.2
  have real := sync.valid.2.2.1
  have own : n.id = a.target := UScalar.eq_of_val_eq owner
  have ran' := ran
  obtain ⟨blank, empty, ran⟩ := routes ran
  obtain ⟨e, header, t0, stored, data, host, free⟩ := case
  obtain ⟨⟨f, target, here⟩, ran⟩ := roce_data_routed real.whole real.store stored data host free ran
  obtain ⟨t, rs, position, receiver, r', count, arrival, answer, ready, record, total, next, sourced, wake, out, w,
    has, found, at', nodes, arrive, respond, carries, T, tail⟩ := roce_data_does real.whole real.store
      (fun t at' => given.unstaged there t (List.mem_of_getElem? at')) ran
  obtain rfl : t = t0 := Option.some.inj (T.host.symm.trans host)
  have named : e.descriptor.id = a.payload := UScalar.eq_of_val_eq (stored_id real.store stored)
  have identity : fix.identity a.payload.val = some (factsOf e.descriptor) :=
    run.known there _ _ (by change (packets x a.payload.val).map _ = _; rw [stored]; rfl)
  have other : (image.packetIdentity a.payload.val).kind ≠ .feedback := by
    rw [listed.packet identity]; simp [factsOf, data, kindOf]
  have shape := answer_made respond
  rw [own] at respond
  let s₁ : RustTime.image.HostState := { t with
    tx_ready_pending := wake, next_payload_seq := next, sourced_packets := sourced, received_packets := total
    roce_receivers := some (rs.set position r') }
  have hears : Reception net t s₁ := by
    obtain ⟨⟨flow, size⟩, edges⟩ := arrive_edges receives arrive
    refine ⟨rfl, rfl, fun all r mem => ?_, ?_⟩
    · simp only [receiversOf, s₁, Option.map_some, Option.getD_some, Slice.set_val_eq] at mem
      simp only [receiversOf, has, Option.map_some, Option.getD_some] at all
      rcases List.mem_or_eq_of_mem_set mem with old | rfl
      · exact all r old
      · obtain ⟨r0, there', called⟩ := position_flow found
        obtain rfl : r0 = receiver := Option.some.inj (there'.symm.trans at')
        have called : r0.flow = e.descriptor.flow := Result.ok_injective called
        have before := all r0 (List.mem_of_getElem? at')
        have packet : Edged net e.descriptor.flow (header.psn.val + e.descriptor.size_bytes.val) :=
          bounded _ (run.fits there a.payload.val (factsOf e.descriptor)
            (by change (packets x a.payload.val).map _ = _; rw [stored]; rfl)) _ (by simp [factsOf, edgeOf, data])
        intro h host' g sender same size' total' here'
        rw [flow] at same
        exact edges _ _ (before h host' g sender same _ _ here') (packet h host' g sender (same.trans called) _ _ here')
    · simp only [Receivers.fixed, receiversOf, s₁, has, Option.map_some, Option.getD_some, Slice.set_val_eq]
      rw [set_view at' (fun r => (r.flow, r.ack_size_bytes)) (by simp only [flow, size])]
  -- The protocol, for any host state that differs from `s₁` in its queue and its event cursor.
  have does : ∀ s' : RustTime.image.HostState, s' = { s₁ with queue := s'.queue, next_origin_seq := s'.next_origin_seq } →
      let input := decode (R := Role Kept) (k := .host) ((hostStorage sentBits).table x)
        (row sentBits (indices x.hosts) x.tcp_sent_segments x.image n.state_slot.val t)
      replies .host input a (settles input a (erase s') s'.tx_ready_pending out) none := by
    intro s' eq input
    refine includes ⟨e.descriptor, header, rs, position, receiver, r', count, t.in_service, arrival, answer, ready, record,
      total, next, sourced, wake, out, (brought run there live.1 call stored).1, data, free, has, found, at', nodes, rfl, arrive,
      respond, carries, ?_, rfl⟩
    rw [eq]; rfl
  cases answer with
  | none =>
    obtain rfl : out = none := carries
    obtain ⟨rfl, rfl⟩ := tail
    have shape : next = t.next_payload_seq := shape
    exact replying (SPRAY := SPRAY) (out := none) owned ids distinct listed returns sized run given buf held rest' sync wf
      live mem owner rfl role ran' (T.silent real.whole named (by rw [shape]) ⟨rfl, rfl, rfl, rfl⟩) empty rfl other target
      (own ▸ here) ⟨hears.1, hears.2, hears.3, hears.4⟩ rfl T.timers (by simp) (does s₁ rfl)
  | some answer =>
    obtain ⟨reply, made, rfl⟩ := carries
    obtain ⟨id, counter⟩ := shape
    obtain ⟨taken, mark, kind', flow⟩ := reply_made made
    have M : Made x a e.descriptor t s₁ reply := ⟨by rw [taken, id, nodes, own], counter, mark, kind', flow⟩
    exact answered (SPRAY := SPRAY) rooms owned ids distinct listed returns sized run given buf held rest' sync wf live mem owner rfl
      role ran' own call real.whole T tail empty other target here named M ⟨rfl, rfl, rfl, rfl⟩ hears rfl does

end

end DispatchProof.HostArm
