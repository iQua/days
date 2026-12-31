import Proof.Dispatch.StageReceive
import Proof.Dispatch.Selecting
import Proof.Dispatch.RoceFeedback

/-! # RoCE data, as a case of `host_remote_arrival`

The Go-back-N receiver of the flow reacts to the packet (`qp::arrive`), and the host counts
it. The packet ends. If the receiver sends an ACK or a NACK (`qp::answer`, `qp::reply`), it
takes its place in the source order of the queue and wakes an idle transmitter. The stages
that wait for the bytes of the flow count them, and those that are ready start (`Arrived`). -/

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
      (out : Option (RustTime.image.PacketDescriptor × Bool)) (i : stage_index.HostStageSlot) (ms : List Begun) (c : Board) (first : Plan Kept),
      Brings sent a packet ∧ packet.kind = .RoceData header ∧ Unselective st.roce_selective packet.flow ∧
      st.roce_receivers = some rs ∧
      scalar.flow_position image.RoceReceiverState.Insts.Days_executorScalarOfFlow rs packet.flow = ok (some position) ∧
      rs.val[position.val]? = some receiver ∧ count.val = input.privateState.rest.net.nodes.val.length ∧
      (busy.map (·.val)).toList = input.committedService ∧
      scalar.qp.arrive receiver packet header a.key.time_ns = ok (.Ok arrival, r') ∧
      scalar.qp.answer a.target count a.key packet header r' arrival st.received_packets st.next_payload_seq
        st.sourced_packets busy.isNone input.privateState.wake =
          ok (.Ok (answer, ready, record), total, next, sourced, wake) ∧
      Carries packet header ready answer out ∧ input.privateState.rest.index = some i ∧
      first = settles input a { st with
        roce_receivers := some (rs.set position r'), received_packets := total, next_payload_seq := next
        sourced_packets := sourced } wake out (ends := some .Delivered) ∧
      Arrived input.privateState.rest.net a.target a.key.time_ns packet.flow
        (.Segment header.psn packet.size_bytes arrival.advance) (boardAfter input first i) ms c ∧
      plan = withStarts first i c ms ∧ timer = none

/-- The packet of the event is RoCE data for a Go-back-N receiver. -/
def RoceData (x : Rust) (n : RustTime.image.NodeDescriptor) (a : Raw) : Prop :=
  ∃ e header s, packets x a.payload.val = some e ∧ e.descriptor.kind = .RoceData header ∧
    (states x.hosts)[n.state_slot.val]? = some s ∧ Unselective s.roce_selective e.descriptor.flow

/-- The check of selective RoCE passes the data of a flow without a selective receiver. -/
private theorem unselective_data {SPRAY hit : Bool} {x w : Rust} {node : image.NodeDescriptor} {a : Raw}
    {blank mid : Children} {e : StoreSpec.Entry image.PacketDescriptor} {header : image.RoceDataHeader} {s : image.HostState}
    (whole : x.local_node = none) (data : e.descriptor.kind = .RoceData header)
    (host : (states x.hosts)[node.state_slot.val]? = some s) (free : Unselective s.roce_selective e.descriptor.flow)
    (run : scalar.host.TransitionState.host_remote_arrival_maybe_selective SPRAY x node a e.descriptor blank = ok (.Ok hit, w, mid)) :
    hit = false ∧ w = x ∧ mid = blank := by
  unfold scalar.host.TransitionState.host_remote_arrival_maybe_selective at run
  rw [data] at run
  dsimp only at run
  obtain ⟨r0, _, run⟩ := bound run
  cases r0 with
  | Err e => simp at run
  | Ok f0 =>
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at run
  obtain ⟨b, _, run⟩ := bound run
  split at run
  · simp at run
  obtain ⟨r0, test, run⟩ := bound run
  cases r0 with
  | Err e => simp at run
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
      simp only [SelectiveProof.deref_refines, bind_ok] at test
      have absent := free sel some'
      unfold roce_selective.HostSelectiveRoceState.receivers at absent
      rw [absent, bind_ok] at test
      simpa using test.symm
  subst not'
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, Bool.false_eq_true, ite_false] at run
  cases same run
  exact ⟨rfl, rfl, rfl⟩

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
  arrival_read packet read at run
  obtain ⟨entry, stored', got⟩ := packet_read store read
  subst packet
  have eq := Option.some.inj (stored'.symm.trans stored)
  subst entry
  obtain hit | ⟨w, mid, tested, more⟩ := probe run
  · exact nomatch (unselective_data whole data host free hit.2).1
  obtain ⟨back, sameOut⟩ : w = x ∧ mid = blank := by
    rcases tested with ⟨_, eq⟩ | ⟨_, tested⟩
    · exact eq
    · exact (unselective_data whole data host free tested).2
  subst w mid
  arrival_read flow look at more
  arrival_read enabled host' at more
  unfold scalar.TransitionState.flow at look
  obtain ⟨_, sack⟩ | ⟨w, mid, tried, last⟩ := probe more
  · exact absurd (sack.symm.trans (unsacked (by rw [data]; rfl))) (by simp)
  obtain ⟨back, sameOut⟩ := bypass tried fun _ => (unsacked (by rw [data]; rfl))
  subst w mid
  simp only [data] at last
  arrival_read ended ends at last
  exact ⟨⟨flow, at_end look ends⟩, last⟩

/-- **What the receiver leaves.** The packet ended in `w`. -/
theorem roce_data_does {x y : Rust} {node : image.NodeDescriptor} {a : Raw} {packet : image.PacketDescriptor}
    {header : image.RoceDataHeader} {blank children : Children} (whole : x.local_node = none)
    (store : StoreProof.StoreInv StoreProof.payloadOf x.packets)
    (run : scalar.host.TransitionState.host_roce_data_arrival x node a packet header blank = ok (.Ok (), y, children)) :
    ∃ s i rs position receiver r' count arrival answer ready record total next sourced wake out stages index causes w x1 mid,
      (indices x.hosts)[node.state_slot.val]? = some i ∧
      s.roce_receivers = some rs ∧
      scalar.flow_position image.RoceReceiverState.Insts.Days_executorScalarOfFlow rs packet.flow = ok (some position) ∧
      rs.val[position.val]? = some receiver ∧ count.val = x.image.nodes.val.length ∧
      scalar.qp.arrive receiver packet header a.key.time_ns = ok (.Ok arrival, r') ∧
      scalar.qp.answer node.id count a.key packet header r' arrival s.received_packets s.next_payload_seq
        s.sourced_packets s.in_service.isNone s.tx_ready_pending =
          ok (.Ok (answer, ready, record), total, next, sourced, wake) ∧
      Carries packet header ready answer out ∧
      scalar.record_inbound_progress (lentSenders s.generators) (lentStages s.stages) i.index packet.flow
        (.Segment header.psn packet.size_bytes arrival.advance) node.id noCauses =
          ok (.Ok (), lentSenders s.generators, stages, index, causes) ∧
      Taken x w node.state_slot.val packet s { s with
        tx_ready_pending := wake, next_payload_seq := next, sourced_packets := sourced, received_packets := total
        roce_receivers := some (rs.set position r'), stages := keptStages stages } (some { i with index := index }) ∧
      Completion.Wrote [.arrived packet a.key .Delivered] x w ∧
      AnswerSent false x w x1 packet node a blank mid out ∧
      scalar.host.TransitionState.activate_causes false x1 node a causes mid = ok (.Ok (), y, children) := by
  unfold scalar.host.TransitionState.host_roce_data_arrival at run
  obtain ⟨r, convert, run⟩ := bound run
  obtain ⟨count, read, run⟩ := bound run
  obtain ⟨causes, blank', run⟩ := bound run
  obtain ⟨⟨r1, back⟩, lend, run⟩ := bound run
  simp only [uncurry] at run
  cases r1 with
  | Err e => simp at run
  | Ok p =>
  obtain ⟨v, index0⟩ := p
  obtain ⟨s, i, host, slot, rfl, gens, plans, pfc, receivers, received, seq, sourced0, busy, pending, selective, put⟩ :=
    receiver_parts whole lend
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
  obtain rfl := no_causes blank'
  rw [gens, plans] at progress
  obtain ⟨rfl, -, -, -⟩ := noted (fixed := plannedOf) (fun _ _ => rfl) progress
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
  obtain ⟨hs, eq, kept, state⟩ := put st index' wake next sourced total v.pfc (some (rs.set position r')) v.roce_selective
  have ends : scalar.host.TransitionState.deliver false { x with hosts := hs } node.id a packet .Delivered =
      ok (.Ok (), w) := eq ▸ ends
  rw [pfc, selective] at state
  have T := (quiet (mark := some { i with index := index' }) store (.inl rfl) host ⟨hs, x.spray, x.mechanism_transitions, rfl⟩ kept state (.of rfl rfl) ends).traced trace
  have booked : Completion.Wrote [.arrived packet a.key .Delivered] x _ := (HostReply.delivered_wrote (x := { x with hosts := hs }) store (.inl rfl) ends).frame rfl (y' := { w with mechanism_transitions := trace }) rfl
  have facts := And.intro found (And.intro at' (And.intro (Arrival.node_count convert read) (And.intro arrive respond)))
  cases answer with
  | none =>
    exact ⟨s, i, rs, position, receiver, r', count, arrival, none, ready, record, total, next, sourced, wake, none, st, index', causes',
      _, _, _, slot, receivers ▸ has, facts.1, facts.2.1, facts.2.2.1, facts.2.2.2.1, facts.2.2.2.2, rfl, progress, T, booked, ⟨rfl, rfl⟩, run⟩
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
    exact ⟨s, i, rs, position, receiver, r', count, arrival, some answer, ready, record, total, next, sourced, wake,
      some (reply, ready), st, index', causes', _, _, _, slot, receivers ▸ has, facts.1, facts.2.1, facts.2.2.1, facts.2.2.2.1,
      facts.2.2.2.2, ⟨reply, made, rfl⟩, progress, T, booked, ⟨_, nofun, send⟩, run⟩

/-- **The receiver keeps its flow and the size of its answers**, and it expects a packet
    boundary again. -/
theorem arrive_edges {receiver r' : image.RoceReceiverState} {packet : image.PacketDescriptor}
    {header : image.RoceDataHeader} {now : U64} {arrival : scalar.qp.Arrival}
    (run : scalar.qp.arrive receiver packet header now = ok (.Ok arrival, r')) :
    (r'.flow = receiver.flow ∧ r'.ack_size_bytes = receiver.ack_size_bytes) ∧
      ∀ P : Nat → Prop, P receiver.expected_psn.val → P (header.psn.val + packet.size_bytes.val) →
        P r'.expected_psn.val := by
  unfold scalar.qp.arrive at run
  obtain ⟨o, _, run⟩ := bound run
  obtain ⟨b, _, run⟩ := bound run
  split at run
  · cases same run
  obtain ⟨_, _, run⟩ := bound run
  obtain ⟨⟨_, r1⟩, receive, run⟩ := bound run
  obtain ⟨_, _, run⟩ := bound run
  cases same run
  exact Edges.roce_receive receive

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
    {fix : Fixed SwitchArm.Facts SideRecords (Option spray.DecodedPath)} {replies : Replies (Role Kept)}
    {course : Course} {good : SwitchArm.Kept → Prop} {reached : Reached Kept}

/-- **RoCE data at a host** is the step `roceDataReplies`, on the shipped
    `host_remote_arrival`, in every run. Stages may wait for the bytes of the flow. -/
theorem roce_data
    (owned : ExactStateOwnership image) (ids : UniqueNodeIds image) (distinct : ∀ p, (course p).Nodup)
    (routes : Routes d .HostRemoteArrival (scalar.host.TransitionState.host_remote_arrival HPCC SPRAY))
    (separate : Edges.Separate net) (selecting : SPRAY = true → Selecting net)
    (listed : Listed image fix.identity) (returns : Returns image net fix.identity course)
    (begin' : Starting SPRAY image net course fix.identity reached)
    (sized : ∀ t, fits t ↔ Edges.Fits net t)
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
  obtain ⟨t, i, rs, position, receiver, r', count, arrival, answer, ready, record, total, next, sourced, wake, out, stages, index,
    causes, w, x1, mid, slot, has, found, at', nodes, arrive, respond, carries, counts, T, booked, sent, act⟩ :=
    roce_data_does real.whole real.store ran
  obtain rfl : t = t0 := Option.some.inj (T.host.symm.trans host)
  have named : e.descriptor.id = a.payload := UScalar.eq_of_val_eq (stored_id real.store stored)
  have identity : fix.identity a.payload.val = some (factsOf e.descriptor) :=
    run.known there _ _ (identity_whole stored (by rw [data]; simp [kindOf]))
  have other : (image.packetIdentity a.payload.val).kind ≠ .feedback := by
    rw [listed.packet identity]; simp [factsOf, data, kindOf]
  have shape := answer_made respond
  rw [own] at respond
  let s₁ : RustTime.image.HostState := { t with
    tx_ready_pending := wake, next_payload_seq := next, sourced_packets := sourced, received_packets := total
    roce_receivers := some (rs.set position r') }
  have hears : Reception net t s₁ := by
    obtain ⟨⟨flow, size⟩, edges⟩ := arrive_edges arrive
    refine ⟨rfl, rfl, fun all r mem => ?_, ?_, rfl, rfl, ⟨rfl, fun _ => rfl⟩⟩
    · simp only [receiversOf, s₁, Option.map_some, Option.getD_some, Slice.set_val_eq] at mem
      simp only [receiversOf, has, Option.map_some, Option.getD_some] at all
      rcases List.mem_or_eq_of_mem_set mem with old | rfl
      · exact all r old
      · obtain ⟨r0, there', called⟩ := position_flow found
        obtain rfl : r0 = receiver := Option.some.inj (there'.symm.trans at')
        have called : r0.flow = e.descriptor.flow := Result.ok_injective called
        have before := all r0 (List.mem_of_getElem? at')
        have packet : Edged net e.descriptor.flow (header.psn.val + e.descriptor.size_bytes.val) :=
          edged_here run (fun t is => Edges.bounded t ((sized t).1 is)) there stored (by rw [data]; simp [kindOf]) (by simp [factsOf, edgeOf, data])
        rw [flow, called]
        exact edges _ (called ▸ before) packet
    · simp only [Receivers.fixed, receiversOf, s₁, has, Option.map_some, Option.getD_some, Slice.set_val_eq]
      rw [set_view at' (fun r => (r.flow, r.ack_size_bytes)) (by simp only [flow, size])]
  -- The shipped handler releases the stages without spraying. Beside such a receiver no TCP flow has a choice of paths.
  have static : false = SPRAY ∨ Unsteered net e.descriptor.flow ∧ Straight net := by
    cases on : SPRAY with
    | false => exact .inl rfl
    | true =>
      obtain ⟨r0, there', called⟩ := position_flow found
      have called : r0.flow = e.descriptor.flow := Result.ok_injective called
      have mem : r0 ∈ (receiversOf t).roce := by
        simp only [receiversOf, has, Option.map_some, Option.getD_some]; exact List.mem_of_getElem? there'
      exact .inr (called ▸ selecting on _ (heard_pair (run.still there) T.host mem))
  refine received (S := false) (how := static.imp_right fun s => ⟨rfl, s.2⟩) (straight := static.imp_right (·.1)) (ends := some .Delivered) (t₀ := s₁) (hops := none) (echoes := false) owned ids distinct listed returns begin'
    (fun t => (sized t).2) run given
    buf held rest' sync wf live mem owner rfl role ran' own call real.whole slot counts T nofun sent act empty other target here named ?_ ?_
    ⟨rfl, rfl, rfl, rfl⟩ hears rfl (blocks := none) rfl rfl ?_
    (logged := by exact ⟨e, stored, booked⟩) (trimmed := delivered_whole stored (by rw [data]; simp [kindOf]))
  · cases answer with
    | none => obtain rfl : out = none := carries; exact shape
    | some answer =>
      obtain ⟨reply, made, rfl⟩ := carries
      obtain ⟨id, counter⟩ := shape
      obtain ⟨taken, mark, kind', flow⟩ := reply_made made
      exact ⟨by rw [taken, id, nodes, own], counter, mark, kind', flow⟩
  · intro q is
    cases answer with
    | none => obtain rfl : out = none := carries; cases is
    | some answer =>
      obtain ⟨reply, made, rfl⟩ := carries
      cases is
      obtain ⟨_, _, kind', _⟩ := reply_made made
      obtain ⟨flow, ends⟩ := Edges.roce_reply made
      obtain ⟨r0, there', called⟩ := position_flow found
      obtain rfl : r0 = receiver := Option.some.inj (there'.symm.trans at')
      have called : r0.flow = e.descriptor.flow := Result.ok_injective called
      have flow' := (arrive_edges arrive).1.1
      have mem : r' ∈ (receiversOf s₁).roce := by
        simp only [receiversOf, s₁, Option.map_some, Option.getD_some, Slice.set_val_eq]
        exact List.mem_of_getElem? (List.getElem?_set_self (List.getElem?_eq_some_iff.mp at').1)
      refine hears.answer_fits sized run there T.host stored (by rw [data]; rfl) kind' flow (fun is => nomatch (undated ends).symm.trans is)
        (by rw [data]; exact edge_ordinary ends) ?_
        (fun is => nomatch (not_nscc ends).symm.trans is) fun k is =>
        ⟨separate, r', mem, flow'.trans (called.trans flow.symm), ?_⟩
      · rw [show (reply.flow, reply.size_bytes) = (r'.flow, r'.ack_size_bytes) from Prod.ext
          (flow.trans (called.symm.trans flow'.symm)) ((Sizes.roce_reply made).trans (Sizes.roce_answer respond))]
        exact roce_row mem
      · rw [← Edges.roce_answer respond]; exact Option.some.inj (ends.symm.trans is)
  · intro s' ms c eq input first arrived
    refine includes ⟨e.descriptor, header, rs, position, receiver, r', count, t.in_service, arrival, answer, ready, record,
      total, next, sourced, wake, out, i, ms, c, _, (brought run there live.1 call stored).1, data, free, has, found, at', nodes, rfl,
      arrive, respond, carries, slot, rfl, ?_, ?_, rfl⟩
    · simp only [first, input] at arrived; rw [eq] at arrived; exact arrived
    · simp only [first]; rw [eq]; rfl

end

end DispatchProof.HostArm
