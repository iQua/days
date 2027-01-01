import Proof.Dispatch.ArrivalRoute
import Proof.Dispatch.RoceData
import Proof.Dispatch.RoceFeedback
import Proof.Dispatch.SelectiveAnswer

/-! # RoCE data for a selective receiver, as a case of `host_remote_arrival`

The receiver keeps the packets that arrive out of order (`receive_selective`), and the host
counts each packet. The packet ends. If the receiver answers, the answer carries its bitmap,
takes its place in the source order of the queue, and wakes an idle transmitter. The stages
that wait for the bytes of the flow count those that became contiguous, and the stages that
are ready start (`Arrived`). Per-packet spraying may be on or off. -/

namespace DispatchProof.HostArm

open Aeneas Aeneas.Std Result RustTime DaysExecutor DispatchSpec EventProof FelProof.Live
open Model Completion SwitchArm Sizes

variable {sentBits : SentBits}

attribute [local simp] core.result.Result.Insts.CoreOpsTry.branch
  core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual

/-- The host keeps the selective receiver `r` of the flow at this position. -/
def Selects (sel : roce_selective.HostSelectiveRoceState) (flow : event.FlowId) (position : Usize)
    (r : roce_selective.RoceSelectiveReceiverState) : Prop :=
  scalar.flow_position roce_selective.RoceSelectiveReceiverState.Insts.Days_executorScalarOfFlow sel.receivers flow =
    ok (some position) ∧ sel.receivers.val[position.val]? = some r

abbrev ReceiverBack := Option (roce_selective.RoceSelectiveReceiverState × Option U64) →
  Option roce_selective.HostSelectiveRoceState

/-- The selected receiver comes with a count exactly when this flow has one. -/
theorem selective_lent {selective : Option roce_selective.HostSelectiveRoceState} {flow : event.FlowId}
    {receiver : roce_selective.RoceSelectiveReceiverState} {counted : Option U64} {back : ReceiverBack}
    (run : scalar.selective.find_receiver_mut selective flow = ok (some (receiver, counted), back)) :
    ∃ sel position, selective = some sel ∧ Selects sel flow position receiver ∧
      counted = SelectiveProof.receivedOf sel flow ∧
      ∀ r' c', c'.isSome = counted.isSome → ∃ sel', back (some (r', c')) = some sel' ∧
        SelectiveProof.ReceiverPut sel flow (sel.receivers.set position r') c' sel' := by
  obtain ⟨sel, i, has, here, counter, search, _, _, put⟩ := SelectiveProof.find_receiver_spec run
  exact ⟨sel, i, has, ⟨search, here⟩, counter, put⟩

/-- The packet that carries the receiver's answer. -/
def Returned (packet : RustTime.image.PacketDescriptor) (ready : Bool) :
    Option scalar.selective.SelectiveFeedback → Option (RustTime.image.PacketDescriptor × Bool) → Prop
  | none, out => out = none
  | some answer, out => ∃ r, scalar.selective.reply packet answer = ok r ∧ out = some (r, ready)

/-- **What RoCE data does to a host with a selective receiver.** `out` is the answer, if the
    receiver sends one, with the word whether it wakes the transmitter. -/
def selectiveDataReplies (sent : Sent) : Replies (Role Kept)
  | .switch, _, _, _, _ => False
  | .host, input, a, plan, timer =>
    let st := input.privateState.rest.state
    ∃ (packet : RustTime.image.PacketDescriptor) (header : RustTime.image.RoceDataHeader)
      (counted counted' : Option U64) (back : ReceiverBack)
      (receiver r' : RustTime.roce_selective.RoceSelectiveReceiverState) (count : U64) (busy : Option event.PayloadId)
      (arrival : scalar.selective.SelectiveArrival) (answer : Option scalar.selective.SelectiveFeedback) (ready : Bool)
      (total next sourced : U64) (wake : Bool) (out : Option (RustTime.image.PacketDescriptor × Bool))
      (i : stage_index.HostStageSlot) (ms : List Begun) (c : Board) (first : Plan Kept),
      Brings sent a packet ∧ packet.kind = .RoceData header ∧
      scalar.selective.find_receiver_mut st.roce_selective packet.flow = ok (some (receiver, counted), back) ∧
      count.val = input.privateState.rest.net.nodes.val.length ∧
      (busy.map (·.val)).toList = input.committedService ∧
      scalar.selective.arrive receiver packet header = ok (.Ok arrival, r') ∧
      scalar.selective.answer a.target count a.key packet header r' arrival counted st.received_packets st.next_payload_seq
        st.sourced_packets busy.isNone input.privateState.wake false =
          ok (.Ok (answer, ready, none), counted', total, next, sourced, wake) ∧
      Returned packet ready answer out ∧ input.privateState.rest.index = some i ∧
      first = settles input a { st with
        roce_selective := back (some (r', counted')), received_packets := total
        next_payload_seq := next, sourced_packets := sourced } wake out (ends := some .Delivered) ∧
      Arrived input.privateState.rest.net a.target a.key.time_ns packet.flow
        (.Segment header.psn packet.size_bytes arrival.outcome.frontier_advance) (boardAfter input first i) ms c ∧
      plan = withStarts first i c ms ∧ timer = none

/-- The packet of the event is RoCE data for a selective receiver. -/
def SelectiveData (x : Rust) (n : RustTime.image.NodeDescriptor) (a : Raw) : Prop :=
  ∃ e header s sel position r, packets x a.payload.val = some e ∧ e.descriptor.kind = .RoceData header ∧
    (states x.hosts)[n.state_slot.val]? = some s ∧ s.roce_selective = some sel ∧
    Selects sel e.descriptor.flow position r

/-- **`host_remote_arrival` gives RoCE data to the selective receiver**, at the flow's target. -/
theorem selective_data_routed {HPCC SPRAY : Bool} {x y : Rust} {node : image.NodeDescriptor} {a : Raw}
    {blank out : Children} {e : StoreSpec.Entry image.PacketDescriptor} {header : image.RoceDataHeader}
    {s : image.HostState} {sel : roce_selective.HostSelectiveRoceState} {position : Usize}
    {r : roce_selective.RoceSelectiveReceiverState} (whole : x.local_node = none)
    (flag : x.has_selective_roce = true) (store : StoreProof.StoreInv StoreProof.payloadOf x.packets)
    (stored : packets x a.payload.val = some e) (data : e.descriptor.kind = .RoceData header)
    (host : (states x.hosts)[node.state_slot.val]? = some s) (has : s.roce_selective = some sel)
    (chosen : Selects sel e.descriptor.flow position r)
    (run : scalar.host.TransitionState.host_remote_arrival HPCC SPRAY true x node a blank = ok (.Ok (), y, out)) :
    (∃ f, flowOf x.image e.descriptor.flow = some f ∧ node.id = f.target) ∧
      scalar.host.TransitionState.host_roce_selective_data_arrival SPRAY x node a e.descriptor header blank =
        ok (.Ok (), y, out) := by
  unfold scalar.host.TransitionState.host_remote_arrival at run
  obtain ⟨r1, read, run⟩ := bound run
  cases r1 with
  | Err e => simp at run
  | Ok packet =>
  obtain ⟨e', stored', rfl⟩ := packet_read store read
  obtain rfl : e' = e := Option.some.inj (stored'.symm.trans stored)
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, flag, ite_true] at run
  obtain ⟨⟨r2, x1, out1⟩, selective, run⟩ := bound run
  unfold scalar.host.TransitionState.host_remote_arrival_maybe_selective at selective
  rw [data] at selective
  dsimp only at selective
  obtain ⟨r0, look, selective⟩ := bound selective
  cases r0 with
  | Err e => simp at selective; obtain ⟨rfl, rfl, rfl⟩ := selective; simp at run
  | Ok f0 =>
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at selective
  obtain ⟨b, away, selective⟩ := bound selective
  cases b with
  | true =>
    obtain ⟨rfl, rfl, rfl⟩ : _ ∧ _ ∧ _ := by simpa using selective
    simp at run
  | false =>
  simp only [Bool.false_eq_true, ite_false] at selective
  have here : node.id = f0.target := by
    simp only [core.cmp.PartialEq.ne.trait_default, core.cmp.PartialEq.ne.default,
      event.NodeId.Insts.CoreCmpPartialEqNodeId.eq, bind_ok, ok.injEq] at away
    simpa using (by simpa using away : f0.target = node.id).symm
  obtain ⟨r0, test, selective⟩ := bound selective
  have picks : r0 = .Ok true := by
    unfold scalar.host.TransitionState.has_selective_receiver at test
    obtain ⟨t, read', test⟩ := bound test
    cases t with
    | Err e =>
      simp at test
      rw [← test] at selective
      simp at selective; obtain ⟨rfl, rfl, rfl⟩ := selective; simp at run
    | Ok t =>
    obtain rfl := Option.some.inj (host.symm.trans (state_read whole read'))
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, has] at test
    have search := chosen.1
    unfold roce_selective.HostSelectiveRoceState.receivers at search
    rw [SelectiveProof.deref_refines, bind_ok, search, bind_ok] at test
    simpa using test.symm
  subst picks
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, ite_true] at selective
  obtain ⟨⟨r3, x2, out2⟩, call, selective⟩ := bound selective
  simp only [uncurry] at selective
  cases r3 with
  | Err e =>
    simp at selective; obtain ⟨rfl, rfl, rfl⟩ := selective; simp at run
  | Ok _ =>
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at selective
  cases same selective
  simp only [uncurry, core.result.Result.Insts.CoreOpsTry.branch, bind_ok, ite_true] at run
  cases same run
  refine ⟨⟨f0, ?_, here⟩, call⟩
  unfold scalar.TransitionState.flow at look
  unfold flowOf; rw [look]; rfl

private theorem granted {node : event.NodeId} {count next sourced : U64} {id : event.PayloadId}
    {v : core.result.Result event.PayloadId scalar.ExecutionError × U64 × U64}
    (run : scalar.selective.allocate node count next sourced = ok v)
    (go : core.result.Result.Insts.CoreOpsTry.branch v.1 = ok (.Continue id)) :
    id.val = idOf count.val node.val next.val ∧ v.2.1.val = next.val + 1 := by
  obtain ⟨r, next', sourced'⟩ := v
  cases went go
  exact allocated run

/-- The answer does not depend on the trace. -/
theorem answer_quiet {node : event.NodeId} {count received next sourced received' next' sourced' : U64}
    {key : event.EventKey} {packet : image.PacketDescriptor} {header : image.RoceDataHeader}
    {receiver : roce_selective.RoceSelectiveReceiverState} {arrival : scalar.selective.SelectiveArrival}
    {idle pending ready wake full : Bool} {answer : Option scalar.selective.SelectiveFeedback}
    {counted counted' : Option U64} {record : Option mechanism_trace.MechanismTransitionRecord}
    (run : scalar.selective.answer node count key packet header receiver arrival counted received next sourced idle pending full =
      ok (.Ok (answer, ready, record), counted', received', next', sourced', wake)) :
    scalar.selective.answer node count key packet header receiver arrival counted received next sourced idle pending false =
        ok (.Ok (answer, ready, none), counted', received', next', sourced', wake) ∧
      match answer with
      | none => next' = next
      | some f => f.payload.val = idOf count.val node.val next.val ∧ next'.val = next.val + 1 := by
  have quiet : Partnered
      (scalar.selective.answer node count key packet header receiver arrival counted received next sourced idle pending full)
      (scalar.selective.answer node count key packet header receiver arrival counted received next sourced idle pending false)
      fun v v' => ∀ q, v.1 = .Ok q → v' = (.Ok (q.1, q.2.1, none), v.2) ∧
        match q.1 with
        | none => v.2.2.2.1 = next
        | some f => f.payload.val = idOf count.val node.val next.val ∧ v.2.2.2.1.val = next.val + 1 := by
    unfold scalar.selective.answer
    alike
    all_goals first
      | (intro q eq; cases eq; done)
      | (intro q eq; cases eq; exact ⟨rfl, rfl⟩)
      | (intro q eq; cases eq; exact ⟨rfl, granted (by assumption) (by assumption)⟩)
  obtain ⟨_, run', facts⟩ := quiet _ run
  have facts := facts _ rfl
  exact ⟨facts.1 ▸ run', by cases answer <;> exact facts.2⟩

/-- **What the receiver leaves.** The packet ended in `w`. -/
theorem selective_data_does {SPRAY : Bool} {x y : Rust} {node : image.NodeDescriptor} {a : Raw}
    {packet : image.PacketDescriptor} {header : image.RoceDataHeader} {blank children : Children}
    (whole : x.local_node = none) (store : StoreProof.StoreInv StoreProof.payloadOf x.packets)
    (run : scalar.host.TransitionState.host_roce_selective_data_arrival SPRAY x node a packet header blank =
      ok (.Ok (), y, children)) :
    ∃ s i counted counted' back receiver r' count arrival answer ready record full total next sourced wake out stages index causes w x1 mid,
      (indices x.hosts)[node.state_slot.val]? = some i ∧
      scalar.selective.find_receiver_mut s.roce_selective packet.flow = ok (some (receiver, counted), back) ∧
      count.val = x.image.nodes.val.length ∧
      scalar.selective.arrive receiver packet header = ok (.Ok arrival, r') ∧
      scalar.selective.answer node.id count a.key packet header r' arrival counted s.received_packets s.next_payload_seq
        s.sourced_packets s.in_service.isNone s.tx_ready_pending full =
          ok (.Ok (answer, ready, record), counted', total, next, sourced, wake) ∧
      Returned packet ready answer out ∧
      scalar.record_inbound_progress (lentSenders s.generators) (lentStages s.stages) i.index packet.flow
        (.Segment header.psn packet.size_bytes arrival.outcome.frontier_advance) node.id noCauses =
          ok (.Ok (), lentSenders s.generators, stages, index, causes) ∧
      Taken x w node.state_slot.val packet s { s with
        tx_ready_pending := wake, next_payload_seq := next, sourced_packets := sourced, received_packets := total
        roce_selective := back (some (r', counted')), stages := keptStages stages }
          (some { i with index := index }) ∧
      Completion.Wrote [.arrived packet a.key .Delivered] x w ∧
      AnswerSent SPRAY x w x1 packet node a blank mid out ∧
      scalar.host.TransitionState.activate_causes SPRAY x1 node a causes mid = ok (.Ok (), y, children) := by
  unfold scalar.host.TransitionState.host_roce_selective_data_arrival at run
  obtain ⟨echoed, echo, run⟩ := bound run
  obtain ⟨r, convert, run⟩ := bound run
  obtain ⟨count, read, run⟩ := bound run
  obtain ⟨full, _, run⟩ := bound run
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
  | some pair =>
  obtain ⟨receiver, counted⟩ := pair
  rw [selective] at look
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
  obtain ⟨⟨r4, counted', total, next, sourced, wake⟩, respond, run⟩ := bound run
  simp only [uncurry] at run
  cases r4 with
  | Err e => simp at run
  | Ok q =>
  obtain ⟨answer, ready, record⟩ := q
  simp only [bind_ok] at run
  obtain ⟨⟨r5, w⟩, ends, run⟩ := bound run
  simp only [uncurry] at run
  cases r5 with
  | Err e => simp at run
  | Ok _ =>
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at run
  rw [received, seq, sourced0, busy, pending] at respond
  obtain ⟨hs, eq, kept, state⟩ := put st index' wake next sourced total v.pfc v.roce_receivers
    (restore (some (r', counted')))
  have ends : scalar.host.TransitionState.deliver SPRAY { x with hosts := hs } node.id a packet .Delivered =
      ok (.Ok (), w) := eq ▸ ends
  rw [pfc, receivers] at state
  have Q := quiet (mark := some { i with index := index' }) store (.inl rfl) host ⟨hs, x.spray, x.mechanism_transitions, rfl⟩ kept state (.of rfl rfl) ends
  obtain ⟨w', traced, run⟩ := bound run
  have T : Taken x w' node.state_slot.val packet s { s with
      tx_ready_pending := wake, next_payload_seq := next, sourced_packets := sourced, received_packets := total
      roce_selective := restore (some (r', counted')), stages := keptStages st }
        (some { i with index := index' }) := by
    cases record with
    | none => cases same traced; exact Q
    | some t => obtain ⟨trace, _, traced⟩ := bound traced; cases same traced; exact Q.traced trace
  have booked : Completion.Wrote [.arrived packet a.key .Delivered] x w' := by
    have first := HostReply.delivered_wrote (x := { x with hosts := hs }) store (.inl rfl) ends
    cases record with
    | none => cases same traced; exact first.frame rfl rfl
    | some t => obtain ⟨trace, _, traced⟩ := bound traced; cases same traced; exact first.frame rfl rfl
  cases answer with
  | none =>
    exact ⟨s, i, counted, counted', restore, receiver, r', count, arrival, none, ready, record, full, total, next, sourced, wake, none, st, index', causes',
      _, _, _, slot, look, Arrival.node_count convert read, arrive, respond, rfl, progress, T, booked, ⟨rfl, rfl⟩, run⟩
  | some answer =>
    dsimp only at run
    obtain ⟨reply, made, run⟩ := bound run
    obtain ⟨⟨r7, z, children'⟩, send, run⟩ := bound run
    simp only [uncurry] at run
    cases r7 with
    | Err e => simp at run
    | Ok _ =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at run
    exact ⟨s, i, counted, counted', restore, receiver, r', count, arrival, some answer, ready, record, full, total, next, sourced, wake,
      some (reply, ready), st, index', causes', _, _, _, slot, look, Arrival.node_count convert read, arrive, respond,
      ⟨reply, made, rfl⟩, progress, T, booked, ⟨echoed, fun _ => echo, send⟩, run⟩

/-- **The receiver keeps its flow and the size of its answers.** -/
theorem selective_fixed {receiver r' : roce_selective.RoceSelectiveReceiverState} {packet : image.PacketDescriptor}
    {header : image.RoceDataHeader} {arrival : scalar.selective.SelectiveArrival}
    (run : scalar.selective.arrive receiver packet header = ok (.Ok arrival, r')) :
    r'.flow = receiver.flow ∧ r'.ack_size_bytes = receiver.ack_size_bytes := by
  unfold scalar.selective.arrive at run
  obtain ⟨_, _, run⟩ := bound run
  obtain ⟨_, _, run⟩ := bound run
  obtain ⟨_, _, run⟩ := bound run
  obtain ⟨⟨o, r1⟩, receive, run⟩ := bound run
  have kept : r1.flow = receiver.flow ∧ r1.ack_size_bytes = receiver.ack_size_bytes := by
    refine (?_ : Holds _ fun v : Option roce_selective.SelectiveReceiveOutcome × roce_selective.RoceSelectiveReceiverState =>
      v.2.flow = receiver.flow ∧ v.2.ack_size_bytes = receiver.ack_size_bytes) _ receive
    unfold roce_selective.receive_selective
    follow
    all_goals exact ⟨rfl, rfl⟩
  simp only [uncurry] at run
  obtain ⟨r2, _, run⟩ := bound run
  cases r2 with
  | Err e => simp at run
  | Ok _ =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at run
    cases same run; exact kept

section
variable {image : SimulationImage (family (Role Kept))} {HPCC SPRAY : Bool} {A Y : Type}
    {d : Driver A Rust Y} {net : RustTime.image.SimulationImage} {fits : SwitchArm.Facts → Prop}
    {fix : Fixed SwitchArm.Facts SideRecords (Option spray.DecodedPath)} {replies : Replies (Role Kept)}
    {course : Course} {good : SwitchArm.Kept → Prop} {reached : Reached Kept}

/-- **RoCE data for a selective receiver** is the step `selectiveDataReplies`, on the
    shipped `host_remote_arrival`, in every run. Stages may wait for the bytes of the flow. -/
theorem selective_data
    (owned : ExactStateOwnership image) (ids : UniqueNodeIds image) (distinct : ∀ p, (course p).Nodup)
    (routes : ArrivalRoutes d HPCC SPRAY reached)
    (listed : Listed image fix.identity) (returns : Returns image net fix.identity course)
    (begin' : Starting SPRAY image net course fix.identity reached)
    (sized : ∀ t, fits t ↔ Edges.Fits net t)
    (includes : ∀ {input a plan timer}, selectiveDataReplies fix.content .host input a plan timer →
      replies .host input a plan timer)
    (run : InRun d image (reads SPRAY net fits payloads) course fix .HostRemoteArrival
      (Answers image replies) reached)
    (given : Fits image net reached)
    (buf : TimerBuffer d (view (hostStorage sentBits) image (Inv sentBits image (hosts sentBits) good course payloads reached)))
    (held : buf.held = (hostStorage sentBits).timers)
    (rest' : buf.rest = Rest (hostStorage sentBits) image (Inv sentBits image (hosts sentBits) good course payloads reached)) :
    HandlesCase buf image (Answers image replies) fix.marks .HostRemoteArrival SelectiveData := by
  intro x shown before n h a old children slot this case sync wf live mem owner role _ _ ran
  subst this
  have call := arrives role
  have there := sync.valid.2.2.2.2.2.2.2.2.2
  have real := sync.valid.2.2.1
  have own : n.id = a.target := UScalar.eq_of_val_eq owner
  have ran' := ran
  obtain ⟨blank, empty, ran⟩ := routes sync mem role ran
  obtain ⟨e, header, t0, sel0, position0, receiver0, stored, data, host, has0, chosen0⟩ := case
  have flag : x.has_selective_roce = true := by
    by_contra off
    have := (run.still there).plain (by simpa using off) t0 (List.mem_of_getElem? host)
    rw [has0] at this; cases this
  obtain ⟨⟨f, target, here⟩, ran⟩ := selective_data_routed real.whole flag real.store stored data host has0 chosen0 ran
  obtain ⟨t, i, counted, counted', back, receiver, r', count, arrival, answer, ready, record, full, total, next, sourced, wake, out, stages, index,
    causes, w, x1, mid, slot, look, nodes, arrive, respond, carries, counts, T, booked, sent, act⟩ :=
    selective_data_does real.whole real.store ran
  obtain rfl : t = t0 := Option.some.inj (T.host.symm.trans host)
  have named : e.descriptor.id = a.payload := UScalar.eq_of_val_eq (stored_id real.store stored)
  have identity : fix.identity a.payload.val = some (factsOf e.descriptor) :=
    run.known there _ _ (identity_whole stored (by rw [data]; simp [kindOf]))
  have other : (image.packetIdentity a.payload.val).kind ≠ .feedback := by
    rw [listed.packet identity]; simp [factsOf, data, kindOf]
  obtain ⟨respond, shape⟩ := answer_quiet respond
  obtain ⟨sel, position, has, chosen, _, put⟩ := selective_lent look
  obtain ⟨mode, packed⟩ := answer_packed respond
  obtain ⟨sel', wrote, changed⟩ := put r' counted' mode
  have kinds : ∀ f, answer = some f →
      (∃ h, f.kind = .RoceSelectiveAck h) ∨ ∃ h, f.kind = .RoceNsccAck h := by
    rintro f rfl
    cases reply : arrival.outcome.reply with
    | none => rw [reply] at packed; exact packed.elim
    | some ack =>
      rw [reply] at packed
      cases counted with
      | none => exact .inl ⟨ack, packed.2⟩
      | some _ => obtain ⟨_, _, h, _, k, _⟩ := packed; exact .inr ⟨h, k⟩
  rw [own] at respond
  let s₁ : RustTime.image.HostState := { t with
    tx_ready_pending := wake, next_payload_seq := next, sourced_packets := sourced, received_packets := total
    roce_selective := back (some (r', counted')) }
  have hears : Reception net t s₁ := by
    obtain ⟨flow, size⟩ := selective_fixed arrive
    refine ⟨rfl, ?_, fun all => all, rfl, rfl, rfl, ⟨rfl, fun _ => rfl⟩⟩
    change senderSide (back _) = senderSide t.roce_selective
    rw [wrote, has]
    simp only [senderSide, recorded, Option.map_some, roce_selective.HostSelectiveRoceState.senders,
      roce_selective.HostSelectiveRoceState.receivers, changed.rows, Slice.set_val_eq]
    rw [set_view chosen.2 (fun r => (r.flow, r.ack_size_bytes)) (by simp only [flow, size])]
  refine received (SPRAY := SPRAY) (ends := some .Delivered) (t₀ := s₁) (hops := none) (echoes := false) owned ids distinct listed returns begin'
    (fun t => (sized t).2) run given
    buf held rest' sync wf live mem owner rfl role ran' own call real.whole slot counts T
    (fun _ => ⟨e, stored, rfl, by rw [data]; rfl⟩) sent act empty other target here named ?_ ?_
    ⟨rfl, rfl, rfl, rfl⟩ hears rfl (blocks := none) rfl rfl ?_
    (logged := by exact ⟨e, stored, booked⟩) (trimmed := delivered_whole stored (by rw [data]; simp [kindOf]))
  · cases answer with
    | none => obtain rfl : out = none := carries; exact shape
    | some answer =>
      obtain ⟨reply, made, rfl⟩ := carries
      obtain ⟨id, counter⟩ := shape
      cases same made
      refine ⟨by rw [id, nodes, own], counter, rfl, ?_, rfl⟩
      rcases kinds _ rfl with ⟨h, k⟩ | ⟨h, k⟩ <;> change kindOf answer.kind = _ <;> rw [k] <;> rfl
  · intro q is
    cases answer with
    | none => obtain rfl : out = none := carries; cases is
    | some answer =>
      obtain ⟨reply, made, rfl⟩ := carries
      cases is
      have size := (Sizes.selective_reply made).trans (Sizes.selective_answer respond)
      cases same made
      obtain ⟨flow', _⟩ := selective_fixed arrive
      obtain ⟨r0, there', called⟩ := position_flow chosen.1
      obtain rfl : r0 = receiver := Option.some.inj (there'.symm.trans chosen.2)
      have called : r0.flow = e.descriptor.flow := Result.ok_injective called
      have row : Edges.selectiveRow s₁.roce_selective e.descriptor.flow answer.bytes := by
        simp only [Edges.selectiveRow, s₁, wrote, recorded, Option.map_some, Option.getD_some,
          roce_selective.HostSelectiveRoceState.receivers, changed.rows, Slice.set_val_eq]
        refine List.mem_map.mpr ⟨r', List.mem_of_getElem? (List.getElem?_set_self (List.getElem?_eq_some_iff.mp chosen.2).1), ?_⟩
        exact Prod.ext (flow'.trans called) size.symm
      refine hears.answer_fits sized run there T.host stored (by rw [data]; rfl) ?_ rfl ?_ ?_ (List.mem_append_right _ row) (fun _ => row) ?_
      · rcases kinds _ rfl with ⟨h, k⟩ | ⟨h, k⟩ <;> change kindOf answer.kind = _ <;> rw [k] <;> rfl
      · rcases kinds _ rfl with ⟨h, k⟩ | ⟨h, k⟩ <;> simp [k, dated]
      · rcases kinds _ rfl with ⟨h, k⟩ | ⟨h, k⟩ <;> simp [k, data, falconPacket]
      · rcases kinds _ rfl with ⟨h, k⟩ | ⟨h, k⟩ <;> simp [edgeOf, k]
  · intro s' ms c eq input first arrived
    refine includes ⟨e.descriptor, header, counted, counted', back, receiver, r', count, t.in_service, arrival, answer, ready,
      total, next, sourced, wake, out, i, ms, c, _, (brought run there live.1 call stored).1, data, look, nodes, rfl, arrive,
      respond, carries, slot, rfl, ?_, ?_, rfl⟩
    · simp only [first, input] at arrived; rw [eq] at arrived; exact arrived
    · simp only [first]; rw [eq]; rfl

end

end DispatchProof.HostArm
