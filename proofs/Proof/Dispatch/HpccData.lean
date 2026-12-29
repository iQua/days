import Proof.Dispatch.RoceData
import Proof.Dispatch.HpccFeedback

/-! # HPCC data, as a case of `host_remote_arrival`

The packet brings the INT record of its path. The host takes the record out of its table, the
Go-back-N receiver of the flow reacts to the packet (`hpcc::receive_data`), and the packet
ends. If the receiver sends an ACK or a NACK, the answer gets the record and takes its place
in the source order of the queue. The stages that wait for the bytes of the flow count them,
and those that are ready start (`Arrived`). -/

namespace DispatchProof.HostArm

open Aeneas Aeneas.Std Result RustTime DaysExecutor DispatchSpec EventProof FelProof.Live
open Model Completion SwitchArm

variable {sentBits : SentBits}

attribute [local simp] core.result.Result.Insts.CoreOpsTry.branch
  core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual

/-- **`put_int`** adds one record and keeps those of the other packets. -/
theorem int_put {link link' : Option image.HostPfcState} {flow : event.FlowId} {record : hpcc.HpccPacketInt}
    (run : scalar.host.put_int link flow record = ok (.Ok (), link')) :
    recordIn (recordsOf link') record.payload.val = some record.hops ∧
      (∀ q, q ≠ record.payload.val → recordIn (recordsOf link') q = recordIn (recordsOf link) q) ∧
      unrecorded link' = unrecorded link ∧ waitingOf link' = waitingOf link ∧ ∀ n, turnsOf n link' = turnsOf n link := by
  unfold scalar.host.put_int at run
  rcases link with _ | ⟨a, b, _ | (_ | _ | _), n⟩
  all_goals simp only [image.HostPfcState.hpcc_state_mut, bind_ok] at run
  all_goals first
    | (cases (Prod.mk.inj (same run)).1; done)
    | (obtain ⟨⟨o, table⟩, insert, run⟩ := bound run
       cases o with
       | false => cases (Prod.mk.inj (same run)).1
       | true =>
         cases same run
         obtain ⟨mine, others⟩ := inserted insert
         exact ⟨mine, others, rfl, rfl, fun _ => rfl⟩)

/-! ## The step of the protocol -/

/-- **What HPCC data does to a host.** `carried` is the record that the packet brought. -/
def hpccDataReplies (sent : Sent) (carried : Carried) : Replies (Role Kept)
  | .switch, _, _, _, _ => False
  | .host, input, a, plan, timer =>
    let st := input.privateState.rest.state
    ∃ (packet : RustTime.image.PacketDescriptor) (header : hpcc.HpccDataHeader)
      (rs : Slice RustTime.image.RoceReceiverState) (position : Usize) (receiver r' : RustTime.image.RoceReceiverState)
      (count : U64) (busy : Option event.PayloadId) (step : scalar.hpcc.ReceiverStep) (total next sourced : U64)
      (wake : Bool) (hops : Hops) (i : stage_index.HostStageSlot) (ms : List Begun) (c : Board) (first : Plan Kept),
      Brings sent a packet ∧ packet.kind = .HpccData header ∧ st.roce_receivers = some rs ∧
      scalar.flow_position image.RoceReceiverState.Insts.Days_executorScalarOfFlow rs packet.flow = ok (some position) ∧
      rs.val[position.val]? = some receiver ∧ count.val = input.privateState.rest.net.nodes.val.length ∧
      (busy.map (·.val)).toList = input.committedService ∧
      scalar.hpcc.receive_data a.target count receiver packet header a.key.time_ns st.received_packets st.next_payload_seq
        st.sourced_packets busy.isNone input.privateState.wake = ok (.Ok step, r', total, next, sourced, wake) ∧
      carried a.payload.val a.target.val = some hops ∧ input.privateState.rest.index = some i ∧
      first = settles input a { st with
        roce_receivers := some (rs.set position r'), received_packets := total, next_payload_seq := next
        sourced_packets := sourced } wake (step.feedback.map (·, step.ready)) false (some hops) (ends := some .Delivered) ∧
      Arrived input.privateState.rest.net a.target a.key.time_ns packet.flow
        (.Segment header.psn (core.convert.num.FromU64U32.from header.payload_bytes) step.advance) (boardAfter input first i) ms c ∧
      plan = withStarts first i c ms ∧ timer = none

/-- The packet of the event is HPCC data. -/
def HpccData (x : Rust) (_ : RustTime.image.NodeDescriptor) (a : Raw) : Prop :=
  ∃ e header, packets x a.payload.val = some e ∧ e.descriptor.kind = .HpccData header

/-- **`host_remote_arrival` gives HPCC data to its handler**, at the flow's target. -/
theorem hpcc_data_routed {SPRAY : Bool} {x y : Rust} {node : image.NodeDescriptor} {a : Raw}
    {blank out : Children} {e : StoreSpec.Entry image.PacketDescriptor} {header : hpcc.HpccDataHeader}
    (store : StoreProof.StoreInv StoreProof.payloadOf x.packets) (stored : packets x a.payload.val = some e)
    (data : e.descriptor.kind = .HpccData header)
    (run : scalar.host.TransitionState.host_remote_arrival true SPRAY x node a blank = ok (.Ok (), y, out)) :
    (∃ f, flowOf x.image e.descriptor.flow = some f ∧ node.id = f.target) ∧
      scalar.host.TransitionState.host_hpcc_data_arrival x node a e.descriptor header blank = ok (.Ok (), y, out) := by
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
    cases same selective
    simp only [uncurry, core.result.Result.Insts.CoreOpsTry.branch, bind_ok, Bool.false_eq_true, ite_false] at run
    obtain ⟨r2, look, run⟩ := bound run
    cases r2 with
    | Err e => simp at run
    | Ok flow =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, data, ite_true] at run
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
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, data, ite_true] at run
    obtain ⟨r3, ends, run⟩ := bound run
    cases r3 with
    | Err e => simp at run
    | Ok _ =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at run
    exact ⟨⟨flow, at_end look ends⟩, run⟩

/-- **What the receiver leaves.** The packet ended in `w`. -/
theorem hpcc_data_does {x y : Rust} {node : image.NodeDescriptor} {a : Raw} {packet : image.PacketDescriptor}
    {header : hpcc.HpccDataHeader} {blank children : Children} (whole : x.local_node = none)
    (store : StoreProof.StoreInv StoreProof.payloadOf x.packets)
    (run : scalar.host.TransitionState.host_hpcc_data_arrival x node a packet header blank = ok (.Ok (), y, children)) :
    ∃ s i rs position receiver r' count step total next sourced wake hops pfc stages index causes w x1 mid,
      (indices x.hosts)[node.state_slot.val]? = some i ∧
      s.roce_receivers = some rs ∧
      scalar.flow_position image.RoceReceiverState.Insts.Days_executorScalarOfFlow rs packet.flow = ok (some position) ∧
      rs.val[position.val]? = some receiver ∧ count.val = x.image.nodes.val.length ∧
      scalar.hpcc.receive_data node.id count receiver packet header a.key.time_ns s.received_packets s.next_payload_seq
        s.sourced_packets s.in_service.isNone s.tx_ready_pending = ok (.Ok step, r', total, next, sourced, wake) ∧
      recordIn (recordsOf s.pfc) packet.id.val = some hops ∧
      Moves s.pfc pfc packet.id.val (step.feedback.map (·.id.val)) (some hops) ∧
      (unrecorded pfc = unrecorded s.pfc ∧ waitingOf pfc = waitingOf s.pfc ∧ ∀ n, turnsOf n pfc = turnsOf n s.pfc) ∧
      scalar.record_inbound_progress (lentSenders s.generators) (lentStages s.stages) i.index packet.flow
        (.Segment header.psn (core.convert.num.FromU64U32.from header.payload_bytes) step.advance) node.id noCauses =
          ok (.Ok (), lentSenders s.generators, stages, index, causes) ∧
      Taken x w node.state_slot.val packet s { s with
        tx_ready_pending := wake, next_payload_seq := next, sourced_packets := sourced, received_packets := total
        pfc := pfc, roce_receivers := some (rs.set position r'), stages := keptStages stages } (some { i with index := index }) ∧
      Completion.Wrote [.arrived packet a.key .Delivered] x w ∧
      AnswerSent false x w x1 packet node a blank mid (step.feedback.map (·, step.ready)) ∧
      scalar.host.TransitionState.activate_causes false x1 node a causes mid = ok (.Ok (), y, children) := by
  unfold scalar.host.TransitionState.host_hpcc_data_arrival at run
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
  obtain ⟨⟨o, link⟩, take, run⟩ := bound run
  simp only [uncurry] at run
  cases o with
  | none => simp at run
  | some record =>
  rw [pfc] at take
  obtain ⟨mine, others, plain⟩ := int_taken take
  dsimp only at run
  obtain ⟨⟨o, restore⟩, look, run⟩ := bound run
  simp only [uncurry] at run
  cases o with
  | none => simp at run
  | some receiver =>
  obtain ⟨rs, position, has, found, at', wrote⟩ := receiver_lent look
  dsimp only at run
  obtain ⟨⟨r2, r', total, next, sourced, wake⟩, receive, run⟩ := bound run
  simp only [uncurry] at run
  cases r2 with
  | Err e => simp at run
  | Ok step =>
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, lift] at run
  obtain ⟨⟨r3, gs, st, index', causes'⟩, progress, run⟩ := bound run
  simp only [uncurry] at run
  cases r3 with
  | Err e => simp at run
  | Ok _ =>
  obtain rfl := no_causes blank'
  rw [gens, plans] at progress
  obtain ⟨rfl, -, -, -⟩ := noted (fixed := plannedOf) (fun _ _ => rfl) progress
  rw [received, seq, sourced0, busy, pending] at receive
  have facts := And.intro found (And.intro at' (And.intro (Arrival.node_count convert read) receive))
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at run
  -- The packet ends, for any table that the host has then.
  have ended : ∀ {link'} {w : Rust}, scalar.host.TransitionState.deliver false (back (.Ok ({ v with
        generators := lentSenders s.generators, stages := st
        tx_ready_pending := wake, next_payload_seq := next, sourced_packets := sourced
        received_packets := total, pfc := link', roce_receivers := restore (some r') }, index'))) node.id a packet .Delivered =
          ok (.Ok (), w) →
      Taken x w node.state_slot.val packet s { s with
        tx_ready_pending := wake, next_payload_seq := next, sourced_packets := sourced, received_packets := total
        pfc := link', roce_receivers := some (rs.set position r'), stages := keptStages st } (some { i with index := index' }) ∧
      Completion.Wrote [.arrived packet a.key .Delivered] x w := by
    intro link' w ends
    obtain ⟨hs, eq, kept, state⟩ := put st index' wake next sourced total link' (some (rs.set position r')) v.roce_selective
    rw [selective] at state
    rw [wrote] at ends
    have ends : scalar.host.TransitionState.deliver false { x with hosts := hs } node.id a packet .Delivered =
        ok (.Ok (), w) := eq ▸ ends
    exact ⟨quiet (mark := some { i with index := index' }) store (.inl rfl) host ⟨hs, x.spray, x.mechanism_transitions, rfl⟩ kept state (.of rfl rfl) ends,
      (HostReply.delivered_wrote (x := { x with hosts := hs }) store (.inl rfl) ends).frame rfl rfl⟩
  cases answer : step.feedback with
  | none =>
    simp only [answer] at run
    obtain ⟨⟨r5, w⟩, ends, run⟩ := bound run
    simp only [uncurry] at run
    cases r5 with
    | Err e => simp at run
    | Ok _ =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at run
    exact ⟨s, i, rs, position, receiver, r', count, step, total, next, sourced, wake, record.hops, link, st, index', causes', _, _, _,
      slot,       receivers ▸ has, facts.1, facts.2.1, facts.2.2.1, facts.2.2.2, mine,
      ⟨by simp [answer], fun q other _ => others q other⟩, plain, progress, (ended ends).1, (ended ends).2, by rw [answer]; exact ⟨rfl, rfl⟩, run⟩
  | some reply =>
    simp only [answer] at run
    obtain ⟨⟨r4, link'⟩, give, run⟩ := bound run
    simp only [uncurry] at run
    cases r4 with
    | Err e => simp at run
    | Ok _ =>
    obtain ⟨new, older, plain'⟩ := int_put give
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at run
    obtain ⟨⟨r5, w⟩, ends, run⟩ := bound run
    simp only [uncurry] at run
    cases r5 with
    | Err e => simp at run
    | Ok _ =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at run
    obtain ⟨⟨r7, z, children'⟩, send, run⟩ := bound run
    simp only [uncurry] at run
    cases r7 with
    | Err e => simp at run
    | Ok _ =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at run
    refine ⟨s, i, rs, position, receiver, r', count, step, total, next, sourced, wake, record.hops, link', st, index', causes', w, _, _,
      slot,       receivers ▸ has, facts.1, facts.2.1, facts.2.2.1, facts.2.2.2, mine, ⟨?_, fun q other differs => ?_⟩,
      ⟨plain'.1.trans plain.1, plain'.2.1.trans plain.2.1, fun n => (plain'.2.2 n).trans (plain.2.2 n)⟩, progress, (ended ends).1, (ended ends).2, by rw [answer]; exact ⟨_, nofun, send⟩, run⟩
    · intro q is
      obtain rfl : reply.id.val = q := by simpa [answer] using is
      exact new
    · have differs : q ≠ reply.id.val := fun eq => differs (by simp [answer, eq])
      exact (older q differs).trans (others q other)

/-- A fresh id comes from the counter of the host. -/
theorem hpcc_allocated {node : event.NodeId} {count next sourced next' sourced' : U64} {id : event.PayloadId}
    (run : scalar.hpcc.allocate node count next sourced = ok (.Ok id, next', sourced')) :
    id.val = idOf count.val node.val next.val ∧ next'.val = next.val + 1 := allocated run

/-- **The receiver's answer** is unmarked feedback of the packet's flow with a new id, and the
    receiver has done the Go-back-N step. -/
theorem hpcc_received {node : event.NodeId} {count now received next sourced received' next' sourced' : U64}
    {receiver r' : image.RoceReceiverState} {packet : image.PacketDescriptor} {header : hpcc.HpccDataHeader}
    {idle pending wake : Bool} {step : scalar.hpcc.ReceiverStep}
    (run : scalar.hpcc.receive_data node count receiver packet header now received next sourced idle pending =
      ok (.Ok step, r', received', next', sourced', wake)) :
    (∃ action, roce.receive receiver header.psn (core.convert.num.FromU64U32.from header.payload_bytes) now = ok (action, r')) ∧
      match step.feedback with
      | none => next' = next
      | some f => f.id.val = idOf count.val node.val next.val ∧ next'.val = next.val + 1 ∧ f.ecn_marked = false ∧
          kindOf f.kind = .feedback ∧ f.flow = packet.flow := by
  unfold scalar.hpcc.receive_data at run
  obtain ⟨bytes, eq, run⟩ := bound run
  obtain rfl := same eq
  split at run
  · cases same run
  split at run
  · cases same run
  obtain ⟨_, _, run⟩ := bound run
  obtain ⟨b, _, run⟩ := bound run
  split at run
  · cases same run
  obtain ⟨⟨action, r1⟩, receive, run⟩ := bound run
  obtain ⟨_, _, run⟩ := bound run
  obtain ⟨_, _, run⟩ := bound run
  obtain ⟨res, _, run⟩ := bound run
  cases res with
  | Err e => simp at run
  | Ok _ =>
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at run
  obtain ⟨send, _, run⟩ := bound run
  cases send with
  | false =>
    simp only [Bool.false_eq_true, ite_false] at run
    cases same run
    exact ⟨⟨action, receive⟩, rfl⟩
  | true =>
  simp only [ite_true] at run
  obtain ⟨⟨r2, next1, sourced1⟩, alloc, run⟩ := bound run
  simp only [uncurry] at run
  cases r2 with
  | Err e => simp at run
  | Ok id =>
  obtain ⟨named, counter⟩ := hpcc_allocated alloc
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at run
  obtain ⟨_, _, run⟩ := bound run
  obtain ⟨_, _, run⟩ := bound run
  obtain ⟨_, _, run⟩ := bound run
  obtain ⟨_, _, run⟩ := bound run
  obtain ⟨_, _, run⟩ := bound run
  split at run <;> (cases same run; exact ⟨⟨action, receive⟩, named, counter, rfl, rfl, rfl⟩)

section
variable {image : SimulationImage (family (Role Kept))} {SPRAY : Bool} {A Y : Type}
    {d : Driver A Rust Y} {net : RustTime.image.SimulationImage} {fits : SwitchArm.Facts → Prop}
    {fix : Fixed SwitchArm.Facts (Option Hops) (Option spray.DecodedPath)} {replies : Replies (Role Kept)}
    {course : Course} {good : SwitchArm.Kept → Prop} {reached : Reached Kept}

/-- **HPCC data at a host** is the step `hpccDataReplies`, on the shipped
    `host_remote_arrival`, in every run with HPCC. Stages may wait for the bytes of the flow. -/
theorem hpcc_data
    (owned : ExactStateOwnership image) (ids : UniqueNodeIds image) (distinct : ∀ p, (course p).Nodup)
    (routes : Routes d .HostRemoteArrival (scalar.host.TransitionState.host_remote_arrival true SPRAY)) (plain : SPRAY = false)
    (separate : Edges.Separate net)
    (listed : Listed image fix.identity) (returns : Returns image net fix.identity course)
    (begin' : Starting SPRAY image net course fix.identity reached)
    (sized : ∀ t, fits t ↔ Edges.Fits net t)
    (includes : ∀ {input a plan timer}, hpccDataReplies fix.content fix.carried .host input a plan timer →
      replies .host input a plan timer)
    (run : InRun d image (reads SPRAY net fits payloads) course fix .HostRemoteArrival
      (Answers image replies) reached)
    (given : Fits image net reached)
    (buf : TimerBuffer d (view (hostStorage sentBits) image (Inv sentBits image (hosts sentBits) good course payloads reached)))
    (held : buf.held = (hostStorage sentBits).timers)
    (rest' : buf.rest = Rest (hostStorage sentBits) image (Inv sentBits image (hosts sentBits) good course payloads reached)) :
    HandlesCase buf image (Answers image replies) fix.marks .HostRemoteArrival HpccData := by
  intro x shown before n h a old children slot this case sync wf live mem owner role _ _ ran
  subst this plain
  have call := arrives role
  have there := sync.valid.2.2.2.2.2.2.2.2.2
  have real := sync.valid.2.2.1
  have own : n.id = a.target := UScalar.eq_of_val_eq owner
  have ran' := ran
  obtain ⟨blank, empty, ran⟩ := routes ran
  obtain ⟨e, header, stored, data⟩ := case
  obtain ⟨⟨f, target, here⟩, ran⟩ := hpcc_data_routed real.store stored data ran
  obtain ⟨t, i, rs, position, receiver, r', count, step, total, next, sourced, wake, hops, pfc, stages, index, causes, w, x1, mid, slot,
    has, found, at', nodes, receive, brings, moves, plain, counts, T, booked, sent, act⟩ := hpcc_data_does real.whole real.store ran
  have named : e.descriptor.id = a.payload := UScalar.eq_of_val_eq (stored_id real.store stored)
  rw [named] at brings moves
  have identity : fix.identity a.payload.val = some (factsOf e.descriptor) :=
    run.known there _ _ (by change (packets x a.payload.val).map _ = _; rw [stored]; rfl)
  have other : (image.packetIdentity a.payload.val).kind ≠ .feedback := by
    rw [listed.packet identity]; simp [factsOf, data, kindOf]
  have carried := brought_record run there live.1 call mem owner (Prod.mk.inj role).1.symm T.host brings
  rw [own] at receive
  obtain ⟨⟨action, gone⟩, shape⟩ := hpcc_received receive
  let s₁ : RustTime.image.HostState := { t with
    tx_ready_pending := wake, next_payload_seq := next, sourced_packets := sourced, received_packets := total
    pfc := pfc, roce_receivers := some (rs.set position r') }
  have hears : Reception net t s₁ := by
    obtain ⟨⟨flow, size⟩, edges⟩ := Edges.roce_receive gone
    refine ⟨rfl, rfl, fun all r mem => ?_, ?_, rfl, plain.2⟩
    · simp only [receiversOf, s₁, Option.map_some, Option.getD_some, Slice.set_val_eq] at mem
      simp only [receiversOf, has, Option.map_some, Option.getD_some] at all
      rcases List.mem_or_eq_of_mem_set mem with old | rfl
      · exact all r old
      · obtain ⟨r0, there', called⟩ := position_flow found
        obtain rfl : r0 = receiver := Option.some.inj (there'.symm.trans at')
        have called : r0.flow = e.descriptor.flow := Result.ok_injective called
        have before := all r0 (List.mem_of_getElem? at')
        have packet : Edged net e.descriptor.flow (header.psn.val + header.payload_bytes.val) :=
          edged_here run (fun t is => Edges.bounded t ((sized t).1 is)) there stored (by simp [factsOf, edgeOf, data])
        rw [flow, called]
        exact edges _ (called ▸ before) (by rw [core.convert.num.FromU64U32.from_val_eq]; exact packet)
    · simp only [Receivers.fixed, receiversOf, s₁, has, Option.map_some, Option.getD_some, Slice.set_val_eq]
      rw [set_view at' (fun r => (r.flow, r.ack_size_bytes)) (by simp only [flow, size])]
  have pfc' : Moves t.pfc pfc a.payload.val ((step.feedback.map (·, step.ready)).map (·.1.id.val)) (some hops) := by
    cases answer : step.feedback <;> (rw [answer] at moves; exact moves)
  refine received (SPRAY := false) (ends := some .Delivered) (t₀ := s₁) (hops := some hops) (echoes := false) owned ids distinct listed returns begin'
    (fun t => (sized t).2) run given buf held rest' sync wf live mem owner rfl role ran' own call real.whole slot counts T nofun sent act empty other target here named
    ?_ ?_ ⟨rfl, rfl, rfl, rfl⟩ hears pfc' ?_
    (logged := by exact ⟨e, stored, booked⟩)
  · cases answer : step.feedback with
    | none => rw [answer] at shape; exact shape
    | some reply =>
      rw [answer] at shape
      obtain ⟨id, counter, mark, kind', flow⟩ := shape
      exact ⟨by rw [id, nodes], counter, mark, kind', flow⟩
  · intro q is
    obtain ⟨reply, answer, rfl⟩ := Option.map_eq_some_iff.mp is
    rw [answer] at shape
    obtain ⟨_, _, _, kind', flow⟩ := shape
    obtain ⟨r0, there', called⟩ := position_flow found
    obtain rfl : r0 = receiver := Option.some.inj (there'.symm.trans at')
    have called : r0.flow = e.descriptor.flow := Result.ok_injective called
    obtain ⟨⟨flow', size'⟩, _⟩ := Edges.roce_receive gone
    have mem : r' ∈ (receiversOf s₁).roce := by
      simp only [receiversOf, s₁, Option.map_some, Option.getD_some, Slice.set_val_eq]
      exact List.mem_of_getElem? (List.getElem?_set_self (List.getElem?_eq_some_iff.mp at').1)
    refine hears.answer_fits sized run there T.host stored (by rw [data]; rfl) kind' flow (fun is => nomatch (undated (Edges.hpcc_reply data receive answer)).symm.trans is) ?_ fun k is =>
      ⟨separate, r', mem, flow'.trans (called.trans flow.symm), ?_⟩
    · rw [show (reply.flow, reply.size_bytes) = (r'.flow, r'.ack_size_bytes) from Prod.ext
        (flow.trans (called.symm.trans flow'.symm)) ((Sizes.hpcc_answer receive answer).trans size'.symm)]
      exact roce_row mem
    · exact Option.some.inj ((Edges.hpcc_reply data receive answer).symm.trans is)
  · intro s' ms c eq input first arrived
    have state : erase s' = { erase t with
        roce_receivers := some (rs.set position r'), received_packets := total, next_payload_seq := next
        sourced_packets := sourced, stages := keptStages stages } := by
      rw [eq]; simp only [erase, s₁, plain.1]
    refine includes ⟨e.descriptor, header, rs, position, receiver, r', count, t.in_service, step, total, next, sourced, wake,
      hops, i, ms, c, _, (brought run there live.1 call stored).1, data, has, found, at', nodes, rfl, receive, carried, slot, rfl, ?_, ?_,
      rfl⟩
    · simp only [first, input] at arrived; rw [state, eq] at arrived; exact arrived
    · simp only [first]; rw [state, eq]; rfl

end

end DispatchProof.HostArm
