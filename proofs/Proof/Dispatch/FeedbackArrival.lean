import Proof.Dispatch.PlainArrival
import Proof.Dispatch.HostBorrow
import Proof.Dispatch.TimerEffect
import Proof.Dispatch.TcpRoute

/-! # Plain feedback in `host_remote_arrival`

The host counts feedback at the sender if present and as a received packet
otherwise. With spraying it also records which path was congested. -/

namespace DispatchProof.HostArm

open Aeneas Aeneas.Std Result RustTime DaysExecutor DispatchSpec EventProof FelProof.Live
open Model Completion SwitchArm

variable {sentBits : SentBits}

attribute [local simp] core.result.Result.Insts.CoreOpsTry.branch
  core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual

/-! ## The congested path -/

/-- **A congestion note keeps every path choice.** It changes only the sprayer's table. -/
theorem path_noted {SPRAY : Bool} {x y : Rust} {packet : image.PacketDescriptor} {a : Raw}
    (run : scalar.host.TransitionState.note_marked_choice SPRAY x packet a = ok (.Ok (), y)) :
    (∃ sp, y = { x with spray := sp }) ∧ KeepsPaths x y := by
  have steers : Steered x → Steered y := fun before => before.noted run
  have table : ∀ {rt : scalar.SprayRuntime} {fs : scalar.SprayFlowStore}, x.spray = some rt →
      (Steered x → Steered { x with spray := some { rt with flows := fs } }) →
      (Steered x → Undrawing x { x with spray := some { rt with flows := fs } }) →
      KeepsPaths x { x with spray := some { rt with flows := fs } } := by
    intro rt fs has steers counts
    have choosing : Choosing x → Choosing { x with spray := some { rt with flows := fs } } := fun before =>
      ⟨fun _ eq => by cases eq; exact before.table rt has, steers before.steered, Remembers.kept before.memory rfl (by rw [has]; rfl)⟩
    exact ⟨choosing, fun before d _ _ => path_congr (x := x) (y := { x with spray := some { rt with flows := fs } }) rfl
      before (choosing before) (by change some _ = Option.map _ x.spray; rw [has]; rfl), by simp [has],
      fun _ p drawn => .inl (by simpa [drawnFor, has, choiceAt] using drawn), fun before => counts before.steered,
      fun _ _ ⟨_, is, was⟩ => .inl ⟨rt, has, by cases is; exact was⟩⟩
  have whole : (∃ sp, x = { x with spray := sp }) ∧ KeepsPaths x x := ⟨⟨x.spray, rfl⟩, .of rfl rfl⟩
  unfold scalar.host.TransitionState.note_marked_choice at run
  split at run
  case isFalse => cases same run; exact whole
  obtain ⟨o, _, run⟩ := bound run
  cases o with
  | none => cases same run; exact whole
  | some choice =>
  dsimp only at run
  unfold scalar.TransitionState.spray_record_marked_feedback at run
  split at run
  case h_1 => cases same run; exact whole
  rename_i plan is
  obtain ⟨b, _, run⟩ := bound run
  split at run
  case isTrue => cases same run; exact whole
  split at run
  case h_1 => cases same run; exact whole
  rename_i rt has
  obtain ⟨⟨o, back⟩, lent, run⟩ := bound run
  cases o with
  | none => cases same run; exact ⟨⟨_, rfl⟩, table has steers fun before => (Undrawing.borrowed before is has lent).1 rfl⟩
  | some p =>
  obtain ⟨sf, sec⟩ := p
  simp only [uncurry, spray.SprayFlowState.routed, bind_ok] at run
  split at run
  case isFalse => cases same run; exact ⟨⟨_, rfl⟩, table has steers fun before => (Undrawing.borrowed before is has lent).2 _ _ rfl _ rfl _⟩
  obtain ⟨⟨o1, back1⟩, _, run⟩ := bound run
  cases o1 with
  | none => cases same run
  | some fb =>
  dsimp only [uncurry] at run
  obtain ⟨⟨b1, fb1⟩, _, run⟩ := bound run
  dsimp only [uncurry] at run
  split at run
  · cases same run; exact ⟨⟨_, rfl⟩, table has steers fun before => (Undrawing.borrowed before is has lent).2 _ _ rfl { sf with feedback := back1 (some fb1) } rfl _⟩
  · cases same run

/-! ## The steps of the protocol -/

/-- One sender of the host is rewritten. -/
def resend (k : Kept) (position : Usize) (g : RustTime.image.FlowGeneratorState) : Kept :=
  { k with state := { k.state with generators := k.state.generators.set position g } }

/-- The plan of a call that changes only the private state. -/
def quietly (input : RoleState (family (Role Kept)) .host) (rest : Kept)
    (how : scalar.ArrivalDisposition := .Feedback) : Plan Kept :=
  { rest := rest, wake := input.privateState.wake, waiting := input.privateState.waiting
    join := ⟨false, [], [], [], input.serviceQueue⟩, ops := [], ends := some how }

/-- **The feedback that a host only counts**, because no call handles it: feedback without a
    transport, Swift feedback, HPCC feedback in a run without HPCC, selective feedback at a
    host without selective records, and an ACK with SACK blocks at a host where its sender has no SACK row (`row`). -/
def Tallied (HPCC selective row : Bool) : RustTime.image.PacketKind → Prop
  | .Feedback | .SwiftAck _ | .SwiftNack _ | .SwiftResourceNack _ => True
  | .TcpSackAck _ => row = false
  | .HpccAck _ | .HpccNack _ => HPCC = false
  | .RoceSelectiveAck _ | .RoceSelectiveNack _ | .RoceNsccAck _ => selective = false
  | _ => False

theorem Tallied.feedback {HPCC selective row : Bool} {kind : RustTime.image.PacketKind} (plain : Tallied HPCC selective row kind) :
    kindOf kind = .feedback ∧ image.PacketKind.is_feedback kind = ok true ∧ image.PacketKind.is_data kind = ok false := by
  cases kind <;> first | exact False.elim plain | exact ⟨rfl, rfl, rfl⟩

/-- **What plain feedback does to its host.** `count` is one more than the feedback of the
    flow's first source, or than the packets that the host received if it has no source of
    the flow. -/
def feedbackReplies (HPCC : Bool) (sent : Sent) : Replies (Role Kept)
  | .switch, _, _, _, _ => False
  | .host, input, a, plan, timer =>
    ∃ (packet : RustTime.image.PacketDescriptor) (i : stage_index.HostStageSlot) (count : U64) (rest : Kept)
      (how : scalar.ArrivalDisposition),
      Brings sent a packet ∧ Tallied HPCC input.privateState.rest.state.roce_selective.isSome
        (sacked input.privateState.rest.state.tcp_receivers packet.flow true) packet.kind ∧
      input.privateState.rest.index = some i ∧
      ((∃ position g, stage_index.HostStageIndex.first_generator i.index packet.flow = ok (some position, i.index) ∧
          input.privateState.rest.state.generators.val[position.val]? = some g ∧
          count.val = g.feedback.arrivals.val + 1 ∧
          rest = resend input.privateState.rest position { g with feedback := { g.feedback with arrivals := count } } ∧
          how = .Feedback) ∨
        (stage_index.HostStageIndex.first_generator i.index packet.flow = ok (none, i.index) ∧
          count.val = input.privateState.rest.state.received_packets.val + 1 ∧
          rest = { input.privateState.rest with
            state := { input.privateState.rest.state with received_packets := count } } ∧ how = .Delivered)) ∧
      plan = quietly input rest how ∧ timer = none

/-! ## The shipped handlers -/

/-- `flow_source_mut` finds no source of the flow. Its write-back changes nothing. -/
theorem unlent {x : Rust} {node : image.NodeDescriptor} {flow : event.FlowId}
    {back : core.result.Result (Option (Usize × scalar.SourceView)) scalar.ExecutionError → Rust}
    (whole : x.local_node = none)
    (run : scalar.TransitionState.flow_source_mut x node flow = ok (.Ok none, back)) :
    ∃ s i, (states x.hosts)[node.state_slot.val]? = some s ∧ (indices x.hosts)[node.state_slot.val]? = some i ∧
      stage_index.HostStageIndex.first_generator i.index flow = ok (none, i.index) ∧
      ∀ r, ∃ hs, back r = { x with hosts := hs } ∧ layout hs = layout x.hosts ∧ states hs = states x.hosts := by
  unfold scalar.TransitionState.flow_source_mut at run
  obtain ⟨r, slot, run⟩ := bound run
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
  simp only [stage_index.HostStageSlot.parts_mut, bind_ok, uncurry] at run
  obtain ⟨⟨o1, index'⟩, first, run⟩ := bound run
  have still : index' = i.index := by
    unfold stage_index.HostStageIndex.first_generator at first
    obtain ⟨_, _, first⟩ := bound first
    obtain ⟨_, note, first⟩ := bound first
    cases same note
    cases same first; rfl
  subst still
  cases o1 with
  | some found =>
    obtain ⟨⟨sv, putView⟩, source, run⟩ := bound run
    cases same run
  | none =>
  cases same run
  refine ⟨s, i, at' ▸ E.state, at' ▸ E.index, first, fun _ => ⟨_, rfl, ?_, ?_⟩⟩
  · exact E.kept _
  · rw [E.stored]
    obtain ⟨fits, eq⟩ := List.getElem?_eq_some_iff.mp E.state
    exact (congrArg _ eq.symm).trans (List.set_getElem_self fits)

/-- **What a quiet arrival leaves**: one host row changes, and the packet ends. `mark` is the
    new stage index of the host, if the call changed it. -/
structure Taken (x y : Rust) (slot : Nat) (packet : image.PacketDescriptor) (s s' : image.HostState)
    (mark : Option stage_index.HostStageSlot := none) : Prop where
  host : (states x.hosts)[slot]? = some s
  hosts : states y.hosts = (states x.hosts).set slot s'
  indices : layout y.hosts = relaid x.hosts slot mark
  switches : y.switch_states = x.switch_states ∧ y.switch_queue_bytes = x.switch_queue_bytes ∧
    y.switch_pfc_orders = x.switch_pfc_orders
  whole : y.local_node = x.local_node
  net : y.image = x.image
  ledger : y.tcp_sent_segments = x.tcp_sent_segments
  flag : y.has_selective_roce = x.has_selective_roce
  timers : y.superseded_timers = x.superseded_timers
  store : StoreProof.StoreInv StoreProof.payloadOf y.packets
  ends : StoreSpec.drop (packets x) packet.id.val false = .ok (packets y)
  paths : KeepsPaths x y
  lengths : ∀ p, packets y p ≠ none → saved y.packets p = saved x.packets p

/-- The delivery after a call that changed the hosts, the sprayer's table and the trace only. -/
theorem quiet {SPRAY : Bool} {x w y : Rust} {node : event.NodeId} {a : Raw} {packet : image.PacketDescriptor}
    {how : scalar.ArrivalDisposition} {slot : Nat} {s s' : image.HostState} {mark : Option stage_index.HostStageSlot}
    (store : StoreProof.StoreInv StoreProof.payloadOf x.packets) (ends : how = .Delivered ∨ how = .Feedback)
    (host : (states x.hosts)[slot]? = some s)
    (middle : ∃ hs sp trace, w = { x with hosts := hs, spray := sp, mechanism_transitions := trace })
    (kept : layout w.hosts = relaid x.hosts slot mark) (state : states w.hosts = (states x.hosts).set slot s')
    (keeps : KeepsPaths x w) (run : scalar.host.TransitionState.deliver SPRAY w node a packet how = ok (.Ok (), y)) :
    Taken x y slot packet s s' mark := by
  obtain ⟨hs, sp, trace, rfl⟩ := middle
  obtain ⟨settled, store', drop, paths⟩ :=
    HostReply.delivered (x := { x with hosts := hs, spray := sp, mechanism_transitions := trace }) ends store run
  obtain ⟨hosts1, image1, node1, ledger1, timers1, flag1, switches1⟩ : y.hosts = hs ∧
      y.image = x.image ∧ y.local_node = x.local_node ∧ y.tcp_sent_segments = x.tcp_sent_segments ∧
      y.superseded_timers = x.superseded_timers ∧ y.has_selective_roce = x.has_selective_roce ∧ (y.switch_states = x.switch_states ∧
        y.switch_queue_bytes = x.switch_queue_bytes ∧ y.switch_pfc_orders = x.switch_pfc_orders) := by
    obtain ⟨_, ⟨_, _, _, _, _, rfl⟩, _, _, rfl⟩ := settled
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have lengths := HostReply.delivered_saved (x := { x with hosts := hs, spray := sp, mechanism_transitions := trace }) ends store run
  exact ⟨host, hosts1 ▸ state, hosts1 ▸ kept, switches1, node1, image1, ledger1, flag1, timers1, store', drop,
    (keeps.trans paths fun _ _ was => was).weaken fun _ who => who.elim id id, lengths⟩

/-- The delivery records the arrival, whatever the call before it wrote elsewhere. -/
theorem quiet_wrote {SPRAY : Bool} {x w y : Rust} {node : event.NodeId} {a : Raw} {packet : image.PacketDescriptor}
    {how : scalar.ArrivalDisposition} (store : StoreProof.StoreInv StoreProof.payloadOf x.packets)
    (ends : how = .Delivered ∨ how = .Feedback)
    (middle : ∃ hs sp trace, w = { x with hosts := hs, spray := sp, mechanism_transitions := trace })
    (run : scalar.host.TransitionState.deliver SPRAY w node a packet how = ok (.Ok (), y)) :
    Completion.Wrote [.arrived packet a.key how] x y := by
  obtain ⟨hs, sp, trace, rfl⟩ := middle
  exact (HostReply.delivered_wrote (by exact store) ends run).frame rfl rfl

set_option maxHeartbeats 1000000 in
/-- `host_remote_arrival` counts plain feedback, notes a congested path, and delivers. -/
theorem feedback_routed {HPCC SPRAY row : Bool} {x y : Rust} {node : image.NodeDescriptor} {a : Raw}
    {blank out : Children} {e : StoreSpec.Entry image.PacketDescriptor}
    (store : StoreProof.StoreInv StoreProof.payloadOf x.packets) (stored : packets x a.payload.val = some e)
    (plain : Tallied HPCC x.has_selective_roce row e.descriptor.kind)
    (probe' : ∀ hit, scalar.sack.TransitionState.sack_endpoint x node e.descriptor.flow true = ok (.Ok hit) → row = hit)
    (run : scalar.host.TransitionState.host_remote_arrival HPCC SPRAY x node a blank = ok (.Ok (), y, out)) :
    out = blank ∧ ∃ flow how w z,
      scalar.host.TransitionState.note_plain_packet x node flow e.descriptor = ok (.Ok how, w) ∧
      (∃ sp, z = { w with spray := sp }) ∧ KeepsPaths w z ∧
      scalar.host.TransitionState.deliver SPRAY z node.id a e.descriptor how = ok (.Ok (), y) := by
  have passes : x.has_selective_roce = true →
      scalar.host.TransitionState.host_remote_arrival_maybe_selective SPRAY x node a e.descriptor blank =
        ok (.Ok false, x, blank) := by
    intro flag
    rw [flag] at plain
    unfold scalar.host.TransitionState.host_remote_arrival_maybe_selective
    cases found : e.descriptor.kind <;> rw [found] at plain <;> first
      | exact False.elim plain
      | rfl
      | exact Bool.noConfusion (show true = false from plain)
  cases found : e.descriptor.kind <;> rw [found] at plain <;> first | exact False.elim plain | skip
  case TcpSackAck header =>
    obtain ⟨flow, _, ⟨hit, _⟩ | ⟨_, rfl, how, w, count, ends⟩⟩ := tcp_sack_ack_routed store stored found run
    · exact absurd (probe' _ hit) (by rw [show row = false from plain]; simp)
    · exact ⟨rfl, flow, how, w, w, count, ⟨w.spray, rfl⟩, .of rfl rfl, ends⟩
  all_goals
    kind_lookup store stored passes found at run with flow look last
    try obtain rfl : HPCC = false := plain
    try simp only [Bool.false_eq_true, ite_false] at last
    obtain ⟨⟨r3, w⟩, count, last⟩ := bound last
    cases r3 with
    | Err e => simp at last
    | Ok how =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, uncurry, image.PacketKind.Insts.CoreCmpPartialEqPacketKind.eq,
      Bool.false_eq_true, ite_false, ite_true] at last
    first
      | (obtain ⟨⟨r5, last'⟩, ends, last⟩ := bound last
         cases same last
         exact ⟨rfl, flow, how, w, w, count, ⟨w.spray, rfl⟩, .of rfl rfl, ends⟩)
      | (split at last
         · obtain ⟨⟨r4, z⟩, note, last⟩ := bound last
           cases r4 with
           | Err e => simp at last
           | Ok _ =>
           obtain ⟨cf, again, last⟩ := bound last
           cases same again
           dsimp only at last
           obtain ⟨⟨r5, last'⟩, ends, last⟩ := bound last
           cases same last
           exact ⟨rfl, flow, how, w, z, count, (path_noted note).1, (path_noted note).2, ends⟩
         · obtain ⟨⟨r5, last'⟩, ends, last⟩ := bound last
           cases same last
           exact ⟨rfl, flow, how, w, w, count, ⟨w.spray, rfl⟩, .of rfl rfl, ends⟩)

/-- **What plain feedback leaves.** -/
theorem feedback_does {HPCC selective row : Bool} {x w : Rust} {node : image.NodeDescriptor} {flow : image.FlowDescriptor}
    {packet : image.PacketDescriptor} {how : scalar.ArrivalDisposition} (whole : x.local_node = none)
    (plain : Tallied HPCC selective row packet.kind)
    (run : scalar.host.TransitionState.note_plain_packet x node flow packet = ok (.Ok how, w)) :
    ∃ (s : image.HostState) (i : stage_index.HostStageSlot) (count : U64) (hs : scalar.HostStore)
      (s' : image.HostState), (how = .Delivered ∨ how = .Feedback) ∧
      (states x.hosts)[node.state_slot.val]? = some s ∧ (indices x.hosts)[node.state_slot.val]? = some i ∧
      w = { x with hosts := hs } ∧ layout hs = layout x.hosts ∧
      states hs = (states x.hosts).set node.state_slot.val s' ∧
      ((∃ position g, stage_index.HostStageIndex.first_generator i.index packet.flow = ok (some position, i.index) ∧
          s.generators.val[position.val]? = some g ∧ count.val = g.feedback.arrivals.val + 1 ∧
          s' = { s with generators := s.generators.set position { g with
            feedback := { g.feedback with arrivals := count } } } ∧ how = .Feedback) ∨
        (stage_index.HostStageIndex.first_generator i.index packet.flow = ok (none, i.index) ∧
          count.val = s.received_packets.val + 1 ∧ s' = { s with received_packets := count } ∧ how = .Delivered)) := by
  unfold scalar.host.TransitionState.note_plain_packet at run
  obtain ⟨_, back, data⟩ := plain.feedback
  simp only [back, data, bind_ok, Bool.false_eq_true, ite_false, ite_true] at run
  obtain ⟨⟨r, x1⟩, note, run⟩ := bound run
  cases r with
  | Err e => simp at run
  | Ok here =>
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, uncurry] at run
  unfold scalar.host.TransitionState.note_source_feedback at note
  obtain ⟨⟨r, back⟩, lend, note⟩ := bound note
  cases r with
  | Err e => simp at note
  | Ok o =>
  cases o with
  | none =>
    cases same note
    obtain ⟨s, i, host, index, first, write⟩ := unlent whole lend
    obtain ⟨hs, eq, kept, state⟩ := write (.Ok none)
    simp only [Bool.false_eq_true, ite_false] at run
    replace run : tally (back (.Ok none)) node flow.source flow.id = ok (.Ok how, w) := run
    rw [eq] at run
    obtain ⟨rfl, s0, count, hs', host', more, rfl, kept', state'⟩ := tallied (by exact whole) run
    have host' : (states hs)[node.state_slot.val]? = some s0 := host'
    rw [state] at host'
    obtain rfl := Option.some.inj (host.symm.trans host')
    exact ⟨s, i, count, hs', _, .inl rfl, host, index, rfl, kept'.trans kept, state'.trans (by rw [← state]),
      .inr ⟨first, more, rfl, rfl⟩⟩
  | some p =>
    obtain ⟨position, v⟩ := p
    obtain ⟨s, i, g, L, rfl⟩ := lent whole lend
    simp only [uncurry] at note
    obtain ⟨⟨r1, g'⟩, credit, note⟩ := bound note
    cases r1 with
    | Err e => simp at note
    | Ok _ =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, uncurry] at note
    cases same note
    simp only [ite_true] at run
    cases same run
    unfold scalar.apply_generator_feedback at credit
    simp only [lift, bind_ok] at credit
    cases sum : U64.checked_add (SourceTick.view s g x.packets).generator.feedback.arrivals 1#u64 with
    | none => rw [sum] at credit; simp [core.option.Option.ok_or] at credit
    | some count =>
    rw [sum] at credit
    simp only [core.option.Option.ok_or, core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at credit
    cases same credit
    obtain ⟨hs, eq, kept, state⟩ := L.back { SourceTick.view s g x.packets with
      generator := { g with feedback := { g.feedback with arrivals := count } } }
    refine ⟨s, i, count, hs, _, .inr rfl, L.state, L.index, eq, kept, state,
      .inl ⟨position, g, L.first, L.generator, ?_, rfl, rfl⟩⟩
    have := U64.checked_add_bv_spec g.feedback.arrivals 1#u64
    rw [show U64.checked_add g.feedback.arrivals 1#u64 = some count from sum] at this
    exact this.2.1

/-- The packet is feedback that no handler of this run takes. -/
def PlainFeedback (HPCC : Bool) (x : Rust) (n : RustTime.image.NodeDescriptor) (a : Raw) : Prop :=
  ∃ e s, packets x a.payload.val = some e ∧ (states x.hosts)[n.state_slot.val]? = some s ∧
    Tallied HPCC x.has_selective_roce (sacked s.tcp_receivers e.descriptor.flow true) e.descriptor.kind

/-- The host's row after a quiet arrival, for `alone`. -/
theorem Taken.alone {x y : Rust} {slot : Nat} {packet : image.PacketDescriptor} {s s' : image.HostState} {a : Raw}
    {mark : Option stage_index.HostStageSlot} (Q : Taken x y slot packet s s' mark) (whole : x.local_node = none) (named : packet.id = a.payload)
    (records : recordsOf s'.pfc = recordsOf s.pfc)
    (options : optionsOf s'.tcp_receivers = optionsOf s.tcp_receivers) (grows : s.next_payload_seq.val ≤ s'.next_payload_seq.val)
    (port : s'.queue = s.queue ∧ s'.in_service = s.in_service ∧ s'.tx_ready_pending = s.tx_ready_pending ∧
      s'.departed_packets = s.departed_packets ∧ s'.next_origin_seq = s.next_origin_seq)
    (bitmaps : bitmapsOf s'.swift_receivers = bitmapsOf s.swift_receivers := by rfl) :
    Alone sentBits x y slot a s s' [] mark :=
  ⟨Q.host, Q.hosts, Q.indices, Q.switches, Q.whole.trans whole, Q.net, Q.ledger, Q.flag, Q.store, named ▸ Q.ends, Q.paths,
    Q.lengths, records, fun _ _ => by rw [options], fun _ _ => by rw [bitmaps], grows, congrArg _ port.1, port.2.1, port.2.2.2.1, fun tcp net => ⟨(row sentBits (reindexed x.hosts slot mark) tcp net slot s').rest, by
      obtain ⟨queue, busy, wake, departed, cursor⟩ := port
      simp only [row, queue, busy, wake, departed, cursor, List.length_nil, Nat.add_zero]⟩⟩

section
variable {image : SimulationImage (family (Role Kept))} {HPCC SPRAY : Bool} {A Y : Type}
    {d : Driver A Rust Y} {net : RustTime.image.SimulationImage} {fits : SwitchArm.Facts → Prop}
    {fix : Fixed SwitchArm.Facts SideRecords (Option spray.DecodedPath)} {replies : Replies (Role Kept)}
    {course : Course} {good : SwitchArm.Kept → Prop} {reached : Reached Kept}

/-- **Plain feedback at a host** is the step `feedbackReplies`, on the shipped
    `host_remote_arrival`, in every run. -/
theorem plain_feedback
    (owned : ExactStateOwnership image) (ids : UniqueNodeIds image) (distinct : ∀ p, (course p).Nodup)
    (routes : Routes d .HostRemoteArrival (scalar.host.TransitionState.host_remote_arrival HPCC SPRAY))
    (includes : ∀ {input a plan timer}, feedbackReplies HPCC fix.content .host input a plan timer →
      replies .host input a plan timer)
    (run : InRun d image (reads SPRAY net fits payloads) course fix .HostRemoteArrival
      (Answers image replies) reached)
    (given : Fits image net reached)
    (once : ∀ {k input a plan plan' timer timer'}, replies k input a plan timer → replies k input a plan' timer' →
      plan = plan' ∧ timer = timer')
    (listed : Listed image fix.identity) (armed : image.armedTimers = armedTimers)
    (ordinary : ∀ {p : RustTime.image.PacketDescriptor} {sel row},
      Tallied HPCC sel row p.kind → (Given net (factsOf p) ∨ fits (factsOf p)) → OrdinaryTimer image p.flow.val)
    (buf : TimerBuffer d (view (hostStorage sentBits) image (Inv sentBits image (hosts sentBits) good course payloads reached)))
    (held : buf.held = (hostStorage sentBits).timers)
    (rest' : buf.rest = Rest (hostStorage sentBits) image (Inv sentBits image (hosts sentBits) good course payloads reached)) :
    HandlesCase buf image (Answers image replies) fix.marks .HostRemoteArrival (PlainFeedback HPCC) := by
  intro x shown before n h a old children slot this case sync wf live mem owner role _ _ ran
  subst this
  have call := arrives role
  have there := sync.valid.2.2.2.2.2.2.2.2.2
  have real := sync.valid.2.2.1
  have ran' := ran
  obtain ⟨blank, empty, ran⟩ := routes ran
  obtain ⟨e, s0, stored, host0, plain⟩ := case
  obtain ⟨rfl, flow, how, w, z, count, ⟨sp, rfl⟩, keeps, ends⟩ := feedback_routed real.store stored plain
    (fun _ probe => sacked_probe real.whole host0 probe) ran
  obtain ⟨s, i, total, hs, s', which, host, index, rfl, kept, state, does⟩ := feedback_does real.whole plain count
  obtain rfl := Option.some.inj (host.symm.trans host0)
  have back := plain.feedback.1
  have plain : Tallied HPCC s.roce_selective.isSome (sacked (erase s).tcp_receivers e.descriptor.flow true) e.descriptor.kind := by
    rw [show (erase s).tcp_receivers = withoutOptions s.tcp_receivers from rfl, sacked_withoutOptions]
    cases kind : e.descriptor.kind <;> rw [kind] at plain <;> first
      | exact plain
      | (change s.roce_selective.isSome = false
         rw [(run.still there).plain plain s (List.mem_of_getElem? host)]; rfl)
  have Q := quiet (mark := none) real.store which host ⟨hs, sp, x.mechanism_transitions, rfl⟩ kept state
    (keeps.around rfl rfl rfl rfl rfl) ends
  have wrote := quiet_wrote real.store which ⟨hs, sp, x.mechanism_transitions, rfl⟩ ends
  have named : e.descriptor.id = a.payload := UScalar.eq_of_val_eq (stored_id real.store stored)
  have sent := (brought run there live.1 call stored).1
  have identity : fix.identity a.payload.val = some (factsOf e.descriptor) :=
    run.known there _ _ (identity_whole stored fun is => absurd (is.symm.trans back) (by decide))
  have back : (image.packetIdentity a.payload.val).kind = .feedback := by
    rw [listed.packet identity]; exact back
  have plainTimer : OrdinaryTimer image (image.packetIdentity a.payload.val).flow := by
    rw [listed.packet identity]
    exact ordinary (p := e.descriptor) plain (run.fits there _ _ (identity_whole stored fun is => by
      have eq := is.symm.trans plain.feedback.1
      cases eq))
  rcases does with ⟨position, g, first, generator, more, rfl, rfl⟩ | ⟨first, more, rfl, rfl⟩
  · have named' : (image.packetIdentity a.payload.val).flow = g.flow.val := by
      rw [listed.packet identity, found_flow (run.still there) host index first generator]; rfl
    have does : replies .host (decode (R := Role Kept) (k := .host) ((hostStorage sentBits).table x)
        (row sentBits (indices x.hosts) x.tcp_sent_segments x.image n.state_slot.val s)) a _ _ :=
      includes ⟨e.descriptor, i, total, _, _, sent, plain, index,
        .inl ⟨position, g, first, generator, more, rfl, rfl⟩, rfl, rfl⟩
    obtain ⟨others, old, new⟩ := one_timer (sel := s.roce_selective)
      (g' := { g with feedback := { g.feedback with arrivals := total } })
      (given.distinct (run.still there) (List.mem_of_getElem? host)) generator rfl
    refine alone (SPRAY := SPRAY) (ops := []) (rows := []) (req := none) (timer := none)
      owned ids distinct listed run given buf held rest' sync wf live mem owner rfl role ran'
      (Q.alone real.whole named rfl rfl (Nat.le_refl _) ⟨rfl, rfl, rfl, rfl, rfl⟩) empty (.nil ..) rfl (by simp)
      (renewed_one generator rfl rfl rfl id id rfl (fun _ _ => .alike rfl rfl rfl) (carded_one generator rfl rfl)
        (fun old => by rw [alloc.vec.Vec.set_val_eq]; exact Boarded.write old generator rfl fun _ _ => .inl ⟨rfl, rfl⟩)) trivial (by rw [Q.timers]; simp)
      (fun _ => feedback_effect once armed (Prod.mk.inj role).1.symm owner call (flow := g.flow.val) back named' (named' ▸ plainTimer)
        (host_state mem (Prod.mk.inj role).1.symm sync host) does others fun seq => ?_) ?_
      (ends := some .Feedback) (logged := ⟨e, stored, wrote⟩)
      (untrimmed stored (by rw [plain.feedback.1]; decide) nofun)
    · rw [armed_row]
      refine Eq.mpr (congrArg₂ (Swap _ _ · · _ _) old new) ?_
      exact .keep
    · intro R
      rw [rest_of (s := s) (s' := { s with generators := s.generators.set position { g with
        feedback := { g.feedback with arrivals := total } } }) rfl rfl (flows_of generator rfl rfl)]
      exact does
  · have does : replies .host (decode (R := Role Kept) (k := .host) ((hostStorage sentBits).table x)
        (row sentBits (indices x.hosts) x.tcp_sent_segments x.image n.state_slot.val s)) a _ _ :=
      includes ⟨e.descriptor, i, total, _, _, sent, plain, index, .inr ⟨first, more, rfl, rfl⟩, rfl, rfl⟩
    refine alone (SPRAY := SPRAY) (ops := []) (rows := []) (req := none) (timer := none)
      owned ids distinct listed run given buf held rest' sync wf live mem owner rfl role ran'
      (Q.alone real.whole named rfl rfl (Nat.le_refl _) ⟨rfl, rfl, rfl, rfl, rfl⟩) empty (.nil ..) rfl (by simp)
      (Reception.renewed (net := x.image) (.same rfl rfl rfl)) trivial (by rw [Q.timers]; simp)
      (fun _ => feedback_effect once armed (Prod.mk.inj role).1.symm owner call back rfl plainTimer (host_state mem (Prod.mk.inj role).1.symm sync host) does rfl
        fun seq => .keep) ?_ (ends := some .Delivered) (logged := ⟨e, stored, wrote⟩)
      (untrimmed stored (by rw [plain.feedback.1]; decide) nofun)
    intro R
    rw [rest_of (s := s) (s' := { s with received_packets := total }) rfl rfl (fun _ => rfl)]
    exact does

end

end DispatchProof.HostArm
