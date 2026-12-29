import Proof.Dispatch.PlainArrival
import Proof.Dispatch.HostBorrow
import Proof.Dispatch.TimerEffect

/-! # Plain feedback and CNPs, as cases of `host_remote_arrival`

Feedback for a source without a transport is counted: at the source, if this host has it,
and else as a received packet. A CNP cuts the rate of its DCQCN source. A sprayed run also
notes which path was congested. That changes only the sprayer's own table, which no host
row shows. -/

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
      ⟨fun _ eq => by cases eq; exact before.table rt has, steers before.steered⟩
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
  dsimp only [uncurry] at run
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
    transport, Swift feedback, HPCC feedback in a run without HPCC, and selective feedback at a
    host without selective records. -/
def Tallied (HPCC selective : Bool) : RustTime.image.PacketKind → Prop
  | .Feedback | .SwiftAck _ | .SwiftNack _ | .SwiftResourceNack _ | .RoceNsccAck _ | .TcpSackAck _ => True
  | .HpccAck _ | .HpccNack _ => HPCC = false
  | .RoceSelectiveAck _ | .RoceSelectiveNack _ => selective = false
  | _ => False

theorem Tallied.feedback {HPCC selective : Bool} {kind : RustTime.image.PacketKind} (plain : Tallied HPCC selective kind) :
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
      Brings sent a packet ∧ Tallied HPCC input.privateState.rest.state.roce_selective.isSome packet.kind ∧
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

/-- **What a CNP does to its host**: the flow's DCQCN source reacts (`dcqcn::feedback`). -/
def cnpReplies (sent : Sent) : Replies (Role Kept)
  | .switch, _, _, _, _ => False
  | .host, input, a, plan, timer =>
    ∃ (header : RustTime.image.DcqcnCnpHeader) (packet : RustTime.image.PacketDescriptor) (i : stage_index.HostStageSlot) (position : Usize)
      (g g' : RustTime.image.FlowGeneratorState) (trace : Option dcqcn.DcqcnTransitionRecord),
      Brings sent a packet ∧ packet.kind = .DcqcnCnp header ∧
      input.privateState.rest.index = some i ∧
      stage_index.HostStageIndex.first_generator i.index packet.flow = ok (some position, i.index) ∧
      input.privateState.rest.state.generators.val[position.val]? = some g ∧
      scalar.dcqcn.feedback a a.target packet.flow g = ok (.Ok trace, g') ∧
      plan = quietly input (resend input.privateState.rest position g') ∧ timer = none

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
  exact ⟨host, hosts1 ▸ state, hosts1 ▸ kept, switches1, node1, image1, ledger1, flag1, timers1, store', drop,
    (keeps.trans paths fun _ _ was => was).weaken fun _ who => who.elim id id⟩

/-- The delivery records the arrival, whatever the call before it wrote elsewhere. -/
theorem quiet_wrote {SPRAY : Bool} {x w y : Rust} {node : event.NodeId} {a : Raw} {packet : image.PacketDescriptor}
    {how : scalar.ArrivalDisposition} (store : StoreProof.StoreInv StoreProof.payloadOf x.packets)
    (ends : how = .Delivered ∨ how = .Feedback)
    (middle : ∃ hs sp trace, w = { x with hosts := hs, spray := sp, mechanism_transitions := trace })
    (run : scalar.host.TransitionState.deliver SPRAY w node a packet how = ok (.Ok (), y)) :
    Completion.Wrote [.arrived packet a.key how] x y := by
  obtain ⟨hs, sp, trace, rfl⟩ := middle
  exact (HostReply.delivered_wrote (by exact store) ends run).frame rfl rfl

/-- Both branches of `host_remote_arrival` take a CNP to its handler. -/
theorem cnp_routed {HPCC SPRAY : Bool} {x y : Rust} {node : image.NodeDescriptor} {a : Raw}
    {blank out : Children} {e : StoreSpec.Entry image.PacketDescriptor} {header : image.DcqcnCnpHeader}
    (store : StoreProof.StoreInv StoreProof.payloadOf x.packets) (stored : packets x a.payload.val = some e)
    (cnp : e.descriptor.kind = .DcqcnCnp header)
    (run : scalar.host.TransitionState.host_remote_arrival HPCC SPRAY x node a blank = ok (.Ok (), y, out)) :
    out = blank ∧ scalar.host.TransitionState.host_dcqcn_cnp_arrival SPRAY x node a e.descriptor = ok (.Ok (), y) := by
  unfold scalar.host.TransitionState.host_remote_arrival at run
  obtain ⟨r, read, run⟩ := bound run
  cases r with
  | Err e => simp at run
  | Ok packet =>
  obtain ⟨e', stored', rfl⟩ := packet_read store read
  obtain rfl : e' = e := Option.some.inj (stored'.symm.trans stored)
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at run
  split at run
  case' isTrue =>
    obtain ⟨⟨r1, x1, out1⟩, selective, run⟩ := bound run
    unfold scalar.host.TransitionState.host_remote_arrival_maybe_selective at selective
    rw [cnp] at selective
    cases same selective
    simp only [uncurry, core.result.Result.Insts.CoreOpsTry.branch, bind_ok, Bool.false_eq_true, ite_false] at run
  all_goals
    obtain ⟨r2, _, run⟩ := bound run
    cases r2 with
    | Err e => simp at run
    | Ok flow =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, cnp] at run
    obtain ⟨r3, _, run⟩ := bound run
    cases r3 with
    | Err e => simp at run
    | Ok _ =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at run
    obtain ⟨⟨r4, z⟩, handle, run⟩ := bound run
    cases same run
    exact ⟨rfl, handle⟩

/-- `host_remote_arrival` counts plain feedback, notes a congested path, and delivers. -/
theorem feedback_routed {HPCC SPRAY : Bool} {x y : Rust} {node : image.NodeDescriptor} {a : Raw}
    {blank out : Children} {e : StoreSpec.Entry image.PacketDescriptor}
    (store : StoreProof.StoreInv StoreProof.payloadOf x.packets) (stored : packets x a.payload.val = some e)
    (plain : Tallied HPCC x.has_selective_roce e.descriptor.kind)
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
  unfold scalar.host.TransitionState.host_remote_arrival at run
  obtain ⟨r, read, run⟩ := bound run
  cases r with
  | Err e => simp at run
  | Ok packet =>
  obtain ⟨e', stored', rfl⟩ := packet_read store read
  obtain rfl : e = e' := Option.some.inj (stored.symm.trans stored')
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at run
  split at run
  case' isTrue flag =>
    rw [passes flag] at run
    simp only [bind_ok, uncurry, Bool.false_eq_true, ite_false] at run
  all_goals
    obtain ⟨r2, _, run⟩ := bound run
    cases r2 with
    | Err e => simp at run
    | Ok flow =>
    simp only [bind_ok] at run
    cases found : e.descriptor.kind <;> rw [found] at plain <;> first | exact False.elim plain | skip
    all_goals
      try obtain rfl : HPCC = false := plain
      simp only [found, Bool.false_eq_true, ite_false] at run
      obtain ⟨⟨r3, w⟩, count, run⟩ := bound run
      cases r3 with
      | Err e => simp at run
      | Ok how =>
      simp only [bind_ok, uncurry, image.PacketKind.Insts.CoreCmpPartialEqPacketKind.eq, Bool.false_eq_true, ite_false,
        ite_true] at run
      first
        | (obtain ⟨⟨r5, last⟩, ends, run⟩ := bound run
           cases same run
           exact ⟨rfl, flow, how, w, w, count, ⟨w.spray, rfl⟩, .of rfl rfl, ends⟩)
        | (split at run
           · obtain ⟨⟨r4, z⟩, note, run⟩ := bound run
             cases r4 with
             | Err e => simp at run
             | Ok _ =>
             obtain ⟨cf, again, run⟩ := bound run
             cases same again
             dsimp only at run
             obtain ⟨⟨r5, last⟩, ends, run⟩ := bound run
             cases same run
             exact ⟨rfl, flow, how, w, z, count, (path_noted note).1, (path_noted note).2, ends⟩
           · obtain ⟨⟨r5, last⟩, ends, run⟩ := bound run
             cases same run
             exact ⟨rfl, flow, how, w, w, count, ⟨w.spray, rfl⟩, .of rfl rfl, ends⟩)

/-- **What plain feedback leaves.** -/
theorem feedback_does {HPCC selective : Bool} {x w : Rust} {node : image.NodeDescriptor} {flow : image.FlowDescriptor}
    {packet : image.PacketDescriptor} {how : scalar.ArrivalDisposition} (whole : x.local_node = none)
    (plain : Tallied HPCC selective packet.kind)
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

/-- A new rate keeps the packet size and the bytes in all. -/
private theorem rated_sizes {b : Bool} {r rg : image.RateGenerator} {emitted v : U64} {st gs : image.GeneratorStatus}
    (run : (if b then (do
        let i ← r.total_bytes - emitted
        let size ← lift (core.cmp.impls.OrdU64.min r.packet_size_bytes i)
        let gs1 ← scalar.dcqcn_tick_status { r with rate_numerator_bits_per_second := v } size
        ok (gs1, { r with rate_numerator_bits_per_second := v }))
      else ok (st, r)) = ok (gs, rg)) :
    rg.packet_size_bytes = r.packet_size_bytes ∧ rg.total_bytes = r.total_bytes := by
  split at run
  · obtain ⟨_, _, run⟩ := bound run
    obtain ⟨_, _, run⟩ := bound run
    obtain ⟨_, _, run⟩ := bound run
    cases same run; exact ⟨rfl, rfl⟩
  · cases same run; exact ⟨rfl, rfl⟩

/-- A TCP sender takes no congestion notification. -/
theorem feedback_waits {a : Raw} {node : event.NodeId} {flow : event.FlowId} {g g' : image.FlowGeneratorState}
    {trace : Option dcqcn.DcqcnTransitionRecord}
    (run : scalar.dcqcn.feedback a node flow g = ok (.Ok trace, g')) : ∀ {nodes next next'} t, g.kind = .Tcp t → TcpKept nodes next next' g g' := by
  intro _ _ _ t kind
  unfold scalar.dcqcn.feedback at run
  obtain ⟨o, _, run⟩ := bound run
  obtain ⟨r, _, run⟩ := bound run
  cases r with
  | Err e => simp at run
  | Ok count => simp [core.result.Result.Insts.CoreOpsTry.branch, kind] at run

/-- A cut changes the controller and the rate only, and a finished source stays finished. -/
theorem feedback_cut {a : Raw} {node : event.NodeId} {flow : event.FlowId} {g g' : image.FlowGeneratorState}
    {trace : Option dcqcn.DcqcnTransitionRecord}
    (run : scalar.dcqcn.feedback a node flow g = ok (.Ok trace, g')) :
    (fixedOf g' = fixedOf g ∧ ∀ sel, Counted sel g → Counted sel g') ∧ (Idle g → Idle g') := by
  unfold scalar.dcqcn.feedback at run
  obtain ⟨o, _, run⟩ := bound run
  obtain ⟨r, _, run⟩ := bound run
  cases r with
  | Err e => simp at run
  | Ok count =>
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at run
  cases kind : g.kind with
  | Dcqcn sender =>
    rw [kind] at run
    simp only at run
    refine ⟨?_, fun idle => ?_⟩
    · have cut : ∀ {rg : image.RateGenerator} {c st count}, rg.packet_size_bytes = sender.rate.packet_size_bytes ∧
          rg.total_bytes = sender.rate.total_bytes → g' = { g with
            next_emission := { g.next_emission with status := st }, feedback := { g.feedback with arrivals := count }
            kind := .Dcqcn { sender with rate := rg, controller := c } } →
          fixedOf g' = fixedOf g ∧ ∀ sel, Counted sel g → Counted sel g' := by
        rintro rg c st count ⟨one, two⟩ rfl
        exact ⟨by simp only [fixedOf, kind, one, two], fun sel => by simp only [Counted, kind, one, two]; exact id⟩
      obtain ⟨b, _, run⟩ := bound run
      split at run
      · obtain ⟨b1, _, run⟩ := bound run
        split at run
        · simp only [ok.injEq, Prod.mk.injEq] at run
          obtain ⟨_, rfl⟩ := run
          exact ⟨by simp only [fixedOf, kind], fun sel => by simp only [Counted, kind]; exact id⟩
        · obtain ⟨⟨_, _⟩, _, run⟩ := bound run
          obtain ⟨⟨_, _⟩, rated, run⟩ := bound run
          obtain ⟨_, _, run⟩ := bound run
          simp only [ok.injEq, Prod.mk.injEq] at run
          exact cut (rated_sizes rated) run.2.symm
      · obtain ⟨⟨_, _⟩, _, run⟩ := bound run
        obtain ⟨⟨_, _⟩, rated, run⟩ := bound run
        obtain ⟨_, _, run⟩ := bound run
        simp only [ok.injEq, Prod.mk.injEq] at run
        exact cut (rated_sizes rated) run.2.symm
    · have done : g.next_emission.status = .Finished := idle
      have differs : ∀ {status : image.GeneratorStatus} {b}, status ≠ .Finished →
          core.cmp.PartialEq.ne.trait_default image.GeneratorStatus.Insts.CoreCmpPartialEqGeneratorStatus
            g.next_emission.status status = ok b → b = true := by
        clear run
        intro status b other eq
        rw [done] at eq
        cases status <;> simp_all [image.GeneratorStatus.read_discriminant, core.cmp.PartialEq.ne.trait_default, core.cmp.PartialEq.ne.default,
          image.GeneratorStatus.Insts.CoreCmpPartialEqGeneratorStatus,
          image.GeneratorStatus.Insts.CoreCmpPartialEqGeneratorStatus.eq]
      obtain ⟨b, one, run⟩ := bound run
      obtain rfl := differs (by simp) one
      simp only [ite_true] at run
      obtain ⟨b, two, run⟩ := bound run
      obtain rfl := differs (by simp) two
      simp only [ite_true, ok.injEq, Prod.mk.injEq] at run
      obtain ⟨_, rfl⟩ := run
      exact done
  | _ => rw [kind] at run; simp at run

/-- **What a CNP leaves.** -/
theorem cnp_does {SPRAY : Bool} {x y : Rust} {node : image.NodeDescriptor} {a : Raw} {packet : image.PacketDescriptor}
    (whole : x.local_node = none) (store : StoreProof.StoreInv StoreProof.payloadOf x.packets)
    (run : scalar.host.TransitionState.host_dcqcn_cnp_arrival SPRAY x node a packet = ok (.Ok (), y)) :
    ∃ s i position g g' trace, Taken x y node.state_slot.val packet s
        { s with generators := s.generators.set position g' } ∧
      (indices x.hosts)[node.state_slot.val]? = some i ∧
      stage_index.HostStageIndex.first_generator i.index packet.flow = ok (some position, i.index) ∧
      s.generators.val[position.val]? = some g ∧
      scalar.dcqcn.feedback a node.id packet.flow g = ok (.Ok trace, g') ∧
      Completion.Wrote [.arrived packet a.key .Feedback] x y := by
  unfold scalar.host.TransitionState.host_dcqcn_cnp_arrival at run
  obtain ⟨⟨r, x1⟩, note, run⟩ := bound run
  cases r with
  | Err e => simp at run
  | Ok _ =>
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, uncurry] at run
  obtain ⟨⟨sp, rfl⟩, keeps⟩ := path_noted note
  obtain ⟨⟨r1, back⟩, lend, run⟩ := bound run
  cases r1 with
  | Err e => simp at run
  | Ok o =>
  cases o with
  | none => simp at run
  | some p =>
  obtain ⟨position, v⟩ := p
  obtain ⟨s, i, g, L, rfl⟩ := lent (x := { x with spray := sp }) whole lend
  simp only [uncurry] at run
  obtain ⟨⟨r2, g'⟩, react, run⟩ := bound run
  cases r2 with
  | Err e => simp at run
  | Ok trace =>
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, uncurry] at run
  obtain ⟨b, _, run⟩ := bound run
  obtain ⟨rows, _, run⟩ := bound run
  obtain ⟨hs, eq, kept, state⟩ := L.back { SourceTick.view s g x.packets with generator := g' }
  rw [show back (.Ok (some (position, { SourceTick.view s g x.packets with generator := g' }))) = _ from eq] at run
  exact ⟨s, i, position, g, g', trace, quiet store (.inr rfl) L.state ⟨hs, sp, rows, rfl⟩ kept state
    (keeps.around rfl rfl rfl rfl rfl) run, L.index, L.first, L.generator, react,
    quiet_wrote store (.inr rfl) ⟨hs, sp, rows, rfl⟩ run⟩

/-- A source with a rate has no place at the card. -/
theorem cut_stands {a : Raw} {node : event.NodeId} {flow : event.FlowId} {g g' : image.FlowGeneratorState}
    {trace : Option dcqcn.DcqcnTransitionRecord} (run : scalar.dcqcn.feedback a node flow g = ok (.Ok trace, g')) :
    standing g' = standing g := by
  refine standing_plain (feedback_cut run).1.1 ?_
  unfold scalar.dcqcn.feedback at run
  obtain ⟨o, _, run⟩ := bound run
  obtain ⟨r, _, run⟩ := bound run
  cases r with
  | Err e => simp at run
  | Ok count =>
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at run
  unfold grid
  cases kind : g.kind <;> rw [kind] at run <;> first | rfl | (simp at run; done)

/-- A DCQCN source has no retransmission timer, before the cut and after it. -/
theorem cut_unarmed {a : Raw} {node : event.NodeId} {flow : event.FlowId} {g g' : image.FlowGeneratorState}
    {trace : Option dcqcn.DcqcnTransitionRecord} (sel : Option roce_selective.HostSelectiveRoceState)
    (run : scalar.dcqcn.feedback a node flow g = ok (.Ok trace, g')) : armedOf sel g = none ∧ armedOf sel g' = none := by
  have same := congrArg Prod.snd (feedback_cut run).1.1
  unfold scalar.dcqcn.feedback at run
  obtain ⟨o, _, run⟩ := bound run
  obtain ⟨r, _, run⟩ := bound run
  cases r with
  | Err e => simp at run
  | Ok count =>
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at run
  simp only [fixedOf] at same
  unfold armedOf
  cases kind : g.kind <;> rw [kind] at run same <;> first
    | (simp at run; done)
    | (cases kind' : g'.kind <;> rw [kind'] at same <;> first | exact ⟨rfl, rfl⟩ | (cases same; done))

/-! ## The two cases -/

/-- The packet is feedback that no handler of this run takes. -/
def PlainFeedback (HPCC : Bool) (x : Rust) (_ : RustTime.image.NodeDescriptor) (a : Raw) : Prop :=
  ∃ e, packets x a.payload.val = some e ∧ Tallied HPCC x.has_selective_roce e.descriptor.kind

/-- The packet is a CNP. -/
def Cnp (x : Rust) (_ : RustTime.image.NodeDescriptor) (a : Raw) : Prop :=
  ∃ e header, packets x a.payload.val = some e ∧ e.descriptor.kind = .DcqcnCnp header

/-- The host's row after a quiet arrival, for `alone`. -/
theorem Taken.alone {x y : Rust} {slot : Nat} {packet : image.PacketDescriptor} {s s' : image.HostState} {a : Raw}
    {mark : Option stage_index.HostStageSlot} (Q : Taken x y slot packet s s' mark) (whole : x.local_node = none) (named : packet.id = a.payload)
    (records : recordsOf s'.pfc = recordsOf s.pfc) (grows : s.next_payload_seq.val ≤ s'.next_payload_seq.val)
    (port : s'.queue = s.queue ∧ s'.in_service = s.in_service ∧ s'.tx_ready_pending = s.tx_ready_pending ∧
      s'.departed_packets = s.departed_packets ∧ s'.next_origin_seq = s.next_origin_seq) :
    Alone sentBits x y slot a s s' [] mark :=
  ⟨Q.host, Q.hosts, Q.indices, Q.switches, Q.whole.trans whole, Q.net, Q.ledger, Q.flag, Q.store, named ▸ Q.ends, Q.paths,
    records, grows, congrArg _ port.1, port.2.1, port.2.2.2.1, fun tcp net => ⟨(row sentBits (reindexed x.hosts slot mark) tcp net slot s').rest, by
      obtain ⟨queue, busy, wake, departed, cursor⟩ := port
      simp only [row, queue, busy, wake, departed, cursor, List.length_nil, Nat.add_zero]⟩⟩

section
variable {image : SimulationImage (family (Role Kept))} {HPCC SPRAY : Bool} {A Y : Type}
    {d : Driver A Rust Y} {net : RustTime.image.SimulationImage} {fits : SwitchArm.Facts → Prop}
    {fix : Fixed SwitchArm.Facts (Option Hops) (Option spray.DecodedPath)} {replies : Replies (Role Kept)}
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
  obtain ⟨e, stored, plain⟩ := case
  obtain ⟨rfl, flow, how, w, z, count, ⟨sp, rfl⟩, keeps, ends⟩ := feedback_routed real.store stored plain ran
  obtain ⟨s, i, total, hs, s', which, host, index, rfl, kept, state, does⟩ := feedback_does real.whole plain count
  have back := plain.feedback.1
  have plain : Tallied HPCC s.roce_selective.isSome e.descriptor.kind := by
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
    run.known there _ _ (by change (packets x a.payload.val).map _ = _; rw [stored]; rfl)
  have back : (image.packetIdentity a.payload.val).kind = .feedback := by
    rw [listed.packet identity]; exact back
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
      (Q.alone real.whole named rfl (Nat.le_refl _) ⟨rfl, rfl, rfl, rfl, rfl⟩) empty (.nil ..) rfl (by simp)
      (renewed_one generator rfl rfl rfl id id rfl (fun _ _ => .alike rfl rfl) (carded_one generator rfl rfl)) trivial (by rw [Q.timers]; simp)
      (fun _ => feedback_effect once armed (Prod.mk.inj role).1.symm owner call (flow := g.flow.val) back named'
        (host_state mem (Prod.mk.inj role).1.symm sync host) does others fun seq => ?_) ?_
      (ends := some .Feedback) (logged := ⟨e, stored, wrote⟩)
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
      (Q.alone real.whole named rfl (Nat.le_refl _) ⟨rfl, rfl, rfl, rfl, rfl⟩) empty (.nil ..) rfl (by simp)
      (Reception.renewed (net := x.image) (.same rfl rfl rfl)) trivial (by rw [Q.timers]; simp)
      (fun _ => feedback_effect once armed (Prod.mk.inj role).1.symm owner call back rfl (host_state mem (Prod.mk.inj role).1.symm sync host) does rfl
        fun seq => .keep) ?_ (ends := some .Delivered) (logged := ⟨e, stored, wrote⟩)
    intro R
    rw [rest_of (s := s) (s' := { s with received_packets := total }) rfl rfl (fun _ => rfl)]
    exact does

/-- **A CNP at its source** is the step `cnpReplies`, on the shipped
    `host_remote_arrival`, in every run. -/
theorem cnp_arrival
    (owned : ExactStateOwnership image) (ids : UniqueNodeIds image) (distinct : ∀ p, (course p).Nodup)
    (routes : Routes d .HostRemoteArrival (scalar.host.TransitionState.host_remote_arrival HPCC SPRAY))
    (includes : ∀ {input a plan timer}, cnpReplies fix.content .host input a plan timer →
      replies .host input a plan timer)
    (run : InRun d image (reads SPRAY net fits payloads) course fix .HostRemoteArrival
      (Answers image replies) reached)
    (given : Fits image net reached)
    (once : ∀ {k input a plan plan' timer timer'}, replies k input a plan timer → replies k input a plan' timer' →
      plan = plan' ∧ timer = timer')
    (listed : Listed image fix.identity) (armed : image.armedTimers = armedTimers)
    (buf : TimerBuffer d (view (hostStorage sentBits) image (Inv sentBits image (hosts sentBits) good course payloads reached)))
    (held : buf.held = (hostStorage sentBits).timers)
    (rest' : buf.rest = Rest (hostStorage sentBits) image (Inv sentBits image (hosts sentBits) good course payloads reached)) :
    HandlesCase buf image (Answers image replies) fix.marks .HostRemoteArrival Cnp := by
  intro x shown before n h a old children slot this case sync wf live mem owner role _ _ ran
  subst this
  have call := arrives role
  have there := sync.valid.2.2.2.2.2.2.2.2.2
  have real := sync.valid.2.2.1
  have own : n.id = a.target := UScalar.eq_of_val_eq owner
  have ran' := ran
  obtain ⟨blank, empty, ran⟩ := routes ran
  obtain ⟨e, header, stored, kind'⟩ := case
  obtain ⟨rfl, handle⟩ := cnp_routed real.store stored kind' ran
  obtain ⟨s, i, position, g, g', trace, Q, index, first, generator, react, wrote⟩ := cnp_does real.whole real.store handle
  obtain ⟨⟨fixed, counted⟩, over⟩ := feedback_cut react
  have flow : g'.flow = g.flow := congrArg Prod.fst fixed
  have named : e.descriptor.id = a.payload := UScalar.eq_of_val_eq (stored_id real.store stored)
  have identity : fix.identity a.payload.val = some (factsOf e.descriptor) :=
    run.known there _ _ (by change (packets x a.payload.val).map _ = _; rw [stored]; rfl)
  have does : replies .host (decode (R := Role Kept) (k := .host) ((hostStorage sentBits).table x)
      (row sentBits (indices x.hosts) x.tcp_sent_segments x.image n.state_slot.val s)) a _ _ :=
    includes ⟨header, e.descriptor, i, position, g, g', trace,
      (brought run there live.1 call stored).1, kind', index, first, generator, own ▸ react, rfl, rfl⟩
  obtain ⟨others, old, new⟩ := one_timer (sel := s.roce_selective)
    (given.distinct (run.still there) (List.mem_of_getElem? Q.host)) generator flow
  obtain ⟨before', after'⟩ := cut_unarmed s.roce_selective react
  refine alone (SPRAY := SPRAY) (ops := []) (rows := []) (req := none) (timer := none)
    owned ids distinct listed run given buf held rest' sync wf live mem owner rfl role ran'
    (Q.alone real.whole named rfl (Nat.le_refl _) ⟨rfl, rfl, rfl, rfl, rfl⟩) empty (.nil ..) rfl (by simp)
    (renewed_one generator rfl rfl fixed over (counted _) rfl (feedback_waits react) (carded_one generator rfl (cut_stands react))) trivial (by rw [Q.timers]; simp)
    (fun _ => feedback_effect once armed (Prod.mk.inj role).1.symm owner call (flow := g.flow.val)
      (by rw [listed.packet identity]; simp [factsOf, kind', kindOf])
      (by rw [listed.packet identity, found_flow (run.still there) Q.host index first generator]; rfl)
      (host_state mem (Prod.mk.inj role).1.symm sync Q.host) does others fun seq => ?_) ?_
    (ends := some .Feedback) (logged := ⟨e, stored, wrote⟩)
  · rw [armed_row]
    refine Eq.mpr (congrArg₂ (Swap _ _ · · _ _) (old.trans before') (new.trans after')) ?_
    exact .keep
  · intro R
    rw [rest_of (s := s) (s' := { s with generators := s.generators.set position g' }) rfl rfl
      (flows_of generator rfl flow)]
    exact does

end

end DispatchProof.HostArm
