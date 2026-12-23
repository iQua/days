import Proof.Dispatch.OnSpec.StageRoce
import Proof.Dispatch.OnSpec.SelectiveRows
import Proof.Dispatch.OnSpec.SelectiveReceiver

/-! # Selective recovery at a host with stages

`staged_selective_reply` is the step of an ACK or a NACK in a run with stages: the one of `SelectiveRows`, and then the last ACK of a flow
counts at the stages that list it, and those that are ready start. `staged_selective_segment` is the step of the receiver, whose bytes may
count for a stage.

The other events of these senders count for no stage. `selective_timeout_row` and `selective_tick` need only that the records are valid
(`Recovering true`), and `Sided.recovering` gives it with stages too. The witness is in `StageWitness`. -/

namespace DispatchProof.HostArm

open Aeneas Aeneas.Std Result RustTime DaysExecutor EventProof
open Completion SwitchArm Sizes

/-! ## The last ACK of a flow -/

private theorem Holds.step {α β : Type} {P : β → Prop} {Q : α → Prop} {m : Result α} {k : α → Result β} (first : Holds m Q)
    (h : ∀ v, Q v → Holds (k v) P) : Holds (m >>= k) P :=
  Holds.bind fun v eq => h v (first v eq)

/-- The step of the ACK reports the first byte without acknowledgment as it was before. -/
private theorem old_una {r : image.RoceGenerator} {s : roce_selective.RoceSelectiveSenderState} {header : roce_selective.RoceSelectiveAckHeader}
    {now : U64} : Holds (roce_selective.apply_selective_ack r s header now) fun v => ∀ u, v.1 = .Ok (some u) → u.old_snd_una = r.snd_una := by
  unfold roce_selective.apply_selective_ack
  follow
  all_goals
    intro u eq
    first
      | (cases eq; done)
      | (cases eq; rfl)

private theorem restart_una {g : image.FlowGeneratorState} {r : image.RoceGenerator} {s : roce_selective.RoceSelectiveSenderState} {now stop : U64}
    {fed : Bool} : Holds (scalar.selective.restart_selective_pacer g r s now stop fed) fun v => v.2.2.snd_una = r.snd_una := by
  unfold scalar.selective.restart_selective_pacer
  follow
  all_goals rfl

private theorem recheck_una {g : image.FlowGeneratorState} {r : image.RoceGenerator} {now stop : U64} :
    Holds (scalar.recheck_window_park_due g r now stop) fun v => v.2.2.snd_una = r.snd_una := by
  unfold scalar.recheck_window_park_due
  follow
  all_goals rfl

set_option maxHeartbeats 2000000 in
/-- **The shipped code says that an ACK ends the flow** exactly if the window reaches the last byte and was not there before. -/
theorem ack_ends {g : image.FlowGeneratorState} {r : image.RoceGenerator} {s : roce_selective.RoceSelectiveSenderState}
    {node : event.NodeId} {a : event.Event} {packet : image.PacketDescriptor} {header : roce_selective.RoceSelectiveAckHeader} {cls : U8} {stop : U64} :
    Holds (scalar.selective.feedback_ack g r s node a packet header cls stop true false) fun v => ∀ res, v.1 = .Ok res →
      (res.completed_stage ≠ none ↔ r.snd_una < r.pacer.total_bytes ∧ v.2.2.1.snd_una ≥ r.pacer.total_bytes) := by
  unfold scalar.selective.feedback_ack
  have silent : ∀ g r s, scalar.selective.snapshot false g r s = ok none := fun _ _ _ => rfl
  simp only [silent, bind_ok, Bool.false_eq_true, ite_false, ite_true]
  refine Holds.bind fun _ _ => Holds.pair ?_
  refine Holds.bind fun flow _ => ?_
  split
  case h_2 => exact Holds.back fun _ => Holds.pure fun res eq => nomatch eq
  refine Holds.bind fun _ _ => Holds.bind fun _ _ => Holds.pair ?_
  refine Holds.bind fun _ _ => Holds.pair ?_
  refine Holds.bind fun _ _ => ?_
  refine Holds.step old_una fun ⟨out, r1, s1⟩ was => ?_
  cases out with
  | Err e => exact Holds.pure fun res eq => nomatch eq
  | Ok o =>
  cases o with
  | none => exact Holds.pure fun res eq => nomatch eq
  | some u =>
  replace was : u.old_snd_una = r.snd_una := was u rfl
  repeat' first
    | refine Holds.back fun _ => ?_
    | refine Holds.back' fun _ => ?_
    | refine Holds.pair ?_
    | exact Holds.fail
    | refine Holds.step (Q := fun v : image.RoceGenerator × roce_selective.RoceSelectiveSenderState × Option (U64 × U64 × U64) =>
        v.1.snd_una = r1.snd_una ∧ (v.2.2 ≠ none ↔ u.old_snd_una < r.pacer.total_bytes ∧ r1.snd_una ≥ r.pacer.total_bytes)) ?_ fun _ ⟨_, _⟩ => ?_
    | refine Holds.step (Q := fun v : image.RocePacer × roce_selective.RoceSelectiveSenderState × Option (U64 × U64 × U64) =>
        (v.2.2 ≠ none ↔ u.old_snd_una < r.pacer.total_bytes ∧ r1.snd_una ≥ r.pacer.total_bytes)) ?_ fun _ _ => ?_
    | refine Holds.step (Q := fun v : image.RoceGenerator × roce_selective.RoceSelectiveSenderState × Bool => v.1.snd_una = r1.snd_una) ?_
        fun _ _ => ?_
    | refine Holds.step (Q := fun v : image.RoceGenerator × dcqcn.DcqcnAdvance => v.1.snd_una = r1.snd_una) ?_ fun _ _ => ?_
    | refine Holds.step (Q := fun v : image.FlowGeneratorState × image.RoceGenerator × Bool => v.2.1.snd_una = r1.snd_una) ?_ fun _ _ => ?_
    | refine Holds.step (Q := fun v : image.RoceGenerator × Bool => v.1.snd_una = r1.snd_una) ?_ fun _ _ => ?_
    | refine Holds.step (Q := fun v : image.RoceGenerator × image.PacketDescriptor × Option dcqcn.DcqcnTransitionRecord =>
        v.1.snd_una = r1.snd_una) ?_ fun _ _ => ?_
    | refine Holds.step (Q := fun v : image.FlowGeneratorState × image.RoceGenerator × dcqcn.DcqcnAdvance × Option U64 =>
        v.2.1.snd_una = r1.snd_una) ?_ fun _ _ => ?_
    | refine Holds.step (Q := fun v : image.FlowGeneratorState × image.RoceGenerator × Option U64 =>
        v.2.1.snd_una = r1.snd_una) ?_ fun _ _ => ?_
    | refine Holds.step (Q := fun v : Option U64 × image.FlowGeneratorState × image.RoceGenerator => v.2.2.snd_una = r1.snd_una) ?_ fun _ _ => ?_
    | refine Holds.step restart_una fun _ _ => ?_
    | refine Holds.step recheck_una fun _ _ => ?_
    | refine Holds.bind fun _ _ => ?_
    | refine Holds.pure ?_
    | refine either (fun _ => ?_) (fun _ => ?_)
    | split
  all_goals first
    | (intro res eq; cases eq; done)
    | rfl
    | assumption
    | (intro res eq; cases eq; simp_all; done)
    | (simp_all; done)

private theorem exhaust_una {r : image.RoceGenerator} {s : roce_selective.RoceSelectiveSenderState} {early : Bool} :
    Holds (roce_selective.exhaust_selective_sender r s early) fun v => v.2.1.snd_una = r.snd_una := by
  unfold roce_selective.exhaust_selective_sender
  repeat' first
    | refine Holds.step (Q := fun v : image.RoceGenerator × Option U64 => v.1.snd_una = r.snd_una) ?_ fun _ _ => ?_
    | refine Holds.back fun _ => ?_
    | refine Holds.back' fun _ => ?_
    | refine Holds.bind fun _ _ => ?_
    | refine Holds.pair ?_
    | exact Holds.fail
    | refine Holds.pure ?_
    | refine either (fun _ => ?_) (fun _ => ?_)
    | split
  all_goals first
    | rfl
    | assumption

/-- A NACK does not move the first byte without acknowledgment, and it ends no flow. -/
private theorem nack_una {r : image.RoceGenerator} {s : roce_selective.RoceSelectiveSenderState} {target now : U64} :
    Holds (roce_selective.apply_selective_nack r s target now) fun v => v.2.1.snd_una = r.snd_una := by
  unfold roce_selective.apply_selective_nack
  repeat' first
    | refine Holds.step exhaust_una fun _ _ => ?_
    | refine Holds.back fun _ => ?_
    | refine Holds.back' fun _ => ?_
    | refine Holds.bind fun _ _ => ?_
    | refine Holds.pair ?_
    | exact Holds.fail
    | refine Holds.pure ?_
    | refine either (fun _ => ?_) (fun _ => ?_)
    | split
  all_goals first
    | rfl
    | assumption

end DispatchProof.HostArm

namespace DispatchProof.OnSpec

open Aeneas Aeneas.Std Result RustTime DaysExecutor DispatchSpec EventProof FelProof.Live
open Model Completion SwitchArm HostArm Assembly
open SelectiveProof (Live ReceiverInv)

variable {net : image.SimulationImage} {s₀ : image.HostState} {id slot : Nat} {input : RoleState Rows .host} {a : Raw} {mark : Bool} {seq : Nat}

/-- **The records of a host with stages are valid**, those of a pair whose stage has not started too. -/
theorem Sided.recovering (old : Sided net s₀ input.privateState.rest) : Recovering true net ⟨id, .host, slot⟩ input := old.pairs

/-- **The shipped code says that an ACK or a NACK ends the flow** exactly if the window reaches the last byte and was not there before. -/
theorem selective_ends {node : event.NodeId} {packet : image.PacketDescriptor} {said : SelectiveSaid}
    {sel : Option roce_selective.HostSelectiveRoceState} {pfc : Option image.HostPfcState} {position : Usize} {g : image.FlowGeneratorState}
    {r r' : image.RoceGenerator} {out : SelectiveReaction} (kind : g.kind = .Roce r) (kind' : out.generator.kind = .Roce r')
    (run : SelectiveReacts node net packet said sel pfc position g a out) : out.ended ≠ none ↔ Ends r r' := by
  obtain ⟨_, r0, s0, _, res, r1, s1, _, is, _, react, _, _, _, _, ended⟩ := run
  cases kind.symm.trans is
  rw [ended]
  cases said with
  | ack header =>
    obtain ⟨_, _, _, _, _, _, _, _, _, _, lands⟩ := ack_reaches _ react res rfl
    obtain ⟨_, ⟨r2, is2, two⟩, one, _⟩ := lands res rfl
    cases kind'.symm.trans is2
    have una : r'.snd_una = r1.snd_una := congrArg (·.2.2.2.2.2) (two.trans one.symm)
    rw [ack_ends _ react res rfl, Ends, una]
    rfl
  | nack header =>
    obtain ⟨_, _, _, _, _, _, _, took, _, ends, lands⟩ := nack_reaches _ react res rfl
    obtain ⟨_, ⟨r2, is2, two⟩, _⟩ := lands res rfl
    cases kind'.symm.trans is2
    have una : r'.snd_una = r.snd_una := (congrArg (·.2.2.2.2.2) two).trans (nack_una _ took)
    refine ⟨fun some' => (ends some').elim, fun over => absurd over.1 ?_⟩
    rw [← una]; exact Nat.not_lt.mpr over.2

/-- **An ACK or a NACK at a sender with selective recovery, at a host with stages.** `SelectiveFedOnSpec` is the step of the sender. If the
    ACK ends the flow, the end counts at each stage of the host that lists it, and the stages that are ready start. A NACK ends no flow. `c.index`
    is the look-up table of the stages, as in `RoceData`. -/
def StagedSelectiveReply (net : image.SimulationImage) (content : Nat → Nat → Option Content) (a : Raw) (mark : Bool) (seq : Nat)
    (input : RoleState Rows .host) (res : TransitionResult Rows .host) : Prop :=
  let st := input.privateState.rest.state
  ∃ (packet : image.PacketDescriptor) (said : SelectiveSaid) (cls : U8) (position : Usize) (g : image.FlowGeneratorState)
    (r r' : image.RoceGenerator) (s s' : roce_selective.RoceSelectiveSenderState) (out : SelectiveReaction) (first : Plan HostArm.Kept),
    Brings content a packet ∧ packet.kind = said.kind ∧ st.generators.val[position.val]? = some g ∧ g.flow = packet.flow ∧
    g.kind = .Roce r ∧ recordFor st.roce_selective g.flow = some s ∧ scalar.image_flow_priority net g.flow = ok (.Ok cls) ∧
    SelectiveFedOnSpec net.stop_time_ns cls said st.pfc position g r s a out r' s' ∧ out.generator.kind = .Roce r' ∧
    Records st.roce_selective out.selective g.flow s' ∧
    first = { rest := { input.privateState.rest with state := { st with
                generators := st.generators.set position out.generator, roce_selective := out.selective, pfc := out.pfc } }
              wake := input.privateState.wake, waiting := input.privateState.waiting, join := ⟨false, [], [], [], input.serviceQueue⟩
              ops := asks a.target r'.pacing_timer_payload out.timers.tick_ns out.timers.timer_ns, ends := some .Feedback } ∧
    (¬Ends r r' ∧ Follows input a mark seq first res (out.timers.superseded_ns.map fun t => ⟨.roce r'.pacing_timer_payload.val, t.val⟩) ∨
      Ends r r' ∧ ∃ (i : stage_index.HostStageSlot) (c : Board) (ms : List Begun), input.privateState.rest.index = some i ∧
        Feeds net a.target a.key.time_ns out.selective (·.local) packet.flow .completed (tablesOf (boardAfter input first i)) ms (tablesOf c) ∧
        Follows input a mark seq (withStarts first i c ms) res (out.timers.superseded_ns.map fun t => ⟨.roce r'.pacing_timer_payload.val, t.val⟩))

/-- **Each ACK and each NACK at a sender with selective recovery is a step of the specification**, with or without stages. -/
theorem staged_selective_reply {content : Nat → Nat → Option Content} {plan : Plan HostArm.Kept} {timer : Option ArmedTimer}
    {res : TransitionResult Rows .host} (one : OneSender net) (joined : Joined net) (now : OccursAt net slot input.privateState.rest)
    (all : Sided net s₀ input.privateState.rest) (does : selectiveReplies content .host input a plan timer) (follows : Follows input a mark seq plan res timer) :
    StagedSelectiveReply net content a mark seq input res := by
  obtain ⟨packet, said, position, i, g, out, c, ms, first, brought, spoken, index, finds, at', step, made, starts, rfl, rfl⟩ := does
  have flow : g.flow = packet.flow := now.occurs.named index finds at'
  rw [now.occurs.image] at step starts
  have ⟨_, r, s, back, _, _, _, _, kind, found, _⟩ := step
  have look : recordFor input.privateState.rest.state.roce_selective g.flow = some s := flow ▸ recordFor_some found
  obtain ⟨r', s', cls, class', spec, stored, kind', _, named, token⟩ := (all.pairs.live _ g r s at' kind look).feeds kind found step
  rw [token] at follows
  have ends := selective_ends kind kind' step
  have K := SelectiveReacts.keeps flow step
  refine ⟨packet, said, cls, position, g, r, r', s, s', out, first, brought, spoken, at', flow, kind, look, flow ▸ class', spec, kind',
    flow ▸ stored ▸ records_of found named, by rw [made, token], ?_⟩
  rcases follows_feeds now one joined index finds at' K.flow (fun t is => by cases kind'.symm.trans is) (by rw [made]) all.within (by rw [made])
    starts with ⟨none', rfl, rfl⟩ | ⟨some', feeds⟩
  · refine .inl ⟨fun e => ends.mpr e none', ?_⟩
    rw [show withStarts first i (boardAfter input first i) [] = first by subst made; exact withStarts_quiet index rfl] at follows
    exact follows
  · exact .inr ⟨ends.mp some', i, c, ms, index, feeds, follows⟩

/-! ## The receiver -/

/-- **RoCE data at a receiver with selective recovery, whose bytes may count for a stage.** The step of the receiver is the one of
    `SelectiveSegment`. `c.index` is the look-up table of the stages, as in `RoceData`. -/
def StagedSelectiveSegment (net : image.SimulationImage) (content : Nat → Nat → Option Content) (a : Raw) (mark : Bool) (seq : Nat)
    (input : RoleState Rows .host) (res : TransitionResult Rows .host) : Prop :=
  let st := input.privateState.rest.state
  ∃ (packet : image.PacketDescriptor) (header : image.RoceDataHeader) (sel : roce_selective.HostSelectiveRoceState) (position : Usize)
    (r r' : roce_selective.RoceSelectiveReceiverState) (count total next sourced : U64) (idle : Bool)
    (arrival : scalar.selective.SelectiveArrival) (answer : Option scalar.selective.SelectiveFeedback) (ready wake : Bool)
    (out : Option (image.PacketDescriptor × Bool)) (first : Plan HostArm.Kept) (i : stage_index.HostStageSlot) (c : Board) (ms : List Begun),
    Brings content a packet ∧ packet.kind = .RoceData header ∧ st.roce_selective = some sel ∧
    sel.receivers.val[position.val]? = some r ∧ r.flow = packet.flow ∧ count.val = net.nodes.val.length ∧
    (idle = true ↔ input.committedService = []) ∧ Received r packet header arrival r' ∧
    SelectiveAnswered a.target count r' arrival idle input.privateState.wake st.received_packets st.next_payload_seq st.sourced_packets
      total next sourced answer ready wake ∧ HostArm.Returned packet ready answer out ∧
    first = settles input a { st with
      roce_selective := some { sel with receivers := sel.receivers.set position r' }, received_packets := total, next_payload_seq := next
      sourced_packets := sourced } wake out (ends := some .Delivered) ∧ input.privateState.rest.index = some i ∧
    Feeds net a.target a.key.time_ns first.rest.state.roce_selective (·.inbound) packet.flow (.delivered arrival.outcome.frontier_advance.val)
      (tablesOf (boardAfter input first i)) ms (tablesOf c) ∧
    Follows input a mark seq (withStarts first i c ms) res

/-- **Each RoCE data packet at a receiver with selective recovery is a step of the specification**, with or without stages. -/
theorem staged_selective_segment {content : Nat → Nat → Option Content} {plan : Plan HostArm.Kept} {timer : Option ArmedTimer}
    {res : TransitionResult Rows .host} (now : OccursAt net slot input.privateState.rest) (one : OneSender net) (joined : Joined net)
    (all : Sided net s₀ input.privateState.rest) (does : selectiveDataReplies content .host input a plan timer) (follows : Follows input a mark seq plan res timer) :
    StagedSelectiveSegment net content a mark seq input res := by
  obtain ⟨packet, header, sel, position, r, r', count, busy, arrival, answer, ready, total, next, sourced, wake, out, i, ms, c, first,
    brought, kind, has, chosen, size, serves, arrive, respond, returned, index, made, arrived, rfl, rfl⟩ := does
  rw [now.occurs.image] at size arrived
  have feeds := arrived.feeds (hosted_after now one joined index (by rw [made]; rfl) (by rw [made]; rfl)) (by rw [made]; rfl)
  subst made
  refine ⟨packet, header, sel, position, r, r', count, total, next, sourced, busy.isNone, arrival, answer, ready, wake, out, _, i, c, ms, brought,
    kind, has, chosen.2, ?_, size, ?_, (arrive_received (all.pairs.receivers sel has r (List.mem_of_getElem? chosen.2)) kind arrive).1,
    selective_answered respond, returned, rfl, index, feeds, follows⟩
  · obtain ⟨t, here, named⟩ := position_flow chosen.1
    cases Option.some.inj (chosen.2.symm.trans here)
    exact same named
  · rw [← serves]; cases busy <;> simp

end DispatchProof.OnSpec
