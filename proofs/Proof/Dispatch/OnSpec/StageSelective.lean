import Proof.Dispatch.OnSpec.StageRows
import Proof.Dispatch.OnSpec.SelectiveReceiver

/-! # Data at a receiver with selective recovery, in a run with stages

`staged_selective_segment` is the step of the receiver, whose bytes may count for a stage. The step of the receiver is the one of
`SelectiveSegment`. The bytes that move its frontier count at each stage of the host that lists the flow, and the stages that are ready
start. The witness is in `StageWitness`. -/

namespace DispatchProof.OnSpec

open Aeneas Aeneas.Std Result RustTime DaysExecutor DispatchSpec EventProof FelProof.Live
open Model Completion SwitchArm HostArm Assembly

theorem recordFor_found {sel : Option roce_selective.HostSelectiveRoceState} {flow : event.FlowId}
    {s : roce_selective.RoceSelectiveSenderState} (is : recordFor sel flow = some s) :
    ∃ back, scalar.selective.find_sender_mut sel flow = ok (some s, back) := by
  unfold recordFor at is
  split at is
  · rename_i has
    obtain rfl := Option.some.inj is
    exact has.choose_spec
  · cases is

/-- The records of the senders do not depend on the receivers. -/
theorem recordFor_receivers {flow : event.FlowId} {state : roce_selective.HostSelectiveRoceState} (receivers) :
    recordFor (some { state with receivers := receivers }) flow = recordFor (some state) flow := by
  have forth : ∀ {st st' : roce_selective.HostSelectiveRoceState}, st'.senders = st.senders → ∀ {o back},
      scalar.selective.find_sender_mut (some st) flow = ok (o, back) →
        ∃ back', scalar.selective.find_sender_mut (some st') flow = ok (o, back') := by
    intro st st' same' o back run
    unfold scalar.selective.find_sender_mut at run ⊢
    dsimp only at run ⊢
    rw [same']
    obtain ⟨p, look, run⟩ := bound run
    rw [look, bind_ok]
    cases p with
    | none => cases same run; exact ⟨_, rfl⟩
    | some p =>
      obtain ⟨⟨_, _⟩, take, run⟩ := bound run
      cases same run
      dsimp only
      rw [take, bind_ok]
      exact ⟨_, rfl⟩
  cases one : recordFor (some state) flow with
  | some s =>
    obtain ⟨_, look⟩ := recordFor_found one
    obtain ⟨_, look⟩ := forth (st := state) (st' := { state with receivers := receivers }) rfl look
    exact recordFor_some look
  | none =>
    cases two : recordFor (some { state with receivers := receivers }) flow with
    | none => rfl
    | some s =>
      obtain ⟨_, look⟩ := recordFor_found two
      obtain ⟨_, look⟩ := forth (st := { state with receivers := receivers }) (st' := state) rfl look
      rw [recordFor_some look] at one; cases one

variable {net : image.SimulationImage} {slot : Nat} {a : Raw} {mark : Bool} {seq : Nat} {input : RoleState Rows .host}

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
    (old : HostStands net input.privateState.rest) (does : selectiveDataReplies content .host input a plan timer) (follows : Follows input a mark seq plan res timer) :
    StagedSelectiveSegment net content a mark seq input res := by
  obtain ⟨packet, header, sel, position, r, r', count, busy, arrival, answer, ready, total, next, sourced, wake, out, i, ms, c, first,
    brought, kind, has, chosen, size, serves, arrive, respond, returned, index, made, arrived, rfl, rfl⟩ := does
  rw [now.occurs.image] at size arrived
  have stands := old.senders
  have feeds := arrived.feeds (hosted_after now one joined index (by rw [made]; rfl) (by rw [made]; rfl))
    (sel := first.rest.state.roce_selective) (stop := net.stop_time_ns)
    (by rw [made]; rw [has] at stands; exact stands.recorded fun _ => recordFor_receivers _) (by rw [made]; rfl)
  subst made
  refine ⟨packet, header, sel, position, r, r', count, total, next, sourced, busy.isNone, arrival, answer, ready, wake, out, _, i, c, ms, brought,
    kind, has, chosen.2, ?_, size, ?_, (arrive_received (old.receivers sel has r (List.mem_of_getElem? chosen.2)) kind arrive).1,
    selective_answered respond, returned, rfl, index, feeds, follows⟩
  · obtain ⟨t, here, named⟩ := position_flow chosen.1
    cases Option.some.inj (chosen.2.symm.trans here)
    exact same named
  · rw [← serves]; cases busy <;> simp

end DispatchProof.OnSpec
