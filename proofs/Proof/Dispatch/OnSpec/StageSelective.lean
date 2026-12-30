import Proof.Dispatch.OnSpec.StageRows
import Proof.Dispatch.OnSpec.SelectiveReceiver

/-! # Data at a receiver with selective recovery, in a run with stages

`staged_selective_segment` is the step of the receiver, whose bytes may count for a stage. The step of the receiver is the one of
`SelectiveSegment`. The bytes that move its frontier count at each stage of the host that lists the flow, and the stages that are ready
start. The witness is in `StageWitness`. -/

namespace DispatchProof.OnSpec

open Aeneas Aeneas.Std Result RustTime DaysExecutor DispatchSpec EventProof FelProof.Live
open Model Completion SwitchArm HostArm Assembly

variable {net : image.SimulationImage} {slot : Nat} {a : Raw} {mark : Bool} {seq : Nat} {input : RoleState Rows .host}

/-- **RoCE data at a receiver with selective recovery, whose bytes may count for a stage.** The step of the receiver is the one of
    `SelectiveSegment`. `c.index` is the look-up table of the stages, as in `RoceData`. -/
def StagedSelectiveSegment (net : image.SimulationImage) (content : Nat → Nat → Option Content) (a : Raw) (mark : Bool) (seq : Nat)
    (input : RoleState Rows .host) (res : TransitionResult Rows .host) : Prop :=
  let st := input.privateState.rest.state
  ∃ (packet : image.PacketDescriptor) (header : image.RoceDataHeader) (sel sel' : roce_selective.HostSelectiveRoceState)
    (position : Usize) (counted' : Option U64)
    (r r' : roce_selective.RoceSelectiveReceiverState) (count total next sourced : U64) (idle : Bool)
    (arrival : scalar.selective.SelectiveArrival) (answer : Option scalar.selective.SelectiveFeedback) (ready wake : Bool)
    (out : Option (image.PacketDescriptor × Bool)) (first : Plan HostArm.Kept) (i : stage_index.HostStageSlot) (c : Board) (ms : List Begun),
    Brings content a packet ∧ packet.kind = .RoceData header ∧ st.roce_selective = some sel ∧
    sel.receivers.val[position.val]? = some r ∧ r.flow = packet.flow ∧ count.val = net.nodes.val.length ∧
    (idle = true ↔ input.committedService = []) ∧ Received r packet header arrival r' ∧
    SelectiveProof.ReceiverPut sel packet.flow (sel.receivers.set position r') counted' sel' ∧
    SelectiveAnswered a.key packet header (SelectiveProof.receivedOf sel packet.flow) counted' a.target count r' arrival idle input.privateState.wake st.received_packets st.next_payload_seq st.sourced_packets
      total next sourced answer ready wake ∧ HostArm.Returned packet ready answer out ∧
    first = settles input a { st with
      roce_selective := some sel', received_packets := total, next_payload_seq := next
      sourced_packets := sourced } wake out (ends := some .Delivered) ∧ input.privateState.rest.index = some i ∧
    Feeds net a.target a.key.time_ns first.rest.state.roce_selective (·.inbound) packet.flow (.delivered arrival.outcome.frontier_advance.val)
      (tablesOf (boardAfter input first i)) ms (tablesOf c) ∧
    Follows input a mark seq (withStarts first i c ms) res

/-- **Each RoCE data packet at a receiver with selective recovery is a step of the specification**, with or without stages. -/
theorem staged_selective_segment {content : Nat → Nat → Option Content} {plan : Plan HostArm.Kept} {timer : Option ArmedTimer}
    {res : TransitionResult Rows .host} (now : OccursAt net slot input.privateState.rest) (one : OneSender net) (joined : Joined net)
    (old : HostStands net input.privateState.rest) (does : selectiveDataReplies content .host input a plan timer) (follows : Follows input a mark seq plan res timer) :
    StagedSelectiveSegment net content a mark seq input res := by
  obtain ⟨packet, header, counted, counted', back, r, r', count, busy, arrival, answer, ready, total, next, sourced, wake, out, i, ms, c, first,
    brought, kind, look, size, serves, arrive, respond, returned, index, made, arrived, rfl, rfl⟩ := does
  obtain ⟨sel, position, has, chosen, rfl, put⟩ := selective_lent look
  obtain ⟨sel', wrote, updated⟩ := put r' counted' (answer_packed respond).1
  rw [now.occurs.image] at size arrived
  have stands := old.senders
  have feeds := arrived.feeds (hosted_after now one joined index (by rw [made]; rfl) (by rw [made]; rfl))
    (sel := first.rest.state.roce_selective) (stop := net.stop_time_ns)
    (by rw [made, wrote]; rw [has] at stands; exact stands.received updated) (by rw [made]; rfl)
  subst made
  refine ⟨packet, header, sel, sel', position, counted', r, r', count, total, next, sourced, busy.isNone, arrival, answer, ready, wake, out, _, i, c, ms, brought,
    kind, has, chosen.2, ?_, size, ?_, (arrive_received (old.receivers sel has r (List.mem_of_getElem? chosen.2)) kind arrive).1,
    updated, selective_answered respond, returned, by rw [wrote], index, feeds, follows⟩
  · obtain ⟨t, here, named⟩ := position_flow chosen.1
    cases Option.some.inj (chosen.2.symm.trans here)
    exact same named
  · rw [← serves]; cases busy <;> simp

end DispatchProof.OnSpec
