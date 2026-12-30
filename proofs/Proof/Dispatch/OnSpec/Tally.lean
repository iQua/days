import Proof.Dispatch.OnSpec.HostStands
import Proof.Dispatch.OnSpec.State
import Proof.Dispatch.FeedbackArrival

/-! # Feedback that a host only counts

A feedback packet without a transport, or of a transport that the run or the host does not use (`Tallied`), has no protocol step.
The host counts it at the first sender of the flow. Without such a sender it counts a received packet. -/

namespace DispatchProof.OnSpec

open Aeneas Aeneas.Std Result RustTime DaysExecutor DispatchSpec EventProof FelProof.Live
open Model Completion SwitchArm HostArm Assembly

/-- **The host counts a feedback packet.** The counter of one sender, or of the host, is one more. Nothing else changes, and the step
    sends nothing. -/
def Tally (HPCC : Bool) (content : Nat → Nat → Option Content) (a : Raw) (mark : Bool) (seq : Nat) (input : RoleState Rows .host)
    (res : TransitionResult Rows .host) : Prop :=
  let k := input.privateState.rest
  ∃ (packet : image.PacketDescriptor) (count : U64), Brings content a packet ∧
    Tallied HPCC k.state.roce_selective.isSome (sacked k.state.tcp_receivers packet.flow true) packet.kind ∧
    ((∃ (position : Usize) (g : image.FlowGeneratorState), k.state.generators.val[position.val]? = some g ∧ g.flow = packet.flow ∧
        count.val = g.feedback.arrivals.val + 1 ∧
        Follows input a mark seq (quietly input (resend k position { g with feedback := { g.feedback with arrivals := count } })) res) ∨
      k.finds packet.flow none ∧ count.val = k.state.received_packets.val + 1 ∧
        Follows input a mark seq (quietly input { k with state := { k.state with received_packets := count } }) res)

theorem tally {HPCC : Bool} {net : image.SimulationImage} {content : Nat → Nat → Option Content} {a : Raw} {mark : Bool} {seq : Nat} {slot : Nat}
    {input : RoleState Rows .host} {plan : Plan HostArm.Kept} {timer : Option ArmedTimer} {res : TransitionResult Rows .host}
    (now : OccursAt net slot input.privateState.rest) (does : feedbackReplies HPCC content .host input a plan timer)
    (follows : Follows input a mark seq plan res timer) : Tally HPCC content a mark seq input res := by
  obtain ⟨packet, i, count, rest, how, brings, kind, index, what, rfl, rfl⟩ := does
  refine ⟨packet, count, brings, kind, ?_⟩
  rcases what with ⟨position, g, finds, at', value, rfl, _⟩ | ⟨finds, value, rfl, _⟩
  · exact .inl ⟨position, g, at', now.occurs.named index finds at', value, ⟨follows.state, follows.sends, follows.cancels⟩⟩
  · exact .inr ⟨⟨i, index, finds⟩, value, ⟨follows.state, follows.sends, follows.cancels⟩⟩

end DispatchProof.OnSpec
