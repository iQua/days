import Proof.Dispatch.OnSpec.State
import Proof.Dispatch.ReceiverLaws

/-! # Data at a DCQCN receiver

The receiver is the notification point of DCQCN: it counts the packet, and answers a marked one with a notification
if the last one is old enough. -/

namespace DispatchProof.OnSpec

open Aeneas Aeneas.Std Result RustTime DaysExecutor DispatchSpec EventProof FelProof.Live
open Model Completion SwitchArm HostArm Assembly

/-- **Data at a DCQCN receiver.** `Notified` is the notification point of the DCQCN specification. -/
def DcqcnData (content : Nat → Nat → Option Content) (a : Raw) (mark : Bool) (seq : Nat) (input : RoleState Rows .host)
    (res : TransitionResult Rows .host) : Prop :=
  let st := input.privateState.rest.state
  ∃ (packet : image.PacketDescriptor) (rs : Slice image.DcqcnReceiverState) (position : Usize)
    (receiver r' : image.DcqcnReceiverState) (count : U64) (busy : Option event.PayloadId) (total next sourced : U64)
    (wake : Bool) (out : Option (image.PacketDescriptor × Bool)) (plan : Plan HostArm.Kept),
    Brings content a packet ∧ packet.kind = .Data ∧ st.dcqcn_receivers = some rs ∧
    scalar.flow_position image.DcqcnReceiverState.Insts.Days_executorScalarOfFlow rs packet.flow = ok (some position) ∧
    rs.val[position.val]? = some receiver ∧ count.val = input.privateState.rest.net.nodes.val.length ∧
    (busy.map (·.val)).toList = input.committedService ∧
    DcqcnProof.Notified a.target count a.key.time_ns.val packet receiver st.received_packets st.next_payload_seq
      st.sourced_packets busy input.privateState.wake out r' total next sourced wake ∧
    plan = settles input a { st with
      dcqcn_receivers := some (rs.set position r'), received_packets := total, next_payload_seq := next
      sourced_packets := sourced } wake out (ends := some .Delivered) ∧
    Follows input a mark seq plan res

/-- **Each data packet at a DCQCN receiver is a step of the specification.** -/
theorem dcqcn_data {content : Nat → Nat → Option Content} {a : Raw} {mark : Bool} {seq : Nat} {input : RoleState Rows .host}
    {plan : Plan HostArm.Kept} {timer : Option ArmedTimer} {res : TransitionResult Rows .host}
    (does : dcqcnReplies content .host input a plan timer) (follows : Follows input a mark seq plan res timer) :
    DcqcnData content a mark seq input res := by
  obtain ⟨packet, rs, position, receiver, r', count, busy, total, next, sourced, wake, out, h1, data, h3, h4, h5, h6, h7,
    run, made, rfl⟩ := does
  exact ⟨packet, rs, position, receiver, r', count, busy, total, next, sourced, wake, out, plan, h1, data, h3, h4, h5, h6, h7,
    dcqcn_data_spec data run, made, follows⟩

end DispatchProof.OnSpec
