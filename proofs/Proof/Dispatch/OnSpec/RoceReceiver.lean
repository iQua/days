import Proof.Dispatch.OnSpec.HostStands
import Proof.Dispatch.OnSpec.Stageless
import Proof.Dispatch.ReceiverLaws
import Proof.Dispatch.AnswerCase

/-! # RoCE data at a Go-back-N receiver -/

namespace DispatchProof.OnSpec

open Aeneas Aeneas.Std Result RustTime DaysExecutor DispatchSpec EventProof FelProof.Live
open Model Completion SwitchArm HostArm Assembly

/-- **RoCE data at a Go-back-N receiver.** `Accepted` is the step of the specification: data in order moves the receiver,
    and a gap makes a NACK or a suppressed one. `answered` gives the answer an id and counts it, and `Returned` is the
    packet that carries it. The receiver keeps no selective record for the flow. `index` is the look-up table of the stages, which is not a part of the
    protocol: in each state of a run it agrees with the stages of the host (`Still.indexed`). -/
def RoceData (net : image.SimulationImage) (content : Nat → Nat → Option Content) (a : Raw) (mark : Bool) (seq : Nat)
    (input : RoleState Rows .host) (res : TransitionResult Rows .host) : Prop :=
  let st := input.privateState.rest.state
  ∃ (packet : image.PacketDescriptor) (header : image.RoceDataHeader) (rs : Slice image.RoceReceiverState) (position : Usize)
    (r r' : image.RoceReceiverState) (count total next sourced : U64) (idle : Bool) (arrival : scalar.qp.Arrival)
    (id : Option event.PayloadId) (out : Option (image.PacketDescriptor × Bool)) (index : Option stage_index.HostStageSlot)
    (ready wake : Bool) (first plan : Plan HostArm.Kept),
    ready = RoceProof.ready (RoceProof.action arrival.action).sendsFeedback idle input.privateState.wake ∧
    wake = (input.privateState.wake || ready) ∧
    Brings content a packet ∧ packet.kind = .RoceData header ∧ Unselective st.roce_selective packet.flow ∧ st.roce_receivers = some rs ∧
    rs.val[position.val]? = some r ∧ r.flow = packet.flow ∧ count.val = net.nodes.val.length ∧
    (idle = true ↔ input.committedService = []) ∧
    RoceProof.Accepted r packet header a.key.time_ns arrival r' ∧
    RoceProof.answered a.target count a.key packet header r' arrival st.received_packets st.next_payload_seq st.sourced_packets
      idle input.privateState.wake id total next sourced ∧
    (∀ p, id = some p → ∃ reply, out = some (reply, ready) ∧
      RoceProof.Returned packet header (RoceProof.answerTo r' arrival packet.ecn_marked p) reply) ∧ (id = none → out = none) ∧
    first = settles input a { st with
      roce_receivers := some (rs.set position r'), received_packets := total, next_payload_seq := next, sourced_packets := sourced }
      wake out (ends := some .Delivered) ∧
    plan = { first with rest := { first.rest with index := index } } ∧
    Follows input a mark seq plan res

/-- **Each RoCE data packet at a Go-back-N receiver is a step of the specification**, in a run without stages. -/
theorem roce_data {net : image.SimulationImage} {content : Nat → Nat → Option Content} {a : Raw} {mark : Bool} {seq : Nat} {slot : Nat}
    {input : RoleState Rows .host} {plan : Plan HostArm.Kept} {timer : Option ArmedTimer} {res : TransitionResult Rows .host}
    (flat : Unstaged net) (now : OccursAt net slot input.privateState.rest)
    (does : roceDataReplies content .host input a plan timer) (follows : Follows input a mark seq plan res timer) :
    RoceData net content a mark seq input res := by
  obtain ⟨packet, header, rs, position, r, r', count, busy, arrival, answer, ready, record, total, next, sourced, wake, out, i, ms, c,
    first, brought, kind, unselective, table, finds, at', size, serves, arrive, respond, carries, index, rfl, arrived, rfl, rfl⟩ := does
  obtain ⟨spec, id, answered, rfl, rfl, rfl, reply⟩ := roce_data_spec kind arrive respond carries
  obtain ⟨rfl, index', rfl⟩ := unstaged_arrived (now.unstaged flat) rfl arrived
  rw [withStarts_indexed rfl] at follows
  rw [now.occurs.image] at size
  refine ⟨packet, header, rs, position, r, r', count, total, next, sourced, busy.isNone, arrival, id, out, _, _, _, _, _, rfl, rfl, brought, kind, unselective, table,
    at', ?_, size, ?_, spec, answered, fun p is => reply _ (by rw [is]; rfl), ?_, rfl, rfl, follows⟩
  · obtain ⟨t, here, named⟩ := position_flow finds
    cases Option.some.inj (at'.symm.trans here)
    exact same named
  · rw [← serves]; cases busy <;> simp
  · rintro rfl
    simpa [Carries] using carries

end DispatchProof.OnSpec
