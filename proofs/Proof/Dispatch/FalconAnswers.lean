import Proof.Dispatch.FalconAnswered
import Proof.Dispatch.FalconFeedback
import Proof.Dispatch.SwiftArrivals

/-! # Both directions of a Falcon arrival

The input fixes the receiver's label and the two-ended stream. The
board for later starts sees the reply and timer already posted. -/

namespace DispatchProof.HostArm

open Aeneas Aeneas.Std Result RustTime DaysExecutor DispatchSpec EventProof FelProof.Live
open Model Completion SwitchArm

/-- A data arrival with its bitmap and possible timer. -/
def falconDataReplies (sent : Sent) (label : Raw → Option U32) : Replies (Role Kept)
  | .switch, _, _, _, _ => False
  | .host, input, a, plan, timer =>
    let st := input.privateState.rest.state
    let net := input.privateState.rest.net
    let path := (label a).getD 0#u32
    ∃ (packet : image.PacketDescriptor) (header : falcon.FalconDataHeader), ∃ r arrival r' ends, ∃ (counted : U64), ∃ start size
      next sourced wake o i ms c first,
      Brings sent a packet ∧ packet.kind = .FalconData header ∧
      RxUpdate packet.flow net.stop_time_ns.val r r' st.swift_receivers ends ∧
      falcon.on_data r a.key.time_ns packet.size_bytes header path = ok (.Ok arrival, r') ∧
      counted.val = st.received_packets.val + 1 ∧ MovedBy r r' header start size ∧
      IssuesAck a.target net.nodes.val.length packet.flow (occupied input) input.privateState.wake
        st.next_payload_seq st.sourced_packets path arrival.reply next sourced wake o ∧
      input.privateState.rest.index = some i ∧
      first = { settles input a { st with
          swift_receivers := ends, received_packets := counted, next_payload_seq := next, sourced_packets := sourced }
          wake (ackWake o) (ends := some .Delivered) (bitmap := ackBits o) with
        ops := ackOps a o r'.ack_timer_payload (ackDue r' net.stop_time_ns.val) } ∧
      Arrived net a.target a.key.time_ns packet.flow (.Segment start packet.size_bytes size) (boardAfter input first i) ms c ∧
      plan = withStarts first i c ms ∧ timer = none

variable {sent : Sent} {carried : Carried} {label : Raw → Option U32} {nodes : List NodeDescriptor} {S : Bool}

theorem falconDataReplies_once {k input a plan plan' timer timer'}
    (one : falconDataReplies sent label k input a plan timer) (two : falconDataReplies sent label k input a plan' timer') :
    plan = plan' ∧ timer = timer' := by
  cases k with
  | switch => exact one.elim
  | host =>
  obtain ⟨p, h, _, _, _, _, count, _, _, _, _, _, _, _, _, _, _, came, kind, put, step, total, moved,
    issue, slot, rfl, arrived, rfl, rfl⟩ := one
  obtain ⟨_, _, _, _, _, _, count', _, _, _, _, _, _, _, _, _, _, came', kind', put', step', total', moved',
    issue', slot', rfl, arrived', rfl, rfl⟩ := two
  obtain rfl := came.once came'
  obtain rfl := image.PacketKind.FalconData.inj (kind.symm.trans kind')
  obtain ⟨rfl, eq⟩ := put.once put'
  cases CardProof.same (step.symm.trans step')
  cases eq rfl
  obtain rfl : count = count' := UScalar.eq_of_val_eq (total.trans total'.symm)
  obtain ⟨rfl, rfl⟩ := moved.once moved'
  obtain ⟨rfl, rfl, rfl, rfl⟩ := issue.once issue'
  cases slot.symm.trans slot'
  obtain ⟨rfl, rfl⟩ := arrived.once arrived'
  exact ⟨rfl, rfl⟩

theorem falconDataReplies.packet {input a plan timer}
    (does : falconDataReplies sent label .host input a plan timer) :
    ∃ p h, Brings sent a p ∧ p.kind = .FalconData h := by
  obtain ⟨p, h, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, came, kind, _⟩ := does
  exact ⟨p, h, came, kind⟩

theorem falcon_hears_packet {input a plan timer}
    (does : heardBy sent carried (falconHears nodes S) .host input a plan timer) :
    ∃ p, Brings sent a p ∧ ReverseAck p.kind := by
  obtain ⟨p, _, _, _, _, _, _, _, _, _, _, came, _, _, _, heard, _⟩ := does
  obtain ⟨said, h, _, _, _, _, _, _, _, _, _, _, word, _⟩ := heard
  refine ⟨p, came, ?_⟩
  cases said <;> cases kind : p.kind <;> rw [kind] at word <;> first
    | exact word.elim
    | exact .inl ⟨_, rfl⟩
    | exact .inr (.inl ⟨_, rfl⟩)
    | exact .inr (.inr ⟨_, rfl⟩)

def falconAnswers (sent : Sent) (carried : Carried) (label : Raw → Option U32) (nodes : List NodeDescriptor) (S : Bool) :
    Replies (Role Kept) := fun k input a plan timer =>
  falconDataReplies sent label k input a plan timer ∨ heardBy sent carried (falconHears nodes S) k input a plan timer

theorem falcon_exclusive {k input a plan plan' timer timer'}
    (one : falconDataReplies sent label k input a plan timer)
    (two : heardBy sent carried (falconHears nodes S) k input a plan' timer') : False := by
  cases k with
  | switch => exact one.elim
  | host =>
  obtain ⟨p, h, came, kind⟩ := one.packet
  obtain ⟨_, came', word⟩ := falcon_hears_packet two
  obtain rfl := came.once came'
  have := word.fields.1
  rw [kind] at this
  cases this

theorem falconAnswers_once {k input a plan plan' timer timer'}
    (one : falconAnswers sent carried label nodes S k input a plan timer)
    (two : falconAnswers sent carried label nodes S k input a plan' timer') : plan = plan' ∧ timer = timer' := by
  rcases one with one | one <;> rcases two with two | two
  · exact falconDataReplies_once one two
  · exact (falcon_exclusive one two).elim
  · exact (falcon_exclusive two one).elim
  · exact heardBy_once (hears := falconHears nodes S) falconHears_once one two

theorem swiftReplies.falcon_data {input a plan timer}
    (does : falconDataReplies sent label .host input a plan timer) :
    swiftReplies sent carried (falconAnswers sent carried label nodes S) .host input a plan timer := by
  obtain ⟨p, h, came, kind⟩ := does.packet
  exact ⟨p, came, by rw [kind]; exact Or.inl does⟩

theorem swiftReplies.falcon_reply {input a plan timer}
    (does : heardBy sent carried (falconHears nodes S) .host input a plan timer) :
    swiftReplies sent carried (falconAnswers sent carried label nodes S) .host input a plan timer := by
  obtain ⟨p, came, reply⟩ := falcon_hears_packet does
  refine ⟨p, came, ?_⟩
  rcases reply with ⟨_, k⟩ | ⟨_, k⟩ | ⟨_, k⟩ <;> rw [k] <;> exact Or.inr does

end DispatchProof.HostArm
