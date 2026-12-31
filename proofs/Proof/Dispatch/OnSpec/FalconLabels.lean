import Proof.Dispatch.OnSpec.SprayMoves

/-! # The source of Falcon's PLB labels

A reply sent on arrival uses the choice passed to the receiver. A delayed
reply can run after the data packet and its choice have left the store. The
actual timer call reads the label saved by the receiver. The sender hands a
PLB event to the sprayer only when processing its reply produced one. -/

namespace DispatchProof.OnSpec

open Aeneas Aeneas.Std Result RustTime

/-- The two ways a receiver supplies the packet and its label to `falcon_answer`. -/
inductive FalconCopy (x : scalar.TransitionState) (node : image.NodeDescriptor) (a : event.PayloadId)
    (packet : image.PacketDescriptor) : image.PacketDescriptor → U32 → Prop
  | data {parent : event.Event} {header label causes y causes' answer}
      (payload : parent.payload = a) (kind : packet.kind = .FalconData header)
      (read : scalar.host.TransitionState.echoed_choice true x packet.id = ok label)
      (received : scalar.host.falcon.TransitionState.falcon_receive x node parent packet header label causes =
        ok (.Ok (some answer), y, causes')) :
      FalconCopy x node a packet answer.packet answer.label
  | timer {parent : event.Event} {y answer}
      (payload : parent.payload = a) (kind : packet.kind = .FalconAckTimer)
      (held : scalar.host.falcon.TransitionState.falcon_held_ack x node parent packet.flow = ok (.Ok (some answer), y)) :
      FalconCopy x node a packet answer.packet answer.label

/-- The option handed to the sender. Extended ACKs take their bitmap from
    the host's live table. Other acknowledgments use the zero vector. -/
inductive FalconOption (x : scalar.TransitionState) (node : image.NodeDescriptor) (packet : image.PacketDescriptor) :
    scalar.TransitionState → Array U64 2#usize → Prop
  | empty (plain : scalar.sack.carries_option packet.kind = ok false) :
      FalconOption x node packet x (Array.repeat 2#usize 0#u64)
  | took {y row bitmap} (tag : scalar.sack.carries_option packet.kind = ok true)
      (read : scalar.sack.TransitionState.take_sack x node packet.id true = ok (.Ok row, y))
      (bits : image.SackReply.bitmap row = ok bitmap) :
      FalconOption x node packet y bitmap

/-- The four PLB inputs are projections of the very result that updated the pair. -/
inductive FalconEvent (x : scalar.TransitionState) (node : image.NodeDescriptor) (parent : event.Event)
    (packet : image.PacketDescriptor) (reply : falcon.FalconReplyKind × image.SwiftAckHeader) : plb.AckEvent → Prop
  | heard {y z w children children' bitmap out event}
      (taken : FalconOption x node packet y bitmap)
      (delivered : scalar.host.TransitionState.deliver true y node.id parent packet .Feedback = ok (.Ok (), z))
      (acted : scalar.host.falcon.TransitionState.falcon_replied true z node parent packet
        ⟨reply.1, reply.2, bitmap⟩ children = ok (.Ok out, w, children'))
      (made : out.outcome.plb = some event) :
      FalconEvent x node parent packet reply
        ⟨event.packets_acked, event.smoothed_delay_ns, event.delay_target_ns, event.old_window_q16⟩

end DispatchProof.OnSpec
