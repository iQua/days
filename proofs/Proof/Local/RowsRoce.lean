import Proof.Local.RowsReply

/-! # RoCE and TCP feedback with outstanding replies -/

namespace LocalProof.Rows

open Aeneas Aeneas.Std Result RustTime DispatchProof

variable {S : Bool} {R : Owed} {g k : State}

@[agree] theorem host_roce_selective_data_arrival {node : image.NodeDescriptor} {parent : event.Event} {packet : image.PacketDescriptor} {header : image.RoceDataHeader} {children : alloc.vec.Vec event.Event} (O : Owing R g k) :
    Follow (Steps fun a b x y => a = b ∧ Side R x y) (scalar.host.TransitionState.host_roce_selective_data_arrival S g node parent packet header children) (scalar.host.TransitionState.host_roce_selective_data_arrival S k node parent packet header children) := by
  unfold scalar.host.TransitionState.host_roce_selective_data_arrival
  walk

@[agree] theorem host_selective_feedback {node : image.NodeDescriptor} {parent : event.Event} {packet : image.PacketDescriptor} {children : alloc.vec.Vec event.Event} (O : Owing R g k) :
    Follow (Steps fun a b x y => a = b ∧ Side R x y) (scalar.host.TransitionState.selective_feedback g node parent packet children) (scalar.host.TransitionState.selective_feedback k node parent packet children) := by
  unfold scalar.host.TransitionState.selective_feedback
  walk

@[agree] theorem host_roce_selective_feedback_arrival {node : image.NodeDescriptor} {parent : event.Event} {packet : image.PacketDescriptor} {ce_echo : Bool} {children : alloc.vec.Vec event.Event} (O : Owing R g k) :
    Follow (Steps fun a b x y => a = b ∧ Side R x y) (scalar.host.TransitionState.host_roce_selective_feedback_arrival S g node parent packet ce_echo children) (scalar.host.TransitionState.host_roce_selective_feedback_arrival S k node parent packet ce_echo children) := by
  unfold scalar.host.TransitionState.host_roce_selective_feedback_arrival
  walk

@[agree] theorem host_remote_arrival_maybe_selective {node : image.NodeDescriptor} {parent : event.Event} {packet : image.PacketDescriptor} {children : alloc.vec.Vec event.Event} (O : Owing R g k) :
    Follow (Steps fun a b x y => a = b ∧ Side R x y) (scalar.host.TransitionState.host_remote_arrival_maybe_selective S g node parent packet children) (scalar.host.TransitionState.host_remote_arrival_maybe_selective S k node parent packet children) := by
  unfold scalar.host.TransitionState.host_remote_arrival_maybe_selective
  walk

@[agree] theorem host_roce_data_arrival {node : image.NodeDescriptor} {parent : event.Event} {packet : image.PacketDescriptor} {header : image.RoceDataHeader} {children : alloc.vec.Vec event.Event} (O : Owing R g k) :
    Follow (Steps fun a b x y => a = b ∧ Side R x y) (scalar.host.TransitionState.host_roce_data_arrival g node parent packet header children) (scalar.host.TransitionState.host_roce_data_arrival k node parent packet header children) := by
  unfold scalar.host.TransitionState.host_roce_data_arrival
  walk

@[agree] theorem host_roce_feedback {node : image.NodeDescriptor} {parent : event.Event} {packet : image.PacketDescriptor} {header : image.RoceAckHeader} {nack : Bool} {rows : scalar.host.RoceRows} {children : alloc.vec.Vec event.Event} (O : Owing R g k) :
    Follow (Steps fun a b x y => a = b ∧ Side R x y) (scalar.host.TransitionState.roce_feedback g node parent packet header nack rows children) (scalar.host.TransitionState.roce_feedback k node parent packet header nack rows children) := by
  unfold scalar.host.TransitionState.roce_feedback
  walk

@[agree] theorem host_roce_feedback_arrival {node : image.NodeDescriptor} {parent : event.Event} {packet : image.PacketDescriptor} {header : image.RoceAckHeader} {nack : Bool} {children : alloc.vec.Vec event.Event} (O : Owing R g k) :
    Follow (Steps fun a b x y => a = b ∧ Side R x y) (scalar.host.TransitionState.host_roce_feedback_arrival g node parent packet header nack children) (scalar.host.TransitionState.host_roce_feedback_arrival k node parent packet header nack children) := by
  unfold scalar.host.TransitionState.host_roce_feedback_arrival
  walk

@[agree] theorem host_tcp_ack_arrival {DCTCP : Bool} {node : image.NodeDescriptor} {parent : event.Event} {packet : image.PacketDescriptor} {header : image.TcpAckHeader} {children : alloc.vec.Vec event.Event} (O : Owing R g k) :
    Follow (Steps fun a b x y => a = b ∧ Side R x y) (scalar.host.TransitionState.host_tcp_ack_arrival S DCTCP g node parent packet header children) (scalar.host.TransitionState.host_tcp_ack_arrival S DCTCP k node parent packet header children) := by
  unfold scalar.host.TransitionState.host_tcp_ack_arrival
  walk

end LocalProof.Rows
