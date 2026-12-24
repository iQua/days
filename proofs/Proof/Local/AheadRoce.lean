import Proof.Local.AheadReply

namespace LocalProof

open Aeneas Aeneas.Std Result RustTime DispatchProof

variable {F : Moving} {W : Way} {g k : State} {l : Option image.HostPfcState}

@[agree] theorem host_host_roce_selective_data_arrival_follow {node : image.NodeDescriptor} {parent : event.Event} {packet : image.PacketDescriptor} {header : image.RoceDataHeader} {children : alloc.vec.Vec event.Event} {net} (A : Ahead W g k) (whole : g.local_node = none) (same' : g.image = net) :
    Follow (Steps fun a b x y => a = b ∧ ∃ g' k' r, x = (g', r) ∧ y = (k', r) ∧ Beside W net g' k') (scalar.host.TransitionState.host_roce_selective_data_arrival false g node parent packet header children) (scalar.host.TransitionState.host_roce_selective_data_arrival false k node parent packet header children) := by
  unfold scalar.host.TransitionState.host_roce_selective_data_arrival
  walk

@[agree] theorem host_selective_feedback_follow {node : image.NodeDescriptor} {parent : event.Event} {packet : image.PacketDescriptor} {children : alloc.vec.Vec event.Event} {net} (A : Ahead W g k) (whole : g.local_node = none) (same' : g.image = net) :
    Follow (Steps fun a b x y => a = b ∧ ∃ g' k' r, x = (g', r) ∧ y = (k', r) ∧ Beside W net g' k') (scalar.host.TransitionState.selective_feedback g node parent packet children) (scalar.host.TransitionState.selective_feedback k node parent packet children) := by
  unfold scalar.host.TransitionState.selective_feedback
  walk

@[agree] theorem host_host_roce_selective_feedback_arrival_follow {node : image.NodeDescriptor} {parent : event.Event} {packet : image.PacketDescriptor} {ce_echo : Bool} {children : alloc.vec.Vec event.Event} {net} (A : Ahead W g k) (whole : g.local_node = none) (same' : g.image = net) :
    Follow (Steps fun a b x y => a = b ∧ ∃ g' k' r, x = (g', r) ∧ y = (k', r) ∧ Beside W net g' k') (scalar.host.TransitionState.host_roce_selective_feedback_arrival false g node parent packet ce_echo children) (scalar.host.TransitionState.host_roce_selective_feedback_arrival false k node parent packet ce_echo children) := by
  unfold scalar.host.TransitionState.host_roce_selective_feedback_arrival
  walk

@[agree] theorem host_host_remote_arrival_maybe_selective_follow {node : image.NodeDescriptor} {parent : event.Event} {packet : image.PacketDescriptor} {children : alloc.vec.Vec event.Event} {net} (A : Ahead W g k) (whole : g.local_node = none) (same' : g.image = net) :
    Follow (Steps fun a b x y => a = b ∧ ∃ g' k' r, x = (g', r) ∧ y = (k', r) ∧ Beside W net g' k') (scalar.host.TransitionState.host_remote_arrival_maybe_selective false g node parent packet children) (scalar.host.TransitionState.host_remote_arrival_maybe_selective false k node parent packet children) := by
  unfold scalar.host.TransitionState.host_remote_arrival_maybe_selective
  walk

@[agree] theorem host_host_roce_data_arrival_follow {node : image.NodeDescriptor} {parent : event.Event} {packet : image.PacketDescriptor} {header : image.RoceDataHeader} {children : alloc.vec.Vec event.Event} {net} (A : Ahead W g k) (whole : g.local_node = none) (same' : g.image = net) :
    Follow (Steps fun a b x y => a = b ∧ ∃ g' k' r, x = (g', r) ∧ y = (k', r) ∧ Beside W net g' k') (scalar.host.TransitionState.host_roce_data_arrival g node parent packet header children) (scalar.host.TransitionState.host_roce_data_arrival k node parent packet header children) := by
  unfold scalar.host.TransitionState.host_roce_data_arrival
  walk

@[agree] theorem host_roce_feedback_follow {node : image.NodeDescriptor} {parent : event.Event} {packet : image.PacketDescriptor} {header : image.RoceAckHeader} {nack : Bool} {rows : scalar.host.RoceRows} {children : alloc.vec.Vec event.Event} {net} (A : Ahead W g k) (whole : g.local_node = none) (same' : g.image = net) :
    Follow (Steps fun a b x y => a = b ∧ ∃ g' k' r, x = (g', r) ∧ y = (k', r) ∧ Beside W net g' k') (scalar.host.TransitionState.roce_feedback g node parent packet header nack rows children) (scalar.host.TransitionState.roce_feedback k node parent packet header nack rows children) := by
  unfold scalar.host.TransitionState.roce_feedback
  walk

@[agree] theorem host_host_roce_feedback_arrival_follow {node : image.NodeDescriptor} {parent : event.Event} {packet : image.PacketDescriptor} {header : image.RoceAckHeader} {nack : Bool} {children : alloc.vec.Vec event.Event} {net} (A : Ahead W g k) (whole : g.local_node = none) (same' : g.image = net) :
    Follow (Steps fun a b x y => a = b ∧ ∃ g' k' r, x = (g', r) ∧ y = (k', r) ∧ Beside W net g' k') (scalar.host.TransitionState.host_roce_feedback_arrival g node parent packet header nack children) (scalar.host.TransitionState.host_roce_feedback_arrival k node parent packet header nack children) := by
  unfold scalar.host.TransitionState.host_roce_feedback_arrival
  walk

@[agree] theorem host_host_tcp_ack_arrival_follow {DCTCP : Bool} {node : image.NodeDescriptor} {parent : event.Event} {packet : image.PacketDescriptor} {header : image.TcpAckHeader} {children : alloc.vec.Vec event.Event} {net} (A : Ahead W g k) (whole : g.local_node = none) (same' : g.image = net) :
    Follow (Steps fun a b x y => a = b ∧ ∃ g' k' r, x = (g', r) ∧ y = (k', r) ∧ Beside W net g' k') (scalar.host.TransitionState.host_tcp_ack_arrival false DCTCP g node parent packet header children) (scalar.host.TransitionState.host_tcp_ack_arrival false DCTCP k node parent packet header children) := by
  unfold scalar.host.TransitionState.host_tcp_ack_arrival
  walk

end LocalProof
