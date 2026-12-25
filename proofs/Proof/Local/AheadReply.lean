import Proof.Local.AheadStage

namespace LocalProof

open Aeneas Aeneas.Std Result RustTime DispatchProof

variable {F : Moving} {W : Way} {g k : State} {l : Option image.HostPfcState}

@[agree] theorem host_complete_pair_follow {node : image.NodeDescriptor} {ack : image.PacketDescriptor} {ack_number : Std.U64} {origin_ns : Std.U64} {data_bytes : Std.U64} {causes : scalar.PendingCauses} {net} (A : Ahead W g k) (whole : g.local_node = none) (same' : g.image = net) :
    Follow (Steps fun a b x y => a = b ∧ ∃ g' k' r, x = (g', r) ∧ y = (k', r) ∧ Beside W net g' k') (scalar.host.TransitionState.complete_pair g node ack ack_number origin_ns data_bytes causes) (scalar.host.TransitionState.complete_pair k node ack ack_number origin_ns data_bytes causes) := by
  unfold scalar.host.TransitionState.complete_pair
  walk

@[agree] theorem host_host_credit_return_arrival_follow {node : image.NodeDescriptor} {parent : event.Event} {header : image.CreditReturnHeader} {children : alloc.vec.Vec event.Event} {net} (A : Ahead W g k) (whole : g.local_node = none) (same' : g.image = net) :
    Follow (Steps fun a b x y => a = b ∧ ∃ g' k' r, x = (g', r) ∧ y = (k', r) ∧ Beside W net g' k') (scalar.host.TransitionState.host_credit_return_arrival g node parent header children) (scalar.host.TransitionState.host_credit_return_arrival k node parent header children) := by
  unfold scalar.host.TransitionState.host_credit_return_arrival
  walk

@[agree] theorem host_host_dcqcn_cnp_arrival_follow {node : image.NodeDescriptor} {parent : event.Event} {packet : image.PacketDescriptor} {net} (A : Ahead W g k) (whole : g.local_node = none) (same' : g.image = net) :
    Follow (Steps fun a b x y => a = b ∧ Beside W net x y) (scalar.host.TransitionState.host_dcqcn_cnp_arrival false g node parent packet) (scalar.host.TransitionState.host_dcqcn_cnp_arrival false k node parent packet) := by
  unfold scalar.host.TransitionState.host_dcqcn_cnp_arrival
  walk

@[agree] theorem host_send_reply_follow {node : image.NodeDescriptor} {parent : event.Event} {reply : image.PacketDescriptor} {echoed : Option Std.U32} {ready : Bool} {children : alloc.vec.Vec event.Event} {net} (A : Ahead W g k) (whole : g.local_node = none) (same' : g.image = net) :
    Follow (Steps fun a b x y => a = b ∧ ∃ g' k' r, x = (g', r) ∧ y = (k', r) ∧ Beside W net g' k') (scalar.host.TransitionState.send_reply false g node parent reply echoed ready children) (scalar.host.TransitionState.send_reply false k node parent reply echoed ready children) := by
  unfold scalar.host.TransitionState.send_reply
  walk

@[agree] theorem host_host_dcqcn_data_arrival_follow {node : image.NodeDescriptor} {parent : event.Event} {packet : image.PacketDescriptor} {position : Std.Usize} {children : alloc.vec.Vec event.Event} {net} (A : Ahead W g k) (whole : g.local_node = none) (same' : g.image = net) :
    Follow (Steps fun a b x y => a = b ∧ ∃ g' k' r, x = (g', r) ∧ y = (k', r) ∧ Beside W net g' k') (scalar.host.TransitionState.host_dcqcn_data_arrival false g node parent packet position children) (scalar.host.TransitionState.host_dcqcn_data_arrival false k node parent packet position children) := by
  unfold scalar.host.TransitionState.host_dcqcn_data_arrival
  walk

@[agree] theorem host_host_notify_arrival_follow {node : image.NodeDescriptor} {parent : event.Event} {packet : image.PacketDescriptor} {children : alloc.vec.Vec event.Event} {net} (A : Ahead W g k) (whole : g.local_node = none) (same' : g.image = net) :
    Follow (Steps fun a b x y => a = b ∧ ∃ g' k' r, x = (g', r) ∧ y = (k', r) ∧ Beside W net g' k') (scalar.host.TransitionState.host_notify_arrival false g node parent packet children) (scalar.host.TransitionState.host_notify_arrival false k node parent packet children) := by
  unfold scalar.host.TransitionState.host_notify_arrival
  walk

@[agree] theorem host_host_pfc_remote_arrival_follow {node : image.NodeDescriptor} {parent : event.Event} {header : image.PfcHeader} {children : alloc.vec.Vec event.Event} {net} (A : Ahead W g k) (whole : g.local_node = none) (same' : g.image = net) :
    Follow (Steps fun a b x y => a = b ∧ ∃ g' k' r, x = (g', r) ∧ y = (k', r) ∧ Beside W net g' k') (scalar.host.TransitionState.host_pfc_remote_arrival g node parent header children) (scalar.host.TransitionState.host_pfc_remote_arrival k node parent header children) := by
  unfold scalar.host.TransitionState.host_pfc_remote_arrival
  walk

@[agree] theorem host_host_tcp_data_arrival_follow {DCTCP : Bool} {node : image.NodeDescriptor} {parent : event.Event} {packet : image.PacketDescriptor} {header : image.TcpDataHeader} {children : alloc.vec.Vec event.Event} {net} (A : Ahead W g k) (whole : g.local_node = none) (same' : g.image = net) :
    Follow (Steps fun a b x y => a = b ∧ ∃ g' k' r, x = (g', r) ∧ y = (k', r) ∧ Beside W net g' k') (scalar.host.TransitionState.host_tcp_data_arrival false DCTCP g node parent packet header children) (scalar.host.TransitionState.host_tcp_data_arrival false DCTCP k node parent packet header children) := by
  unfold scalar.host.TransitionState.host_tcp_data_arrival
  walk

end LocalProof
