import Proof.Local.AheadStage

namespace LocalProof

open Aeneas Aeneas.Std Result RustTime DispatchProof

variable {F : Moving} {W : Way} {g k : State} {l : Option image.HostPfcState}

@[agree] theorem host_constant_departure_follow {node : image.NodeDescriptor} {parent : event.Event} {packet : image.PacketDescriptor} {position : Std.Usize} {children : alloc.vec.Vec event.Event} {net} (A : Ahead W g k) (whole : g.local_node = none) (same' : g.image = net) :
    Follow (Steps fun a b x y => a = b ∧ ∃ g' k' r, x = (g', r) ∧ y = (k', r) ∧ Beside W net g' k') (scalar.host.TransitionState.constant_departure g node parent packet position children) (scalar.host.TransitionState.constant_departure k node parent packet position children) := by
  unfold scalar.host.TransitionState.constant_departure
  walk

@[agree] theorem host_host_completion_follow {node : image.NodeDescriptor} {slot : Std.Usize} {parent : event.Event} {net} (A : Ahead W g k) (whole : g.local_node = none) (same' : g.image = net) :
    Follow (Steps fun a b x y => a = b ∧ Beside W net x y) (scalar.host.TransitionState.host_completion g node slot parent) (scalar.host.TransitionState.host_completion k node slot parent) := by
  unfold scalar.host.TransitionState.host_completion
  walk

@[agree] theorem host_host_constant_arrival_follow {node : image.NodeDescriptor} {parent : event.Event} {packet : image.PacketDescriptor} {position : Std.Usize} {children : alloc.vec.Vec event.Event} {net} (A : Ahead W g k) (whole : g.local_node = none) (same' : g.image = net) :
    Follow (Steps fun a b x y => a = b ∧ ∃ g' k' r, x = (g', r) ∧ y = (k', r) ∧ Beside W net g' k') (scalar.host.TransitionState.host_constant_arrival false g node parent packet position children) (scalar.host.TransitionState.host_constant_arrival false k node parent packet position children) := by
  unfold scalar.host.TransitionState.host_constant_arrival
  walk

@[agree] theorem host_host_departure_follow {node : event.NodeId} {parent : event.Event} {net} (A : Ahead W g k) (whole : g.local_node = none) (same' : g.image = net) :
    Follow (Steps fun a b x y => a = b ∧ Beside W net x y) (scalar.host.TransitionState.host_departure false g node parent) (scalar.host.TransitionState.host_departure false k node parent) := by
  unfold scalar.host.TransitionState.host_departure
  walk

@[agree] theorem host_preloaded_departure_follow {node : image.NodeDescriptor} {parent : event.Event} {packet : image.PacketDescriptor} {children : alloc.vec.Vec event.Event} {net} (A : Ahead W g k) (whole : g.local_node = none) (same' : g.image = net) :
    Follow (Steps fun a b x y => a = b ∧ ∃ g' k' r, x = (g', r) ∧ y = (k', r) ∧ Beside W net g' k') (scalar.host.TransitionState.preloaded_departure g node parent packet children) (scalar.host.TransitionState.preloaded_departure k node parent packet children) := by
  unfold scalar.host.TransitionState.preloaded_departure
  walk

@[agree] theorem host_host_preloaded_packet_arrival_follow {node : image.NodeDescriptor} {parent : event.Event} {packet : image.PacketDescriptor} {children : alloc.vec.Vec event.Event} {net} (A : Ahead W g k) (whole : g.local_node = none) (same' : g.image = net) :
    Follow (Steps fun a b x y => a = b ∧ ∃ g' k' r, x = (g', r) ∧ y = (k', r) ∧ Beside W net g' k') (scalar.host.TransitionState.host_preloaded_packet_arrival false g node parent packet children) (scalar.host.TransitionState.host_preloaded_packet_arrival false k node parent packet children) := by
  unfold scalar.host.TransitionState.host_preloaded_packet_arrival
  walk

set_option maxHeartbeats 1600000 in
@[agree] theorem host_host_tcp_initial_send_follow {node : image.NodeDescriptor} {parent : event.Event} {packet : image.PacketDescriptor} {header : image.TcpDataHeader} {generator_index : Std.Usize} {children : alloc.vec.Vec event.Event} {net} (A : Ahead W g k) (whole : g.local_node = none) (same' : g.image = net) :
    Follow (Steps fun a b x y => a = b ∧ ∃ g' k' r, x = (g', r) ∧ y = (k', r) ∧ Beside W net g' k') (scalar.host.TransitionState.host_tcp_initial_send false g node parent packet header generator_index children) (scalar.host.TransitionState.host_tcp_initial_send false k node parent packet header generator_index children) := by
  unfold scalar.host.TransitionState.host_tcp_initial_send
  walk

set_option maxHeartbeats 1600000 in
@[agree] theorem host_host_packet_arrival_follow {node : image.NodeDescriptor} {parent : event.Event} {children : alloc.vec.Vec event.Event} {net} (A : Ahead W g k) (whole : g.local_node = none) (same' : g.image = net) :
    Follow (Steps fun a b x y => a = b ∧ ∃ g' k' r, x = (g', r) ∧ y = (k', r) ∧ Beside W net g' k') (scalar.host.TransitionState.host_packet_arrival false g node parent children) (scalar.host.TransitionState.host_packet_arrival false k node parent children) := by
  unfold scalar.host.TransitionState.host_packet_arrival
  walk

@[agree] theorem host_host_tx_complete_follow {node : image.NodeDescriptor} {parent : event.Event} {children : alloc.vec.Vec event.Event} {net} (A : Ahead W g k) (whole : g.local_node = none) (same' : g.image = net) :
    Follow (Steps fun a b x y => a = b ∧ ∃ g' k' r, x = (g', r) ∧ y = (k', r) ∧ Beside W net g' k') (scalar.host.TransitionState.host_tx_complete false g node parent children) (scalar.host.TransitionState.host_tx_complete false k node parent children) := by
  unfold scalar.host.TransitionState.host_tx_complete
  walk

end LocalProof
