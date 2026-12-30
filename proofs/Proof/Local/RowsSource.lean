import Proof.Local.RowsStage

/-! # Packet arrival at a source and transmission completion -/

namespace LocalProof.Rows

open Aeneas Aeneas.Std Result RustTime DispatchProof

variable {HPCC S : Bool} {R : Owed} {g k : State}

@[agree] theorem host_constant_departure {node : image.NodeDescriptor} {parent : event.Event} {packet : image.PacketDescriptor} {position : Std.Usize} {children : alloc.vec.Vec event.Event} (O : Owing R g k) :
    Follow (Steps fun a b x y => a = b ∧ Side R x y) (scalar.host.TransitionState.constant_departure g node parent packet position children) (scalar.host.TransitionState.constant_departure k node parent packet position children) := by
  unfold scalar.host.TransitionState.constant_departure
  walk

@[agree] theorem host_completion {node : image.NodeDescriptor} {slot : Std.Usize} {parent : event.Event} (O : Owing R g k) :
    Follow (Steps fun a b x y => a = b ∧ Owing R x y) (scalar.host.TransitionState.host_completion g node slot parent) (scalar.host.TransitionState.host_completion k node slot parent) := by
  unfold scalar.host.TransitionState.host_completion
  walk

@[agree] theorem host_constant_arrival {node : image.NodeDescriptor} {parent : event.Event} {packet : image.PacketDescriptor} {position : Std.Usize} {children : alloc.vec.Vec event.Event} (O : Owing R g k) :
    Follow (Steps fun a b x y => a = b ∧ Side R x y) (scalar.host.TransitionState.host_constant_arrival S g node parent packet position children) (scalar.host.TransitionState.host_constant_arrival S k node parent packet position children) := by
  unfold scalar.host.TransitionState.host_constant_arrival
  walk

@[agree] theorem host_departure {node : event.NodeId} {parent : event.Event} (O : Owing R g k) :
    Follow (Steps fun a b x y => a = b ∧ Owing R x y) (scalar.host.TransitionState.host_departure S g node parent) (scalar.host.TransitionState.host_departure S k node parent) := by
  unfold scalar.host.TransitionState.host_departure
  walk

@[agree] theorem host_preloaded_departure {node : image.NodeDescriptor} {parent : event.Event} {packet : image.PacketDescriptor} {children : alloc.vec.Vec event.Event} (O : Owing R g k) :
    Follow (Steps fun a b x y => a = b ∧ Side R x y) (scalar.host.TransitionState.preloaded_departure g node parent packet children) (scalar.host.TransitionState.preloaded_departure k node parent packet children) := by
  unfold scalar.host.TransitionState.preloaded_departure
  walk

@[agree] theorem host_preloaded_packet_arrival {node : image.NodeDescriptor} {parent : event.Event} {packet : image.PacketDescriptor} {children : alloc.vec.Vec event.Event} (O : Owing R g k) :
    Follow (Steps fun a b x y => a = b ∧ Side R x y) (scalar.host.TransitionState.host_preloaded_packet_arrival S g node parent packet children) (scalar.host.TransitionState.host_preloaded_packet_arrival S k node parent packet children) := by
  unfold scalar.host.TransitionState.host_preloaded_packet_arrival
  walk

@[agree] theorem host_tcp_initial_send {node : image.NodeDescriptor} {parent : event.Event} {packet : image.PacketDescriptor} {header : image.TcpDataHeader} {generator_index : Std.Usize} {children : alloc.vec.Vec event.Event} (O : Owing R g k) :
    Follow (Steps fun a b x y => a = b ∧ Side R x y) (scalar.host.TransitionState.host_tcp_initial_send S g node parent packet header generator_index children) (scalar.host.TransitionState.host_tcp_initial_send S k node parent packet header generator_index children) := by
  unfold scalar.host.TransitionState.host_tcp_initial_send
  walk

@[agree] theorem host_packet_arrival {node : image.NodeDescriptor} {parent : event.Event} {children : alloc.vec.Vec event.Event} (O : Owing R g k) :
    Follow (Steps fun a b x y => a = b ∧ Side R x y) (scalar.host.TransitionState.host_packet_arrival S g node parent children) (scalar.host.TransitionState.host_packet_arrival S k node parent children) := by
  unfold scalar.host.TransitionState.host_packet_arrival
  walk

@[agree] theorem host_tx_complete {node : image.NodeDescriptor} {parent : event.Event} {children : alloc.vec.Vec event.Event} (O : Owing R g k) :
    Follow (Steps fun a b x y => a = b ∧ Side R x y) (scalar.host.TransitionState.host_tx_complete S g node parent children) (scalar.host.TransitionState.host_tx_complete S k node parent children) := by
  unfold scalar.host.TransitionState.host_tx_complete
  walk

end LocalProof.Rows
