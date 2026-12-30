import Proof.Local.RowsTimeout

/-! # Host replies with filtered SACK tables -/

namespace LocalProof.Rows

open Aeneas Aeneas.Std Result RustTime DispatchProof

variable {S : Bool} {R : Owed} {g k : State}

@[agree] theorem host_complete_pair {node : image.NodeDescriptor} {ack : image.PacketDescriptor} {ack_number : Std.U64} {origin_ns : Std.U64} {data_bytes : Std.U64} {causes : scalar.PendingCauses} (O : Owing R g k) :
    Follow (Steps fun a b x y => a = b ∧ Side R x y) (scalar.host.TransitionState.complete_pair g node ack ack_number origin_ns data_bytes causes) (scalar.host.TransitionState.complete_pair k node ack ack_number origin_ns data_bytes causes) := by
  unfold scalar.host.TransitionState.complete_pair
  walk

@[agree] theorem host_credit_return_arrival {node : image.NodeDescriptor} {parent : event.Event} {header : image.CreditReturnHeader} {children : alloc.vec.Vec event.Event} (O : Owing R g k) :
    Follow (Steps fun a b x y => a = b ∧ Side R x y) (scalar.host.TransitionState.host_credit_return_arrival g node parent header children) (scalar.host.TransitionState.host_credit_return_arrival k node parent header children) := by
  unfold scalar.host.TransitionState.host_credit_return_arrival
  walk

@[agree] theorem host_send_reply {node : image.NodeDescriptor} {parent : event.Event} {reply : image.PacketDescriptor} {echoed : Option Std.U32} {ready : Bool} {children : alloc.vec.Vec event.Event} (O : Owing R g k) :
    Follow (Steps fun a b x y => a = b ∧ Side R x y) (scalar.host.TransitionState.send_reply S g node parent reply echoed ready children) (scalar.host.TransitionState.send_reply S k node parent reply echoed ready children) := by
  unfold scalar.host.TransitionState.send_reply
  walk

@[agree] theorem host_notify_arrival {node : image.NodeDescriptor} {parent : event.Event} {packet : image.PacketDescriptor} {children : alloc.vec.Vec event.Event} (O : Owing R g k) :
    Follow (Steps fun a b x y => a = b ∧ Side R x y) (scalar.host.TransitionState.host_notify_arrival S g node parent packet children) (scalar.host.TransitionState.host_notify_arrival S k node parent packet children) := by
  unfold scalar.host.TransitionState.host_notify_arrival
  walk

@[agree] theorem host_pfc_remote_arrival {node : image.NodeDescriptor} {parent : event.Event} {header : image.PfcHeader} {children : alloc.vec.Vec event.Event} (O : Owing R g k) :
    Follow (Steps fun a b x y => a = b ∧ Side R x y) (scalar.host.TransitionState.host_pfc_remote_arrival g node parent header children) (scalar.host.TransitionState.host_pfc_remote_arrival k node parent header children) := by
  unfold scalar.host.TransitionState.host_pfc_remote_arrival
  walk

@[agree] theorem host_tcp_data_arrival {DCTCP : Bool} {node : image.NodeDescriptor} {parent : event.Event} {packet : image.PacketDescriptor} {header : image.TcpDataHeader} {children : alloc.vec.Vec event.Event} (O : Owing R g k) :
    Follow (Steps fun a b x y => a = b ∧ Side R x y) (scalar.host.TransitionState.host_tcp_data_arrival S DCTCP g node parent packet header children) (scalar.host.TransitionState.host_tcp_data_arrival S DCTCP k node parent packet header children) := by
  unfold scalar.host.TransitionState.host_tcp_data_arrival
  walk

end LocalProof.Rows
