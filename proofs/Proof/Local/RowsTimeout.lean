import Proof.Local.RowsPacing

/-! # Host timeouts for every choice of transport flags -/

namespace LocalProof.Rows

open Aeneas Aeneas.Std Result RustTime DispatchProof

variable {HPCC S : Bool} {R : Owed} {g k : State}

@[agree] theorem hpcc_expire {node : image.NodeDescriptor} {parent : event.Event} {children : alloc.vec.Vec event.Event} (O : Owing R g k) :
    Follow (Steps fun a b x y => a = b ∧ Side R x y) (scalar.host.timeout.TransitionState.hpcc_expire g node parent children) (scalar.host.timeout.TransitionState.hpcc_expire k node parent children) := by
  unfold scalar.host.timeout.TransitionState.hpcc_expire
  walk

@[agree] theorem host_hpcc_timeout {node : image.NodeDescriptor} {parent : event.Event} {children : alloc.vec.Vec event.Event} (O : Owing R g k) :
    Follow (Steps fun a b x y => a = b ∧ Side R x y) (scalar.host.timeout.TransitionState.host_hpcc_timeout g node parent children) (scalar.host.timeout.TransitionState.host_hpcc_timeout k node parent children) := by
  unfold scalar.host.timeout.TransitionState.host_hpcc_timeout
  walk

@[agree] theorem roce_expire {node : image.NodeDescriptor} {parent : event.Event} {rows : scalar.host.RoceRows} {children : alloc.vec.Vec event.Event} (O : Owing R g k) :
    Follow (Steps fun a b x y => a = b ∧ Side R x y) (scalar.host.timeout.TransitionState.roce_expire g node parent rows children) (scalar.host.timeout.TransitionState.roce_expire k node parent rows children) := by
  unfold scalar.host.timeout.TransitionState.roce_expire
  walk

@[agree] theorem host_roce_timeout {node : image.NodeDescriptor} {parent : event.Event} {children : alloc.vec.Vec event.Event} (O : Owing R g k) :
    Follow (Steps fun a b x y => a = b ∧ Side R x y) (scalar.host.timeout.TransitionState.host_roce_timeout g node parent children) (scalar.host.timeout.TransitionState.host_roce_timeout k node parent children) := by
  unfold scalar.host.timeout.TransitionState.host_roce_timeout
  walk

@[agree] theorem selective_expire {node : image.NodeDescriptor} {parent : event.Event} {flow : event.FlowId} {rows : scalar.host.RoceRows} {children : alloc.vec.Vec event.Event} (O : Owing R g k) :
    Follow (Steps fun a b x y => a = b ∧ Side R x y) (scalar.host.timeout.TransitionState.selective_expire g node parent flow rows children) (scalar.host.timeout.TransitionState.selective_expire k node parent flow rows children) := by
  unfold scalar.host.timeout.TransitionState.selective_expire
  walk

@[agree] theorem host_roce_selective_timeout {node : image.NodeDescriptor} {parent : event.Event} {flow : event.FlowId} {children : alloc.vec.Vec event.Event} (O : Owing R g k) :
    Follow (Steps fun a b x y => a = b ∧ Side R x y) (scalar.host.timeout.TransitionState.host_roce_selective_timeout g node parent flow children) (scalar.host.timeout.TransitionState.host_roce_selective_timeout k node parent flow children) := by
  unfold scalar.host.timeout.TransitionState.host_roce_selective_timeout
  walk

@[agree] theorem host_roce_timeout_dispatch_selective {node : image.NodeDescriptor} {parent : event.Event} {children : alloc.vec.Vec event.Event} (O : Owing R g k) :
    Follow (Steps fun a b x y => a = b ∧ Side R x y) (scalar.host.timeout.TransitionState.host_roce_timeout_dispatch_selective g node parent children) (scalar.host.timeout.TransitionState.host_roce_timeout_dispatch_selective k node parent children) := by
  unfold scalar.host.timeout.TransitionState.host_roce_timeout_dispatch_selective
  walk

@[agree] theorem host_tcp_timeout {node : image.NodeDescriptor} {parent : event.Event} {children : alloc.vec.Vec event.Event} (O : Owing R g k) :
    Follow (Steps fun a b x y => a = b ∧ Side R x y) (scalar.host.timeout.TransitionState.host_tcp_timeout S g node parent children) (scalar.host.timeout.TransitionState.host_tcp_timeout S k node parent children) := by
  unfold scalar.host.timeout.TransitionState.host_tcp_timeout
  walk

@[agree] theorem host_retransmission_timeout {SELECTIVE : Bool} {node : image.NodeDescriptor} {parent : event.Event} {children : alloc.vec.Vec event.Event} (O : Owing R g k) :
    Follow (Steps fun a b x y => a = b ∧ Side R x y) (scalar.host.timeout.TransitionState.host_retransmission_timeout HPCC S SELECTIVE g node parent children) (scalar.host.timeout.TransitionState.host_retransmission_timeout HPCC S SELECTIVE k node parent children) := by
  unfold scalar.host.timeout.TransitionState.host_retransmission_timeout
  walk

@[agree] theorem host_retransmission_timeout_selective {node : image.NodeDescriptor} {parent : event.Event} {children : alloc.vec.Vec event.Event} (O : Owing R g k) :
    Follow (Steps fun a b x y => a = b ∧ Side R x y) (scalar.host.timeout.TransitionState.host_retransmission_timeout_selective S g node parent children) (scalar.host.timeout.TransitionState.host_retransmission_timeout_selective S k node parent children) := by
  unfold scalar.host.timeout.TransitionState.host_retransmission_timeout_selective
  walk

@[agree] theorem dispatch_host_retransmission_timeout {node : image.NodeDescriptor} {parent : event.Event} {children : alloc.vec.Vec event.Event} (O : Owing R g k) :
    Follow (Steps fun a b x y => a = b ∧ Side R x y) (scalar.host.timeout.TransitionState.dispatch_host_retransmission_timeout HPCC S g node parent children) (scalar.host.timeout.TransitionState.dispatch_host_retransmission_timeout HPCC S k node parent children) := by
  unfold scalar.host.timeout.TransitionState.dispatch_host_retransmission_timeout
  walk

end LocalProof.Rows
