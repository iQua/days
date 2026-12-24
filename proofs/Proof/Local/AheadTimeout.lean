import Proof.Local.AheadPacing

namespace LocalProof

open Aeneas Aeneas.Std Result RustTime DispatchProof

variable {F : Moving} {W : Way} {g k : State} {l : Option image.HostPfcState}

@[agree] theorem host_timeout_unpark_follow {«class» : Std.U8} {position : Std.Usize} (f : Full F (linkRecords l)) :
    Follow (Calls fun x y => y = thinLink F x ∧ Full F (linkRecords x)) (scalar.host.timeout.unpark l «class» position) (scalar.host.timeout.unpark (thinLink F l) «class» position) := by
  unfold scalar.host.timeout.unpark
  walk

@[agree] theorem host_timeout_hpcc_expire_follow {node : image.NodeDescriptor} {parent : event.Event} {children : alloc.vec.Vec event.Event} {net} (A : Ahead W g k) (whole : g.local_node = none) (same' : g.image = net) :
    Follow (Steps fun a b x y => a = b ∧ ∃ g' k' r, x = (g', r) ∧ y = (k', r) ∧ Beside W net g' k') (scalar.host.timeout.TransitionState.hpcc_expire g node parent children) (scalar.host.timeout.TransitionState.hpcc_expire k node parent children) := by
  unfold scalar.host.timeout.TransitionState.hpcc_expire
  walk

@[agree] theorem host_timeout_host_hpcc_timeout_follow {node : image.NodeDescriptor} {parent : event.Event} {children : alloc.vec.Vec event.Event} {net} (A : Ahead W g k) (whole : g.local_node = none) (same' : g.image = net) :
    Follow (Steps fun a b x y => a = b ∧ ∃ g' k' r, x = (g', r) ∧ y = (k', r) ∧ Beside W net g' k') (scalar.host.timeout.TransitionState.host_hpcc_timeout g node parent children) (scalar.host.timeout.TransitionState.host_hpcc_timeout k node parent children) := by
  unfold scalar.host.timeout.TransitionState.host_hpcc_timeout
  walk

@[agree] theorem host_timeout_roce_expire_follow {node : image.NodeDescriptor} {parent : event.Event} {rows : scalar.host.RoceRows} {children : alloc.vec.Vec event.Event} {net} (A : Ahead W g k) (whole : g.local_node = none) (same' : g.image = net) :
    Follow (Steps fun a b x y => a = b ∧ ∃ g' k' r, x = (g', r) ∧ y = (k', r) ∧ Beside W net g' k') (scalar.host.timeout.TransitionState.roce_expire g node parent rows children) (scalar.host.timeout.TransitionState.roce_expire k node parent rows children) := by
  unfold scalar.host.timeout.TransitionState.roce_expire
  walk

@[agree] theorem host_timeout_host_roce_timeout_follow {node : image.NodeDescriptor} {parent : event.Event} {children : alloc.vec.Vec event.Event} {net} (A : Ahead W g k) (whole : g.local_node = none) (same' : g.image = net) :
    Follow (Steps fun a b x y => a = b ∧ ∃ g' k' r, x = (g', r) ∧ y = (k', r) ∧ Beside W net g' k') (scalar.host.timeout.TransitionState.host_roce_timeout g node parent children) (scalar.host.timeout.TransitionState.host_roce_timeout k node parent children) := by
  unfold scalar.host.timeout.TransitionState.host_roce_timeout
  walk

@[agree] theorem host_timeout_selective_expire_follow {node : image.NodeDescriptor} {parent : event.Event} {flow : event.FlowId} {rows : scalar.host.RoceRows} {children : alloc.vec.Vec event.Event} {net} (A : Ahead W g k) (whole : g.local_node = none) (same' : g.image = net) :
    Follow (Steps fun a b x y => a = b ∧ ∃ g' k' r, x = (g', r) ∧ y = (k', r) ∧ Beside W net g' k') (scalar.host.timeout.TransitionState.selective_expire g node parent flow rows children) (scalar.host.timeout.TransitionState.selective_expire k node parent flow rows children) := by
  unfold scalar.host.timeout.TransitionState.selective_expire
  walk

@[agree] theorem host_timeout_host_roce_selective_timeout_follow {node : image.NodeDescriptor} {parent : event.Event} {flow : event.FlowId} {children : alloc.vec.Vec event.Event} {net} (A : Ahead W g k) (whole : g.local_node = none) (same' : g.image = net) :
    Follow (Steps fun a b x y => a = b ∧ ∃ g' k' r, x = (g', r) ∧ y = (k', r) ∧ Beside W net g' k') (scalar.host.timeout.TransitionState.host_roce_selective_timeout g node parent flow children) (scalar.host.timeout.TransitionState.host_roce_selective_timeout k node parent flow children) := by
  unfold scalar.host.timeout.TransitionState.host_roce_selective_timeout
  walk

@[agree] theorem host_timeout_host_roce_timeout_dispatch_selective_follow {node : image.NodeDescriptor} {parent : event.Event} {children : alloc.vec.Vec event.Event} {net} (A : Ahead W g k) (whole : g.local_node = none) (same' : g.image = net) :
    Follow (Steps fun a b x y => a = b ∧ ∃ g' k' r, x = (g', r) ∧ y = (k', r) ∧ Beside W net g' k') (scalar.host.timeout.TransitionState.host_roce_timeout_dispatch_selective g node parent children) (scalar.host.timeout.TransitionState.host_roce_timeout_dispatch_selective k node parent children) := by
  unfold scalar.host.timeout.TransitionState.host_roce_timeout_dispatch_selective
  walk

@[agree] theorem host_timeout_host_tcp_timeout_follow {node : image.NodeDescriptor} {parent : event.Event} {children : alloc.vec.Vec event.Event} {net} (A : Ahead W g k) (whole : g.local_node = none) (same' : g.image = net) :
    Follow (Steps fun a b x y => a = b ∧ ∃ g' k' r, x = (g', r) ∧ y = (k', r) ∧ Beside W net g' k') (scalar.host.timeout.TransitionState.host_tcp_timeout false g node parent children) (scalar.host.timeout.TransitionState.host_tcp_timeout false k node parent children) := by
  unfold scalar.host.timeout.TransitionState.host_tcp_timeout
  walk

@[agree] theorem host_timeout_host_retransmission_timeout_follow {SELECTIVE : Bool} {node : image.NodeDescriptor} {parent : event.Event} {children : alloc.vec.Vec event.Event} {net} (A : Ahead W g k) (whole : g.local_node = none) (same' : g.image = net) :
    Follow (Steps fun a b x y => a = b ∧ ∃ g' k' r, x = (g', r) ∧ y = (k', r) ∧ Beside W net g' k') (scalar.host.timeout.TransitionState.host_retransmission_timeout true false SELECTIVE g node parent children) (scalar.host.timeout.TransitionState.host_retransmission_timeout true false SELECTIVE k node parent children) := by
  unfold scalar.host.timeout.TransitionState.host_retransmission_timeout
  walk

@[agree] theorem host_timeout_host_retransmission_timeout_selective_follow {node : image.NodeDescriptor} {parent : event.Event} {children : alloc.vec.Vec event.Event} {net} (A : Ahead W g k) (whole : g.local_node = none) (same' : g.image = net) :
    Follow (Steps fun a b x y => a = b ∧ ∃ g' k' r, x = (g', r) ∧ y = (k', r) ∧ Beside W net g' k') (scalar.host.timeout.TransitionState.host_retransmission_timeout_selective false g node parent children) (scalar.host.timeout.TransitionState.host_retransmission_timeout_selective false k node parent children) := by
  unfold scalar.host.timeout.TransitionState.host_retransmission_timeout_selective
  walk

@[agree] theorem host_timeout_dispatch_host_retransmission_timeout_follow {node : image.NodeDescriptor} {parent : event.Event} {children : alloc.vec.Vec event.Event} {net} (A : Ahead W g k) (whole : g.local_node = none) (same' : g.image = net) :
    Follow (Steps fun a b x y => a = b ∧ ∃ g' k' r, x = (g', r) ∧ y = (k', r) ∧ Beside W net g' k') (scalar.host.timeout.TransitionState.dispatch_host_retransmission_timeout true false g node parent children) (scalar.host.timeout.TransitionState.dispatch_host_retransmission_timeout true false k node parent children) := by
  unfold scalar.host.timeout.TransitionState.dispatch_host_retransmission_timeout
  walk

end LocalProof
