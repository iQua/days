import Proof.Local.AheadStage

namespace LocalProof

open Aeneas Aeneas.Std Result RustTime DispatchProof

variable {F : Moving} {W : Way} {g k : State} {l : Option image.HostPfcState}

@[agree] theorem host_activate_causes_follow {node : image.NodeDescriptor} {parent : event.Event} {causes : scalar.PendingCauses} {children : alloc.vec.Vec event.Event} {net} (A : Ahead W g k) (whole : g.local_node = none) (same' : g.image = net) :
    Follow (Steps fun a b x y => a = b ∧ ∃ g' k' r, x = (g', r) ∧ y = (k', r) ∧ Beside W net g' k') (scalar.host.TransitionState.activate_causes false g node parent causes children) (scalar.host.TransitionState.activate_causes false k node parent causes children) := by
  unfold scalar.host.TransitionState.activate_causes
  walk

@[agree] theorem host_dcqcn_tick_follow {node : image.NodeDescriptor} {parent : event.Event} {packet : image.PacketDescriptor} {position : Std.Usize} {record : Option dcqcn.DcqcnTransitionRecord} {children : alloc.vec.Vec event.Event} {net} (A : Ahead W g k) (whole : g.local_node = none) (same' : g.image = net) :
    Follow (Steps fun a b x y => a = b ∧ ∃ g' k' r, x = (g', r) ∧ y = (k', r) ∧ Beside W net g' k') (scalar.host.TransitionState.dcqcn_tick g node parent packet position record children) (scalar.host.TransitionState.dcqcn_tick k node parent packet position record children) := by
  unfold scalar.host.TransitionState.dcqcn_tick
  walk

@[agree] theorem host_finish_compute_follow {node : image.NodeDescriptor} {parent : event.Event} {flow : event.FlowId} {causes : scalar.PendingCauses} {net} (A : Ahead W g k) (whole : g.local_node = none) (same' : g.image = net) :
    Follow (Steps fun a b x y => a = b ∧ ∃ g' k' r, x = (g', r) ∧ y = (k', r) ∧ Beside W net g' k') (scalar.host.TransitionState.finish_compute g node parent flow causes) (scalar.host.TransitionState.finish_compute k node parent flow causes) := by
  unfold scalar.host.TransitionState.finish_compute
  walk

@[agree] theorem host_host_compute_timer_follow {node : image.NodeDescriptor} {parent : event.Event} {flow : event.FlowId} {children : alloc.vec.Vec event.Event} {net} (A : Ahead W g k) (whole : g.local_node = none) (same' : g.image = net) :
    Follow (Steps fun a b x y => a = b ∧ ∃ g' k' r, x = (g', r) ∧ y = (k', r) ∧ Beside W net g' k') (scalar.host.TransitionState.host_compute_timer false g node parent flow children) (scalar.host.TransitionState.host_compute_timer false k node parent flow children) := by
  unfold scalar.host.TransitionState.host_compute_timer
  walk

@[agree] theorem host_host_dcqcn_pacing_timer_follow {node : image.NodeDescriptor} {parent : event.Event} {packet : image.PacketDescriptor} {position : Std.Usize} {children : alloc.vec.Vec event.Event} {net} (A : Ahead W g k) (whole : g.local_node = none) (same' : g.image = net) :
    Follow (Steps fun a b x y => a = b ∧ ∃ g' k' r, x = (g', r) ∧ y = (k', r) ∧ Beside W net g' k') (scalar.host.TransitionState.host_dcqcn_pacing_timer false g node parent packet position children) (scalar.host.TransitionState.host_dcqcn_pacing_timer false k node parent packet position children) := by
  unfold scalar.host.TransitionState.host_dcqcn_pacing_timer
  walk

@[agree] theorem host_finish_notify_follow {node : image.NodeDescriptor} {parent : event.Event} {flow : event.FlowId} {causes : scalar.PendingCauses} {net} (A : Ahead W g k) (whole : g.local_node = none) (same' : g.image = net) :
    Follow (Steps fun a b x y => a = b ∧ ∃ g' k' r, x = (g', r) ∧ y = (k', r) ∧ Beside W net g' k') (scalar.host.TransitionState.finish_notify g node parent flow causes) (scalar.host.TransitionState.finish_notify k node parent flow causes) := by
  unfold scalar.host.TransitionState.finish_notify
  walk

@[agree] theorem host_host_notify_timer_follow {node : image.NodeDescriptor} {parent : event.Event} {flow : event.FlowId} {children : alloc.vec.Vec event.Event} {net} (A : Ahead W g k) (whole : g.local_node = none) (same' : g.image = net) :
    Follow (Steps fun a b x y => a = b ∧ ∃ g' k' r, x = (g', r) ∧ y = (k', r) ∧ Beside W net g' k') (scalar.host.TransitionState.host_notify_timer false g node parent flow children) (scalar.host.TransitionState.host_notify_timer false k node parent flow children) := by
  unfold scalar.host.TransitionState.host_notify_timer
  walk

@[agree] theorem host_rate_tick_follow {node : image.NodeDescriptor} {parent : event.Event} {packet : image.PacketDescriptor} {position : Std.Usize} {children : alloc.vec.Vec event.Event} {net} (A : Ahead W g k) (whole : g.local_node = none) (same' : g.image = net) :
    Follow (Steps fun a b x y => a = b ∧ ∃ g' k' r, x = (g', r) ∧ y = (k', r) ∧ Beside W net g' k') (scalar.host.TransitionState.rate_tick g node parent packet position children) (scalar.host.TransitionState.rate_tick k node parent packet position children) := by
  unfold scalar.host.TransitionState.rate_tick
  walk

@[agree] theorem host_host_rate_pacing_timer_follow {node : image.NodeDescriptor} {parent : event.Event} {packet : image.PacketDescriptor} {position : Std.Usize} {children : alloc.vec.Vec event.Event} {net} (A : Ahead W g k) (whole : g.local_node = none) (same' : g.image = net) :
    Follow (Steps fun a b x y => a = b ∧ ∃ g' k' r, x = (g', r) ∧ y = (k', r) ∧ Beside W net g' k') (scalar.host.TransitionState.host_rate_pacing_timer false g node parent packet position children) (scalar.host.TransitionState.host_rate_pacing_timer false k node parent packet position children) := by
  unfold scalar.host.TransitionState.host_rate_pacing_timer
  walk

@[agree] theorem host_dispatch_host_pacing_timer_follow {node : image.NodeDescriptor} {parent : event.Event} {children : alloc.vec.Vec event.Event} {net} (A : Ahead W g k) (whole : g.local_node = none) (same' : g.image = net) :
    Follow (Steps fun a b x y => a = b ∧ ∃ g' k' r, x = (g', r) ∧ y = (k', r) ∧ Beside W net g' k') (scalar.host.TransitionState.dispatch_host_pacing_timer false g node parent children) (scalar.host.TransitionState.dispatch_host_pacing_timer false k node parent children) := by
  unfold scalar.host.TransitionState.dispatch_host_pacing_timer
  walk

end LocalProof
