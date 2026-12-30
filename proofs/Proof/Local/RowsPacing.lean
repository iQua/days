import Proof.Local.RowsCard

/-! # Stage and pacing timer dispatch -/

namespace LocalProof.Rows

open Aeneas Aeneas.Std Result RustTime DispatchProof

variable {S : Bool} {R : Owed} {g k : State}

@[agree] theorem host_activate_causes {node : image.NodeDescriptor} {parent : event.Event} {causes : scalar.PendingCauses} {children : alloc.vec.Vec event.Event} (O : Owing R g k) :
    Follow (Steps fun a b x y => a = b ∧ Side R x y) (scalar.host.TransitionState.activate_causes S g node parent causes children) (scalar.host.TransitionState.activate_causes S k node parent causes children) := by
  unfold scalar.host.TransitionState.activate_causes
  walk

@[agree] theorem host_finish_compute {node : image.NodeDescriptor} {parent : event.Event} {flow : event.FlowId} {causes : scalar.PendingCauses} (O : Owing R g k) :
    Follow (Steps fun a b x y => a = b ∧ Side R x y) (scalar.host.TransitionState.finish_compute g node parent flow causes) (scalar.host.TransitionState.finish_compute k node parent flow causes) := by
  unfold scalar.host.TransitionState.finish_compute
  walk

@[agree] theorem host_compute_timer {node : image.NodeDescriptor} {parent : event.Event} {flow : event.FlowId} {children : alloc.vec.Vec event.Event} (O : Owing R g k) :
    Follow (Steps fun a b x y => a = b ∧ Side R x y) (scalar.host.TransitionState.host_compute_timer S g node parent flow children) (scalar.host.TransitionState.host_compute_timer S k node parent flow children) := by
  unfold scalar.host.TransitionState.host_compute_timer
  walk

@[agree] theorem host_finish_notify {node : image.NodeDescriptor} {parent : event.Event} {flow : event.FlowId} {causes : scalar.PendingCauses} (O : Owing R g k) :
    Follow (Steps fun a b x y => a = b ∧ Side R x y) (scalar.host.TransitionState.finish_notify g node parent flow causes) (scalar.host.TransitionState.finish_notify k node parent flow causes) := by
  unfold scalar.host.TransitionState.finish_notify
  walk

@[agree] theorem host_notify_timer {node : image.NodeDescriptor} {parent : event.Event} {flow : event.FlowId} {children : alloc.vec.Vec event.Event} (O : Owing R g k) :
    Follow (Steps fun a b x y => a = b ∧ Side R x y) (scalar.host.TransitionState.host_notify_timer S g node parent flow children) (scalar.host.TransitionState.host_notify_timer S k node parent flow children) := by
  unfold scalar.host.TransitionState.host_notify_timer
  walk

@[agree] theorem host_dispatch_host_pacing_timer {node : image.NodeDescriptor} {parent : event.Event} {children : alloc.vec.Vec event.Event} (O : Owing R g k) :
    Follow (Steps fun a b x y => a = b ∧ Side R x y) (scalar.host.TransitionState.dispatch_host_pacing_timer S g node parent children) (scalar.host.TransitionState.dispatch_host_pacing_timer S k node parent children) := by
  unfold scalar.host.TransitionState.dispatch_host_pacing_timer
  walk

end LocalProof.Rows
