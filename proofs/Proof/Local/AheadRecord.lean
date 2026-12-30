import Proof.Local.Sending

/-! # The records of a run, with and without the telemetry that is on its way

What the engines record of packets does not depend on the tables of telemetry. -/

namespace LocalProof

open Aeneas Aeneas.Std Result RustTime DispatchProof

variable {W : Way} {g k : State} {net : image.SimulationImage} {at' : event.NodeId} {p : Packet} {key : event.EventKey} {d : scalar.ArrivalDisposition}

local notation "sink" => scalar.TransitionState.Insts.Days_executorScalarRecordSink

@[agree] theorem completion_follow (A : Ahead W g k) (whole : g.local_node = none) (same' : g.image = net) :
    Follow (Steps fun a b x y => a = b ∧ Beside W net x y) (scalar.TransitionState.observe_scheduler_completion g at' key p) (scalar.TransitionState.observe_scheduler_completion k at' key p) := by
  unfold scalar.TransitionState.observe_scheduler_completion
  walk

set_option maxHeartbeats 800000 in
@[agree] theorem enqueued_follow (A : Ahead W g k) (whole : g.local_node = none) (same' : g.image = net) :
    Follow (Steps fun a b x y => a = b ∧ Beside W net x y) (scalar.TransitionState.observe_scheduler_enqueue g at' key p) (scalar.TransitionState.observe_scheduler_enqueue k at' key p) := by
  unfold scalar.TransitionState.observe_scheduler_enqueue
  walk

@[agree] theorem observe_follow (A : Ahead W g k) (whole : g.local_node = none) (same' : g.image = net) :
    Follow (Steps fun a b x y => a = b ∧ Beside W net x y) (scalar.record.observe sink g p) (scalar.record.observe sink k p) := by
  unfold scalar.record.observe
  walk

@[agree] theorem sourced_follow (A : Ahead W g k) (whole : g.local_node = none) (same' : g.image = net) :
    Follow (Steps fun a b x y => a = b ∧ Beside W net x y) (scalar.record.sourced sink g at' p) (scalar.record.sourced sink k at' p) := by
  unfold scalar.record.sourced
  walk

@[agree] theorem departed_follow (A : Ahead W g k) (whole : g.local_node = none) (same' : g.image = net) :
    Follow (Steps fun a b x y => a = b ∧ Beside W net x y) (scalar.record.departed sink g at' p key) (scalar.record.departed sink k at' p key) := by
  unfold scalar.record.departed
  walk

@[agree] theorem departure_follow (A : Ahead W g k) (whole : g.local_node = none) (same' : g.image = net) :
    Follow (Steps fun a b x y => a = b ∧ Beside W net x y) (scalar.record.departure sink g at' p key) (scalar.record.departure sink k at' p key) := by
  unfold scalar.record.departure
  walk

@[agree] theorem arrived_follow (A : Ahead W g k) (whole : g.local_node = none) (same' : g.image = net) :
    Follow (Steps fun a b x y => a = b ∧ Beside W net x y) (scalar.record.arrived sink g at' p key d) (scalar.record.arrived sink k at' p key d) := by
  unfold scalar.record.arrived
  walk

@[agree] theorem arrival_follow (A : Ahead W g k) (whole : g.local_node = none) (same' : g.image = net) :
    Follow (Steps fun a b x y => a = b ∧ Beside W net x y) (scalar.record.arrival sink g at' p key d) (scalar.record.arrival sink k at' p key d) := by
  unfold scalar.record.arrival
  walk

@[agree] theorem marked_follow {q : event.PayloadId} (A : Ahead W g k) (whole : g.local_node = none) (same' : g.image = net) :
    Follow (Steps fun a b x y => a = b ∧ Beside W net x y) (scalar.record.marked sink g q p) (scalar.record.marked sink k q p) := by
  unfold scalar.record.marked
  walk

@[agree] theorem decided_follow {parent : event.Event} {kept mark : Bool} (A : Ahead W g k) (whole : g.local_node = none) (same' : g.image = net) :
    Follow (Steps fun a b x y => a = b ∧ Beside W net x y) (scalar.record.decided sink g at' parent p kept mark) (scalar.record.decided sink k at' parent p kept mark) := by
  unfold scalar.record.decided
  walk

end LocalProof
