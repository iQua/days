import Proof.Local.RowsRead

/-! # Observation records are independent of live SACK replies -/

namespace LocalProof.Rows
open Aeneas Aeneas.Std Result RustTime DispatchProof

variable {R : Owed} {g k : State} {at' : event.NodeId} {p : Packet} {key : event.EventKey} {d : scalar.ArrivalDisposition}

local notation "sink" => scalar.TransitionState.Insts.Days_executorScalarRecordSink

@[agree] theorem completion (O : Owing R g k) :
    Follow (Steps fun a b x y => a = b ∧ Owing R x y) (scalar.TransitionState.observe_scheduler_completion g at' key p) (scalar.TransitionState.observe_scheduler_completion k at' key p) := by
  unfold scalar.TransitionState.observe_scheduler_completion
  walk

set_option maxHeartbeats 800000 in
@[agree] theorem enqueued (O : Owing R g k) :
    Follow (Steps fun a b x y => a = b ∧ Owing R x y) (scalar.TransitionState.observe_scheduler_enqueue g at' key p) (scalar.TransitionState.observe_scheduler_enqueue k at' key p) := by
  unfold scalar.TransitionState.observe_scheduler_enqueue
  walk

@[agree] theorem observe (O : Owing R g k) :
    Follow (Steps fun a b x y => a = b ∧ Owing R x y) (scalar.record.observe sink g p) (scalar.record.observe sink k p) := by
  unfold scalar.record.observe
  walk

@[agree] theorem sourced (O : Owing R g k) :
    Follow (Steps fun a b x y => a = b ∧ Owing R x y) (scalar.record.sourced sink g at' p) (scalar.record.sourced sink k at' p) := by
  unfold scalar.record.sourced
  walk

@[agree] theorem departed (O : Owing R g k) :
    Follow (Steps fun a b x y => a = b ∧ Owing R x y) (scalar.record.departed sink g at' p key) (scalar.record.departed sink k at' p key) := by
  unfold scalar.record.departed
  walk

@[agree] theorem departure (O : Owing R g k) :
    Follow (Steps fun a b x y => a = b ∧ Owing R x y) (scalar.record.departure sink g at' p key) (scalar.record.departure sink k at' p key) := by
  unfold scalar.record.departure
  walk

@[agree] theorem arrived (O : Owing R g k) :
    Follow (Steps fun a b x y => a = b ∧ Owing R x y) (scalar.record.arrived sink g at' p key d) (scalar.record.arrived sink k at' p key d) := by
  unfold scalar.record.arrived
  walk

@[agree] theorem arrival (O : Owing R g k) :
    Follow (Steps fun a b x y => a = b ∧ Owing R x y) (scalar.record.arrival sink g at' p key d) (scalar.record.arrival sink k at' p key d) := by
  unfold scalar.record.arrival
  walk

@[agree] theorem marked {q : event.PayloadId} (O : Owing R g k) :
    Follow (Steps fun a b x y => a = b ∧ Owing R x y) (scalar.record.marked sink g q p) (scalar.record.marked sink k q p) := by
  unfold scalar.record.marked
  walk

@[agree] theorem decided {parent : event.Event} {kept mark : Bool} (O : Owing R g k) :
    Follow (Steps fun a b x y => a = b ∧ Owing R x y) (scalar.record.decided sink g at' parent p kept mark) (scalar.record.decided sink k at' parent p kept mark) := by
  unfold scalar.record.decided
  walk

end LocalProof.Rows
