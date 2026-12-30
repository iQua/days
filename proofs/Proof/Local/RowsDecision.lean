import Proof.Local.RowsQueue

/-! # Switch admission for ordinary, credit and trimming ports -/

namespace LocalProof.Rows
open Aeneas Aeneas.Std Result RustTime DispatchProof
open scalar.switch.TransitionState
open DispatchProof.SwitchArm (optionsOf)

variable {HPCC S T : Bool} {R : Owed} {g k : State} {n : Node} {p : Packet}
  {parent : event.Event} {children : alloc.vec.Vec event.Event} {i c : Usize}

set_option maxHeartbeats 1200000 in
@[agree] theorem decision (O : Owing R g k) :
    Follow (Steps fun a b x y => a = b ∧ Owing R x y)
      (decide_arrival HPCC S T g n parent p i c) (decide_arrival HPCC S T k n parent p i c) := by
  unfold decide_arrival
  walk
  all_goals
    rename ∀ a : Option image.PfcQueueState, optionsOf _ = _ => returned
    exact (returned _).trans (by assumption)

@[agree] theorem record_decision {admission node} (O : Owing R g k) :
    Follow (Steps fun a b x y => a = b ∧ Owing R x y)
      (record_admission T g node parent p admission) (record_admission T k node parent p admission) := by
  unfold record_admission
  walk

set_option maxHeartbeats 1400000 in
@[agree] theorem credit_arrival (O : Owing R g k) (own : R.port i.val p.id.val = none) :
    Follow (Steps fun a b x y => a = b ∧ Side R x y)
      (switch_credit_remote_arrival HPCC S g n parent p i c children)
      (switch_credit_remote_arrival HPCC S k n parent p i c children) := by
  unfold switch_credit_remote_arrival
  walk

end LocalProof.Rows
