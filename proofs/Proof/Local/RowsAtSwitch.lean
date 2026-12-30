import Proof.Local.RowsDecision

/-! # Remote arrival at a switch with visible SACK feedback -/

namespace LocalProof.Rows
open Aeneas Aeneas.Std Result RustTime DispatchProof
open scalar.switch.TransitionState
open StoreProof (StoreInv payloadOf)

variable {HPCC S T : Bool} {R : Owed} {g k : State} {n : Node} {p : Packet}
  {parent : event.Event} {children : alloc.vec.Vec event.Event}

set_option maxHeartbeats 800000 in
@[agree] theorem queued_arrival_rows (O : Owing R g k) (own : R.port (home n).val p.id.val = none) :
    Follow (Steps fun a b x y => a = b ∧ Side R x y)
      (queued_arrival HPCC S T g n parent p children) (queued_arrival HPCC S T k n parent p children) := by
  unfold queued_arrival
  walk

set_option maxHeartbeats 800000 in
@[agree] theorem switch_arrival (O : Owing R g k) (store : StoreInv payloadOf g.packets)
    (own : R.port (home n).val parent.payload.val = none) :
    Follow (Steps fun a b x y => a = b ∧ Side R x y)
      (switch_remote_arrival HPCC S T g n parent children) (switch_remote_arrival HPCC S T k n parent children) := by
  unfold switch_remote_arrival
  walk <;> exact (congrArg _ (congrArg UScalar.val ‹_ = parent.payload›)).trans own

end LocalProof.Rows
