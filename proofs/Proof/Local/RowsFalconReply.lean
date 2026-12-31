import Proof.Local.RowsSwiftHost
import Proof.Local.RowsFalconHost

/-! # Reading a Falcon reply at its sender with other rows still on the way -/

namespace LocalProof.Rows

open Aeneas Aeneas.Std Result RustTime DispatchProof
open scalar.host.falcon.TransitionState

variable {S : Bool} {R : Owed} {g k : State} {n : Node} {parent : event.Event}
  {p : Packet} {children : alloc.vec.Vec event.Event}

@[agree] theorem plb_result {flow event} (O : Owing R g k) :
    Follow (Steps fun a b x y => a = b ∧ Owing R x y)
      (scalar.TransitionState.plb_ack g flow event) (scalar.TransitionState.plb_ack k flow event) := by
  unfold scalar.TransitionState.plb_ack
  walk

@[agree] theorem replied {reply} (O : Owing R g k) :
    Follow (Steps fun a b x y => a = b ∧ Side R x y)
      (falcon_replied S g n parent p reply children) (falcon_replied S k n parent p reply children) := by
  unfold falcon_replied
  walk

set_option maxHeartbeats 800000 in
@[agree] theorem reply_arrival {reply} (O : Owing R g k) (own : R.at n p.id.val = none) :
    Follow (Steps fun a b x y => a = b ∧ Side R x y)
      (host_falcon_reply S g n parent p reply children) (host_falcon_reply S k n parent p reply children) := by
  unfold host_falcon_reply
  walk

end LocalProof.Rows
