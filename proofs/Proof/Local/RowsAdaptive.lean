import Proof.Local.RowsSwitchReady

/-! # Adaptive routing with SACK and Falcon replies in flight

Filtering a reply table preserves each queue's egress, service slot and
trim state. The two reads below therefore give the same load even when a
transmission still charges the length saved before a cut downstream. -/

namespace LocalProof.Rows

open Aeneas Aeneas.Std Result RustTime DispatchProof
open scalar.adaptive.TransitionState

variable {R : Owed} {g k : State} {n : Node} {p : event.PayloadId}

@[agree] theorem sent {link : Option event.LinkId} (O : Owing R g k) :
    Follow (Tries Eq) (sent_bytes g link p) (sent_bytes k link p) := by
  unfold sent_bytes
  walk

@[agree] theorem load {f : spray.SprayFabric} {c : scalar.adaptive.Chooser} {port : U32}
    {node : event.NodeId} (O : Owing R g k) :
    Follow (Tries Eq) (uplink_load g f c port node) (uplink_load k f c port node) := by
  unfold uplink_load
  walk

set_option maxHeartbeats 1200000 in
@[agree] theorem uplink (O : Owing R g k) :
    Follow (Steps fun a b x y => a = b ∧ ∃ v, x = { g with spray := v } ∧ Owing R { g with spray := v } y)
      (choose_uplink g n p) (choose_uplink k n p) := by
  unfold choose_uplink
  walk

/-- Only the sprayer can change during the comparison. The subsequent
    admission still reads the original packet table. -/
@[agree] theorem adaptive (O : Owing R g k) :
    Follow (Steps fun a b x y => a = b ∧ ∃ v, x = { g with spray := v } ∧ Owing R { g with spray := v } y)
      (adaptive_choice g n p) (adaptive_choice k n p) := by
  unfold adaptive_choice
  walk

end LocalProof.Rows
