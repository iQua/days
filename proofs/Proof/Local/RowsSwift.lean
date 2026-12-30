import Proof.Local.RowsSwiftHost
import Proof.Local.RowsAhead
import Proof.Local.RowsSeat

/-! # Swift dispatch with SACK replies in flight

The Swift entry point routes by event and packet kind. Its ordinary branches use the
selected dispatcher, including the ready branch that stamps a Swift transmission. -/

namespace LocalProof
open Aeneas Aeneas.Std Result RustTime DispatchProof
open scalar.TransitionState
open StoreProof (StoreInv payloadOf)

variable {R : Owed} {g k g' : State} {n : Node} {h : model.TransitionHandler} {a : event.Event}
  {c c' : alloc.vec.Vec event.Event}

set_option maxHeartbeats 1000000 in
theorem Rows.swift {S T : Bool} (O : Owing R g k) (store : StoreInv payloadOf g.packets)
    (own : Undue R n g a.payload h) :
    Follow (Steps fun u v x y => u = v ∧ Rows.Side R x y)
      (dispatch_swift_selected S T g n h a c) (dispatch_swift_selected S T k n h a c) := by
  unfold dispatch_swift_selected
  walk

/-- With Swift dispatch a successful call also gives the same children under the row filter. -/
theorem dispatch_swift_rows {S T : Bool} (O : Owing R g k) (whole : g.local_node = none)
    (store : StoreInv payloadOf g.packets) (own : Undue R n g a.payload h)
    (run : dispatch_swift_selected S T g n h a c = ok (.Ok (), g', c')) :
    ∃ k', dispatch_swift_selected S T k n h a c = ok (.Ok (), k', c') ∧ Owing R g' k' :=
  Rows.returned (Rows.swift { O with whole := whole } store own) run

end LocalProof
