import Proof.Local.RowsFalconReply
import Proof.Local.RowsAhead
import Proof.Local.RowsSeat

/-! # Swift and Falcon dispatch with replies in flight

The Swift entry point routes by event and packet kind. Its ordinary branches use the
selected dispatcher, including the ready branch that stamps a Swift or Falcon transmission. -/

namespace LocalProof
open Aeneas Aeneas.Std Result RustTime DispatchProof
open scalar.TransitionState
open StoreProof (StoreInv payloadOf)

variable {R : Owed} {g k g' : State} {n : Node} {h : model.TransitionHandler} {a : event.Event}
  {c c' : alloc.vec.Vec event.Event}

set_option maxHeartbeats 1000000 in
theorem Rows.swift {S T : Bool} (O : Owing R g k) (store : StoreInv payloadOf g.packets)
    (own : Undue R n g a.payload h) (branch : EventProof.handler h = (EventProof.role n.kind, EventProof.kind a.kind)) :
    Follow (Steps fun u v x y => u = v ∧ Rows.Side R x y)
      (dispatch_swift_selected S T g n h a c) (dispatch_swift_selected S T k n h a c) := by
  have clear (host : n.kind = .Host) (due : a.kind = .RemoteArrival) : R.at n a.payload.val = none := by
    rw [host, due] at branch
    have chosen : h = .HostRemoteArrival := by cases h <;> cases branch; rfl
    subst h
    simp only [Undue] at own
    simp only [Owed.at, host, own]; rfl
  unfold dispatch_swift_selected
  cases host : n.kind <;> simp only [model.NodeKind.Insts.CoreCmpPartialEqNodeKind.eq,
    model.NodeKind.read_discriminant, decide_true, ite_true, bind_ok]
  · cases due : a.kind <;> walk
    all_goals exact (congrArg _ (congrArg UScalar.val ‹_ = a.payload›)).trans (clear host due)
  · walk

/-- With Swift dispatch a successful call also gives the same children under the row filter. -/
theorem dispatch_swift_rows {S T : Bool} (O : Owing R g k) (whole : g.local_node = none)
    (store : StoreInv payloadOf g.packets) (own : Undue R n g a.payload h) (branch : EventProof.handler h = (EventProof.role n.kind, EventProof.kind a.kind))
    (run : dispatch_swift_selected S T g n h a c = ok (.Ok (), g', c')) :
    ∃ k', dispatch_swift_selected S T k n h a c = ok (.Ok (), k', c') ∧ Owing R g' k' :=
  Rows.returned (Rows.swift { O with whole := whole } store own branch) run

end LocalProof
