import Proof.Local.FalconHost

/-! # Reading a reply and moving its PLB label in both engines -/

namespace LocalProof

open Aeneas Aeneas.Std Result RustTime DispatchProof
open DispatchProof.SwitchArm (packets)
open DispatchProof.Completion (bound same)
open scalar.host.falcon.TransitionState

variable {S : Bool} {n : Node} {A : Owned} {o : State × State} {g l : State} {p : Packet}
  {parent : event.Event} {children : alloc.vec.Vec event.Event}

@[agree] theorem take_bitmap_agree {id} (T : Twin n A o g l) (host : n.kind = .Host) :
    Agree (Step fun a b x y => a = b ∧ Twin n A o x y ∧ x.packets = g.packets ∧ y.packets = l.packets ∧
      ∀ q, q ∉ waiting l → q ∉ waiting y)
      (scalar.sack.TransitionState.take_sack g n id true) (scalar.sack.TransitionState.take_sack l n id true) := by
  unfold scalar.sack.TransitionState.take_sack scalar.sack.TransitionState.live_sack
  simp only [host, ite_true, image.HostState.falcon_mut]
  walk <;> exact kept_out (by assumption) (by assumption) rfl (by rfl)

@[agree] theorem falcon_replied_agree {reply} (T : Twin n A o g l) (host : n.kind = .Host) :
    Agree (Step fun a b x y => a = b ∧ Alongside n A o x y ∧ owns o.1.image n p.flow = true)
      (falcon_replied S g n parent p reply children) (falcon_replied S l n parent p reply children) := by
  unfold falcon_replied
  walk <;> first | listed | exact ‹∀ w : Usize, some _ = some w → owns _ _ _ = true› _ rfl

set_option maxHeartbeats 1000000 in
theorem falcon_reply_agree {reply} (T : Twin n A o g l) (on : S = o.1.spray.isSome) (host : n.kind = .Host)
    (mine : A p.id.val) (here : packets l p.id.val ≠ none) (out : p.id.val ∉ waiting l) :
    Agree (Step fun _ _ x y => Alongside n A o x y)
      (host_falcon_reply S g n parent p reply children) (host_falcon_reply S l n parent p reply children) := by
  unfold host_falcon_reply
  walk <;> first | listed | assumption | exact ‹∀ q, q ∉ waiting _ → q ∉ waiting _› _ out

end LocalProof
