import Proof.Local.SwiftHost

/-! # Falcon at a worker and at the serial host

The two stores lend the same endpoints and read the same immutable
table. An extended ACK consults the Falcon map before leaving or before
the reply is applied at the sender. -/

namespace LocalProof

open Aeneas Aeneas.Std Result RustTime DispatchProof
open DispatchProof.SwitchArm (packets)
open DispatchProof.Completion (bound same)
open scalar.host.falcon.TransitionState

variable {S : Bool} {n : Node} {A : Owned} {o : State × State} {g l : State} {p : Packet}
  {parent : event.Event} {children : alloc.vec.Vec event.Event}

@[agree] theorem falcon_answer_agree {answer} (T : Twin n A o g l) (host : n.kind = .Host) :
    Agree (Step fun _ _ x y => Alongside n A o x y)
      (falcon_answer S g n parent answer children) (falcon_answer S l n parent answer children) := by
  unfold falcon_answer
  walk

@[agree] theorem falcon_ack_timer_agree {flow} (T : Twin n A o g l) :
    Agree (Step fun _ _ x y => Alongside n A o x y)
      (falcon_ack_timer g n parent flow children) (falcon_ack_timer l n parent flow children) := by
  unfold falcon_ack_timer
  walk

@[agree] theorem falcon_held_agree {flow} (T : Twin n A o g l) :
    Agree (Step fun a b x y => a = b ∧ Twin n A o x y)
      (falcon_held_ack g n parent flow) (falcon_held_ack l n parent flow) := by
  unfold falcon_held_ack
  walk

theorem falcon_ack_agree {flow} (T : Twin n A o g l) (host : n.kind = .Host) :
    Agree (Step fun _ _ x y => Alongside n A o x y)
      (host_falcon_ack_due S g n parent flow children) (host_falcon_ack_due S l n parent flow children) := by
  unfold host_falcon_ack_due
  walk

set_option maxHeartbeats 1000000 in
theorem falcon_data_agree {header} (T : Twin n A o g l) (on : S = o.1.spray.isSome) (host : n.kind = .Host)
    (mine : A p.id.val) (here : packets l p.id.val ≠ none) (out : p.id.val ∉ waiting l) :
    Agree (Step fun _ _ x y => Alongside n A o x y)
      (host_falcon_data S g n parent p header children) (host_falcon_data S l n parent p header children) := by
  unfold host_falcon_data falcon_receive
  walk <;> first | listed | stays

@[agree] theorem falcon_expire_agree (T : Twin n A o g l) (token : Uncut g parent.payload) :
    Agree (Step fun a b x y => a = b ∧ Alongside n A o x y)
      (falcon_expire g n parent children) (falcon_expire l n parent children) := by
  unfold falcon_expire
  have := @token_agree n A o
  walk

theorem falcon_timeout_agree (T : Twin n A o g l) (token : Uncut g parent.payload) :
    Agree (Step fun _ _ x y => Alongside n A o x y)
      (host_falcon_timeout g n parent children) (host_falcon_timeout l n parent children) := by
  unfold host_falcon_timeout
  walk

end LocalProof
