import Proof.Local.HostStage
import Proof.Dispatch.HostReplies

/-! # TCP packets arrive at a host -/

namespace LocalProof

open Aeneas Aeneas.Std Result RustTime DispatchProof
open DispatchProof.SwitchArm (packets)
open DispatchProof.Completion (bound same sink)

variable {n : Node} {A : Owned} {o : State × State} {g l : State} {parent : event.Event} {children : alloc.vec.Vec event.Event} {p : Packet} {S DCTCP : Bool}

/-- **A data packet of TCP arrives at a host.** -/
@[agree] theorem data_arrival_agree {header} (T : Twin n A o g l) (host : n.kind = .Host) (mine : A p.id.val) (here : packets l p.id.val ≠ none) (out : p.id.val ∉ waiting l)
    (on : S = o.1.spray.isSome) :
    Agree (Step fun _ _ x y => Alongside n A o x y)
      (scalar.host.TransitionState.host_tcp_data_arrival S DCTCP g n parent p header children)
      (scalar.host.TransitionState.host_tcp_data_arrival S DCTCP l n parent p header children) := by
  unfold scalar.host.TransitionState.host_tcp_data_arrival
  walk
  · listed
  · apply Borrow.out (out := out)
    · assumption
    · rfl
    · exact ⟨_, rfl, by listed⟩
    · rfl

/-- An acknowledgment completes the pairs of a stage in both engines. -/
@[agree] theorem pair_agree {ack number origin bytes causes} (T : Twin n A o g l) :
    Agree (Step fun _ _ x y => Alongside n A o x y)
      (scalar.host.TransitionState.complete_pair g n ack number origin bytes causes) (scalar.host.TransitionState.complete_pair l n ack number origin bytes causes) := by
  unfold scalar.host.TransitionState.complete_pair
  walk <;> listed

/-- **An acknowledgment of TCP arrives at a host.** -/
@[agree] theorem ack_arrival_agree {header} (T : Twin n A o g l) (host : n.kind = .Host) (mine : A p.id.val) (here : packets l p.id.val ≠ none) (out : p.id.val ∉ waiting l)
    (on : S = o.1.spray.isSome) (own : S = false ∨ owns o.1.image n p.flow = true) :
    Agree (Step fun _ _ x y => Alongside n A o x y)
      (scalar.host.TransitionState.host_tcp_ack_arrival S DCTCP g n parent p header children)
      (scalar.host.TransitionState.host_tcp_ack_arrival S DCTCP l n parent p header children) := by
  unfold scalar.host.TransitionState.host_tcp_ack_arrival
  walk; exact out

end LocalProof
