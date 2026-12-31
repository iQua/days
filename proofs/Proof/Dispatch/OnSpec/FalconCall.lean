import Proof.Dispatch.SwiftBodies
import Proof.Dispatch.OnSpec.Untold

/-! # Falcon steps leave the receiver tables of the other transports alone -/

namespace DispatchProof.OnSpec

open Aeneas Aeneas.Std Result RustTime DaysExecutor DispatchSpec EventProof FelProof.Live
open Model Completion SwitchArm HostArm Assembly

variable {HeapT M A Y : Type} {r : Setting HeapT M A Y} {id slot : Nat}
  {a : Raw} {mark : Bool} {seq : U64} {input : RoleState Rows .host} {res : TransitionResult Rows .host}

/-- What distinguishes a Falcon arrival or timer. The transmitter shares
    the port of the host and remains a wake. -/
inductive FalconCall (r : Setting HeapT M A Y) (id slot : Nat) (a : Raw) (mark : Bool) (seq : U64)
    (input : RoleState Rows .host) (res : TransitionResult Rows .host) : Prop
  | packet {plan timer} (remote : a.kind = .RemoteArrival) (does : falconRepliesOf r .host input a plan timer)
      (follows : Follows input a mark seq plan res timer)
  | alarm {h rows req} (time : a.kind = .PacingTimer ∨ a.kind = .RetransmissionTimeout)
      (tag : TimedBy r.image r.values.loaded .FalconPacingTimer a)
      (call : FalconRings r.image h (⟨id, .host, slot⟩ : NodeDescriptor) a mark input seq rows req res)
  | ack {plan} (time : a.kind = .PacingTimer) (tag : TimedBy r.image r.values.loaded .FalconAckTimer a)
      (does : falconAck r.image .host input a plan) (follows : Follows input a mark seq plan res)

theorem rx_untold {f stop r r' x y} (put : RxUpdate f stop r r' x y) :
    y.map (·.receivers) = x.map (·.receivers) := by
  obtain ⟨_, one, two⟩ := put
  exact two.changed.2.swift.trans one.changed.2.swift

theorem falcon_unheard {sent carried label nodes spray plan timer}
    (does : falconAnswers sent carried label nodes spray .host input a plan timer) :
    Untold input.privateState.rest.state plan.rest.state := by
  rcases does with data | feedback
  · obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, write, _, _, _, _, _, rfl, _, rfl, _⟩ := data
    exact ⟨receiverSide_rescored .., rfl, rx_untold write⟩
  · obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, heard, ⟨_, _, _, _, _, _, rfl⟩, _, rfl, _, rfl, _⟩ := feedback
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, put, _⟩ := heard
    exact ⟨receiverSide_rescored .., rfl, put.changed.2.swift⟩

theorem FalconCall.untold (call : FalconCall r id slot a mark seq input res) :
    Untold input.privateState.rest.state res.nextState.privateState.rest.state := by
  cases call with
  | packet _ does follows =>
    rw [follows.rest]
    exact falcon_unheard does
  | alarm _ _ call =>
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, step, _, _, _, _, rfl⟩ := call
    obtain ⟨_, _, _, _, _, o, _, _, _, _, _, _, how, placed⟩ := step
    cases how with
    | stale => obtain ⟨rfl, _⟩ := placed; exact ⟨rfl, rfl, rfl⟩
    | tick =>
      obtain ⟨_, ⟨_, _, _, _, _, _, rfl⟩, _⟩ := placed
      exact ⟨rfl, rfl, rfl⟩
    | expire _ _ put =>
      obtain ⟨_, ⟨_, _, _, _, _, _, rfl⟩, _⟩ := placed
      exact ⟨rfl, rfl, put.changed.2.swift⟩
  | ack _ _ does follows =>
    rw [follows.rest]
    obtain ⟨_, _, _, _, ⟨_, _, _, _, _, _, _, _, put, _, _, _, _, rfl, rfl⟩, rfl⟩ := does
    exact ⟨rfl, rfl, rx_untold put⟩

end DispatchProof.OnSpec
