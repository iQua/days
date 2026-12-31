import Proof.Local.RowsSack

/-! # The steps of a TCP sender with BBR beside the rows of blocks

A step reads the blocks of an ACK in the table of its host and takes them. BBR keeps its row in the same table, and no packet has one there. -/

namespace LocalProof.Rows
open Aeneas Aeneas.Std Result RustTime DispatchProof
open DispatchProof.HostArm (optionsOf)
open scalar.host.bbr.TransitionState

variable {S : Bool} {F : Rows} {s : image.HostState} {R : Owed} {g k : State} {n : Node} {parent : event.Event} {children : alloc.vec.Vec event.Event}

/-- The inputs whose packet has no row among those that are left out. -/
inductive Heard (F : Rows) : scalar.host.bbr.Input → Prop
  | start : Heard F .Start
  | expiry : Heard F .Expiry
  | tick : Heard F .Tick
  | feedback {p : Packet} : F p.id.val = none → Heard F (.Feedback p)

@[agree] theorem bbr_endpoint {flow} (O : Owing R g k) :
    Follow (Tries Eq) (scalar.host.bbr.TransitionState.bbr_endpoint g n flow) (scalar.host.bbr.TransitionState.bbr_endpoint k n flow) := by
  unfold scalar.host.bbr.TransitionState.bbr_endpoint
  walk

set_option maxHeartbeats 1600000 in
@[agree] theorem bbr_host_step {source pos input} {B : Rows} (H : Holding F (optionsOf s.tcp_receivers))
    (bits : Holding B (HostArm.bitmapsOf s.swift_receivers)) (visible : Heard F input) :
    Follow (Steps fun a b x y => a = b ∧ y = { x with tcp_receivers := lessReceivers F x.tcp_receivers, swift_receivers := lessEnds B x.swift_receivers } ∧
      Holding F (optionsOf x.tcp_receivers) ∧ Holding B (HostArm.bitmapsOf x.swift_receivers))
      (scalar.host.bbr.step source s pos input)
      (scalar.host.bbr.step source { s with tcp_receivers := lessReceivers F s.tcp_receivers, swift_receivers := lessEnds B s.swift_receivers } pos input) := by
  unfold scalar.host.bbr.step
  cases visible <;> walk

@[agree] theorem run_bbr_step {flow now input} (O : Owing R g k) (visible : Heard (R.host (home n).val false) input) :
    Follow (Steps fun a b x y => a = b ∧ Owing R x y) (bbr_step g n flow now input) (bbr_step k n flow now input) := by
  unfold bbr_step
  walk

@[agree] theorem host_activate_wrapped_stage {node : image.NodeDescriptor} {parent : event.Event} {flow : event.FlowId} (O : Owing R g k) :
    Follow (Steps fun a b x y => a = b ∧ Owing R x y) (scalar.host.TransitionState.activate_wrapped_stage g node parent flow) (scalar.host.TransitionState.activate_wrapped_stage k node parent flow) := by
  unfold scalar.host.TransitionState.activate_wrapped_stage
  walk

end LocalProof.Rows
