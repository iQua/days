import Proof.Dispatch.OnSpec.SprayMoves
import Proof.Dispatch.Injection

/-! # The sprayer's mutable state never changes which flows have labels -/

namespace DispatchProof.OnSpec

open Aeneas Aeneas.Std Result RustTime HostArm

theorem SprayMove.net {now asks x y} (h : SprayMove now asks x y) : y.image = x.image := by
  cases h with
  | still net _ => exact net
  | inject _ _ run => obtain ⟨_, rfl⟩ := Completion.injection_rest run; rfl
  | note flow value r _ run =>
    have all : Sizes.Holds (scalar.TransitionState.spray_record_marked_feedback x flow now value)
        fun res => res.2.image = x.image := by
      unfold scalar.TransitionState.spray_record_marked_feedback
      unwind <;> rfl
    exact all _ run
  | label flow ack r _ run =>
    have all : Sizes.Holds (scalar.TransitionState.plb_ack x flow ack) fun res => res.2.image = x.image := by
      unfold scalar.TransitionState.plb_ack
      unwind <;> rfl
    exact all _ run
  | drop _ p _ run =>
    have all : Sizes.Holds (scalar.TransitionState.drop_spray_choice x p) fun res => res.image = x.image := by
      unfold scalar.TransitionState.drop_spray_choice
      unwind <;> rfl
    exact all _ run
  | copy reply value _ _ run =>
    have all : Sizes.Holds (scalar.TransitionState.install_spray_choice x reply.id value) fun res => res.image = x.image := by
      unfold scalar.TransitionState.install_spray_choice
      unwind <;> rfl
    exact all _ run

theorem SprayMoves.net {now asks x y} (h : SprayMoves now asks x y) : y.image = x.image := by
  induction h with
  | refl => rfl
  | step _ move ih => exact move.net.trans ih

theorem SprayMoves.labelled {now asks x y z flow} (one : SprayMoves now asks x y) (two : SprayMoves now asks x z)
    (label : z.has_label flow = ok true) : y.has_label flow = ok true := by
  unfold scalar.TransitionState.has_label at label ⊢
  rwa [one.net, ← two.net]

end DispatchProof.OnSpec
