import Proof.Accept.SprayRows
import Proof.Dispatch.AdaptiveFlows
import Proof.Dispatch.Returned

/-! # Why the adaptive sprayer covers both directions of routed flows -/

namespace DispatchProof.Accept

open Aeneas Aeneas.Std Result RustTime
open DispatchProof.Start (Image Routed flows_run)
open DispatchProof.Completion (bound same Woven)
open SprayProof (validate_flow_spray_state_sound)

variable {im : Image} {plan : spray.SprayImage}

private theorem no_links {p : alloc.vec.Vec event.LinkId} (run : alloc.vec.Vec.is_empty p = ok true) : p.val = [] := by
  unfold alloc.vec.Vec.is_empty at run
  simpa using same run

/-- A flow without a forward route can only be a timer or lane. -/
theorem no_reverse (routes : Routed im) {f : image.FlowDescriptor} (mem : f ∈ im.flows.val)
    (empty : f.route.val = []) : f.reverse_route.val = [] := by
  obtain ⟨_, _, _, _, _, _, _, _, run⟩ := routes
  obtain ⟨s, t, here⟩ := flows_run run f mem
  unfold validate.flows.flow at here
  split at here
  · simp at here
  split at here
  · simp at here
  obtain ⟨⟨r, _⟩, _, here⟩ := bound here
  cases r with
  | Err => simp at here
  | Ok =>
  obtain ⟨r, _, here⟩ := bound here
  cases r with
  | Err => simp at here
  | Ok =>
  obtain ⟨c, _, here⟩ := bound here
  have nil : alloc.vec.Vec.is_empty f.route = ok true := by simp [alloc.vec.Vec.is_empty, empty]
  cases c with
  | Routes => simp [nil] at here
  | Timer =>
    obtain ⟨b, _, here⟩ := bound here
    cases b with
    | false => simp at here
    | true =>
    simp only [nil, bind_ok, ↓reduceIte] at here
    obtain ⟨b, back, here⟩ := bound here
    cases b with
    | false => simp at here
    | true => exact no_links back
  | Lane =>
    obtain ⟨b, off, here⟩ := bound here
    cases b with
    | false => simp at here
    | true =>
    unfold validate.channel.off_fabric at off
    obtain ⟨b, _, off⟩ := bound off
    cases b with
    | false => simp at off
    | true =>
    simp only [nil, bind_ok, ↓reduceIte] at off
    exact no_links off

theorem SprayRows.uses (rows : SprayRows im plan) (routes : Routed im) (woven : Woven im plan)
    (mode : plan.config.mode = .Adaptive) : AdaptiveArm.UsesFabric im plan := by
  intro f mem used
  obtain ⟨s, gbn, first, at', checked⟩ := rows.adaptiveRoutes mode f mem
  refine ⟨s, at', ?_⟩
  have nonempty : f.route.val ≠ [] := by
    intro eq
    exact used.elim (· eq) (· (no_reverse routes mem eq))
  rcases validate_flow_spray_state_sound _ _ _ _ _ _ woven.joined.wired.params_match checked with
    ⟨other, _⟩ | ⟨_, good⟩
  · cases mode.symm.trans other
  split at good
  · rename_i empty; exact absurd (List.isEmpty_iff.mp empty) nonempty
  · exact same good.1

end DispatchProof.Accept
