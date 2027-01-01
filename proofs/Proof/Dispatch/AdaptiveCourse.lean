import Proof.Dispatch.AdaptiveRevise
import Proof.Dispatch.Wired

/-! # A switch on the packet's course is on its live path

The terminal host in the course is never a switch. Every other
member is a link source, including the current switch. -/

namespace DispatchProof.AdaptiveArm

open Aeneas Aeneas.Std Result RustTime DaysExecutor DispatchSpec EventProof
open Completion Start Model

variable {im : image.SimulationImage} {plan : spray.SprayImage} {n : image.NodeDescriptor}
  {S : StateFamily} {image : SimulationImage S} {via : Wiring.Choices}
  {course : Course} {id : U64} {path : Trip.Path}

private theorem Point.other (h : Point im plan n) {k : U64}
    (host : ∃ m ∈ im.nodes.val, m.id = k ∧ m.kind = .Host) : n.id.val ≠ k.val := by
  obtain ⟨m, mem, rfl, kind⟩ := host
  intro same
  have a := h.placing.at' h.member
  rw [same, h.placing.at' mem] at a
  cases a
  cases kind.symm.trans h.switch

theorem Point.on_course (h : Point im plan n) (joining : Joining im)
    (eq : course = Wiring.courseOf image im via)
    (travels : (image.packetIdentity id.val).kind.deliveryLane = some .service)
    (seen : n.id.val ∈ course id.val)
    (agree : Trip.Matches (Trip.Shares im) (.incoming n.id.val) (some path) (via id)) :
    ∃ z t, via id = some z ∧ course id.val = Trip.sources im z ++ [t] ∧
      n.id.val ∈ Trip.sources im path := by
  obtain ⟨z, route⟩ : ∃ z, via id = some z := by
    rcases agree with e | ⟨_, _, _, _, e, _⟩
    · exact ⟨path, e.symm⟩
    · exact ⟨_, e⟩
  rw [route] at agree
  rw [eq] at seen ⊢
  cases pick : im.flows.deref.val.find? (·.id.val == (image.packetIdentity id.val).flow) with
  | none =>
    unfold Wiring.courseOf at seen
    rw [pick] at seen
    cases kind : (image.packetIdentity id.val).kind <;> simp_all [PacketKind.deliveryLane]
  | some f =>
    obtain ⟨src, dst⟩ := joining.hosts f (by rw [← slice_val]; exact List.mem_of_find?_eq_some pick)
    have ends (b : Bool) : n.id.val ≠ (if b then f.target else f.source).val := by
      split
      · exact h.other dst
      · exact h.other src
    rw [Wiring.course_travels travels pick, Wiring.chosen_eq, route] at seen ⊢
    simp only [Wiring.trip] at seen ⊢
    by_cases empty : z.links.val.take z.len.val = []
    · simp only [empty, ↓reduceIte, List.mem_singleton] at seen
      by_cases data : (image.packetIdentity id.val).kind = .data
      · rw [ite_eq_left data] at seen; exact absurd seen (h.other src)
      · rw [ite_eq_right data] at seen; exact absurd seen (h.other dst)
    · simp only [empty, ↓reduceIte, Route.lps, List.map_append, List.map_map,
        Function.comp_def, List.map_cons, List.map_nil] at seen ⊢
      refine ⟨z, _, rfl, rfl, incoming agree ?_⟩
      exact (List.mem_append.mp seen).resolve_right fun e => ends _ (List.mem_singleton.mp e)

end DispatchProof.AdaptiveArm
