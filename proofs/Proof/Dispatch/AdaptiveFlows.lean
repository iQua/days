import Proof.Dispatch.AdaptiveLink

/-! # A switch can only forward a packet of a routed flow

A timer or a channel lane has no links in either direction. The
spray table must therefore route a flow that reaches a switch. -/

namespace DispatchProof.AdaptiveArm

open Aeneas Aeneas.Std Result RustTime Completion

variable {im : image.SimulationImage} {plan : spray.SprayImage} {n : image.NodeDescriptor}
    {x : Rust} {d : image.PacketDescriptor} {out : Option event.LinkId}

def UsesFabric (im : image.SimulationImage) (plan : spray.SprayImage) : Prop :=
  ∀ f ∈ im.flows.val, f.route.val ≠ [] ∨ f.reverse_route.val ≠ [] →
    ∃ s, Start.entryOf plan f.id = some s ∧ usesPaths s = true

theorem Point.sprays (p : Point im plan n) (joining : Start.Joining im) (ids : Numbered im)
    (routed : UsesFabric im plan) (net : x.image = im)
    (needs : HostArm.needsChoice d.kind = true)
    (run : x.packet_egress_link d n.id = ok (.Ok out)) : HostArm.sprays im d = true := by
  obtain ⟨f, way, l, i, mem, named, decoded, _, at', _⟩ := p.link joining ids net run
  cases way with
  | some path =>
    have active := HostArm.decoded_sprays decoded
    rwa [net, Bool.true_and] at active
  | none =>
    have nonempty : f.route.val ≠ [] ∨ f.reverse_route.val ≠ [] := by
      by_cases empty : f.route.val = []
      · exact .inr (fun eq => by simp [road, empty, eq] at at')
      · exact .inl empty
    obtain ⟨s, row, uses⟩ := routed f mem nonempty
    rw [named] at row
    exact Start.sprays_iff.mpr ⟨needs, _, s, p.checked.present, row, uses⟩

end DispatchProof.AdaptiveArm
