import Proof.Dispatch.TimerEffect
import Proof.Dispatch.Edges
import Proof.Dispatch.TokenKind

/-! # Which feedback uses the ordinary timer rule

A sender keeps its transport. An answer to a forwarded packet keeps the packet's
Falcon bit. Thus the two checks on the initial image cover both origins of a
feedback packet, even in a run that mixes transports. -/

namespace DispatchProof.HostArm

open Aeneas Aeneas.Std RustTime DaysExecutor
open Model Completion SwitchArm

structure TimerOwners (image : SimulationImage (family (Role Kept))) (net : RustTime.image.SimulationImage) : Prop where
  sender : ∀ s ∈ net.host_states.val, ∀ g ∈ s.generators.val, (fixedOf g).2.isFalcon = false →
    OrdinaryTimer image g.flow.val
  loaded : ∀ p ∈ net.initial_packets.val, (kindOf p.kind = .feedback ∨ forward p.kind = true) →
    falconPacket p.kind = false → OrdinaryTimer image p.flow.val

variable {image : SimulationImage (family (Role Kept))} {net : RustTime.image.SimulationImage}

theorem TimerOwners.here (owners : TimerOwners image net) {x : Rust} (still : Still net x)
    {s : RustTime.image.HostState} (host : s ∈ states x.hosts)
    {g : RustTime.image.FlowGeneratorState} (sender : g ∈ s.generators.val)
    (ordinary : (fixedOf g).2.isFalcon = false) : OrdinaryTimer image g.flow.val := by
  obtain ⟨s0, host0, g0, sender0, eq⟩ := from_image still host sender
  have flow : g0.flow = g.flow := congrArg Prod.fst eq
  rw [← flow]
  exact owners.sender s0 host0 g0 sender0 (by rw [eq]; exact ordinary)

theorem TimerOwners.feedback (owners : TimerOwners image net) {t : SwitchArm.Facts}
    (known : Given net t ∨ Edges.Fits net t) (kind : t.kind = .feedback) (ordinary : t.falcon = false) :
    OrdinaryTimer image t.flow.val := by
  rcases known with ⟨⟨q, mem, rfl⟩, _⟩ | fits
  · have eq := original_eq_of_not_data (net := net) (t := factsOf q) (by rw [kind]; decide)
    rw [eq] at kind ordinary ⊢
    exact owners.loaded q mem (.inl kind) ordinary
  · have own := fits.2.2
    simp only [kind] at own
    rcases own.1 with ⟨s, host, g, sender, flow, _, same⟩ | ⟨q, mem, flow, data, same⟩
    · rw [← flow]
      exact owners.sender s host g sender (same.trans ordinary)
    · rw [← flow]
      exact owners.loaded q mem (.inr data) (same.trans ordinary)

end DispatchProof.HostArm
