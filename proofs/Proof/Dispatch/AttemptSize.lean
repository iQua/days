import Proof.Dispatch.Facts

/-! # The size of a data packet of a selective pair

A switch that cuts a packet keeps only its place in the flow. `Attempts` says that the size follows from this place.
[Edges.lean](Edges.lean) proves it for each new packet. -/

namespace DispatchProof.Edges

open Aeneas Aeneas.Std Result RustTime
open HostArm
open SwitchArm (edgeOf factsOf)

/-- The host has no selective record for a sender of the flow. -/
def Unrecorded (selective : Option roce_selective.HostSelectiveRoceState) (flow : event.FlowId) : Prop :=
  ∀ r, recorded selective = some r → flow ∉ r.1

/-- The feedback of the flow is cumulative: no host has a selective record for its sender. -/
def Cumulative (net : image.SimulationImage) (flow : event.FlowId) : Prop :=
  ∀ s ∈ net.host_states.val, Unrecorded s.roce_selective flow

/-- A flow whose feedback is not cumulative has a selective sender. -/
theorem Paired.of_not {net : image.SimulationImage} {flow : event.FlowId} (selective : ¬Cumulative net flow) : SwitchArm.Paired net flow := by
  simp only [Cumulative, Unrecorded, not_forall, not_not] at selective
  obtain ⟨s, inS, r, is, inside⟩ := selective
  exact ⟨s, inS, r, is, inside⟩

/-- **What a run needs to cut a packet.** Each data packet of a selective pair is a whole attempt, and its size fits
    in the 32 bits in which the store saves it. -/
def Attempts (net : image.SimulationImage) (fits : SwitchArm.Facts → Prop) : Prop :=
  ∀ d h, d.kind = .RoceData h → ¬Cumulative net d.flow → SwitchArm.Given net (factsOf d) ∨ fits (factsOf d) →
    SwitchArm.originalBytes net d.flow h.psn.val = d.size_bytes ∧ 0 < d.size_bytes.val ∧ d.size_bytes.val < 2 ^ 32

end DispatchProof.Edges
