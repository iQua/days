import Proof.Dispatch.Facts

/-! # The entry of a flow in the plan of a sprayed run -/

namespace DispatchProof.Start

open Aeneas Aeneas.Std Result RustTime
open Completion
open HostArm (needsChoice sprays)

/-- The sprayer's entry of a flow. -/
def entryOf (plan : spray.SprayImage) (flow : event.FlowId) : Option spray.SprayFlowState :=
  plan.flows.val[(UScalar.cast .Usize flow).val]?

/-- A packet needs a choice if its kind does and its flow uses the paths of the fabric. -/
theorem sprays_iff {im : image.SimulationImage} {q : image.PacketDescriptor} : sprays im q = true ↔ needsChoice q.kind = true ∧ ∃ plan f, im.spray = some plan ∧
    entryOf plan q.flow = some f ∧ usesPaths f = true := by
  unfold sprays entryOf
  simp only [Bool.and_eq_true, Option.any_eq_true]
  constructor
  · rintro ⟨data, plan, is, f, at', routed⟩; exact ⟨data, plan, f, is, at', routed⟩
  · rintro ⟨data, plan, f, is, at', routed⟩; exact ⟨data, plan, is, f, at', routed⟩

end DispatchProof.Start
