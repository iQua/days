import Proof.Dispatch.OnSpec.SprayDraw
import Proof.Accept.Spray

/-! # A compiled image meets the premises about spraying

The image is the one that the compiler makes of `tests/accept/Spray.toml`. It has one flow over the two paths of a rail fabric, in
the mode `permute`. The specification gives its first two packets the two paths. -/

open Aeneas Aeneas.Std RustTime DispatchProof DispatchProof.Accept DispatchProof.Accept.Spray SpraySpec
open HostArm (sprays)
open DispatchProof.Start SwitchArm Completion Model Assembly

namespace DispatchProof.OnSpec.SprayWitness

attribute [local congr] DispatchProof.Small.lazy

/-- **The premises of `injected_paths` about the image hold together.** -/
theorem spraying_applies : Woven compiled plan ∧ compiled.spray = some plan ∧ plan.config.mode ≠ .Feedback :=
  ⟨image_accepted.choose_spec.spraying.woven _ planned, planned, nofun⟩

/-- The entry of the flow of the image. -/
def entry : spray.SprayFlowState := plan.flows.val.head (by simp [plan, compiled, Small.vec_val])

theorem entry_is : entryOf plan 0#u64 = some entry := by
  simp [entryOf, entry, plan, compiled, Small.vec_val]

/-- A data packet of the flow is sprayed. -/
theorem sprayed (d : image.PacketDescriptor) (header) (flow : d.flow = 0#u64) (kind : d.kind = .RoceData header) : sprays compiled d = true :=
  sprays_iff.mpr ⟨by rw [HostArm.forward, kind]; rfl, plan, entry, planned, by rw [flow]; exact entry_is, by simp [entry, plan, compiled, Small.vec_val]⟩

/-- The two paths of the fabric, by their choice. -/
def ways : Nat → Option (List (RailSpec.Node × RailSpec.Node)) := (SprayProof.fabricOf plan.fabric.kind plan.fabric.param_a.val plan.fabric.param_b.val).packetLinks
  (SprayProof.modeToSpec plan.config.mode) compiled.seed.val entry.flow_key.val entry.src_slot.val entry.dst_slot.val 0 1

/-- **The specification draws both paths for the first two packets.** -/
theorem draws_both : Selects compiled plan entry 0 0 ∧ Selects compiled plan entry 1 1 :=
  ⟨⟨2, by decide +kernel, by decide +kernel⟩, 2, by decide +kernel, by decide +kernel⟩

/-- These are the links 0, 3, 9 and 5, and the links 0, 4, 11 and 5. -/
theorem ways_are : ways 0 = some ([0#u64, 3#u64, 9#u64, 5#u64].map (endsOf compiled)) ∧
    ways 1 = some ([0#u64, 4#u64, 11#u64, 5#u64].map (endsOf compiled)) := by
  decide +kernel

end DispatchProof.OnSpec.SprayWitness
