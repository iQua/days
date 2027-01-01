import Proof.Dispatch.OnSpec.SprayLog
import Proof.Dispatch.OnSpec.SprayRun

/-! # The paths of the packets of a sprayed run

`path_of_choice` says that the path of a packet is the path in its direction for the choice that the sprayer holds for it. -/

namespace DispatchProof.OnSpec

open Aeneas Aeneas.Std Result RustTime DaysExecutor DispatchSpec EventProof FelProof FelProof.Live
open SprayProof SpraySpec
open Model Completion SwitchArm Assembly Start
open HostArm (decodes sprays pathsOf)
open StoreProof (StoreInv)

variable {HeapT M A Y : Type} {im : image.SimulationImage} {plan : spray.SprayImage}

variable {r : Setting HeapT M A Y}

/-- **The path of the run for a stored packet is the path in its direction for the choice that the sprayer holds for it**, in each mode.
    The numerical bound applies to plain path numbers. A PLB label uses the key for the packet's direction. -/
theorem path_of_choice (on : r.SPRAY = true) (woven : Woven r.net plan) (has : r.net.spray = some plan) {y : Rust} {t : MachineState Rows}
    (after : Synced r.image r.shape y t) {packet : image.PacketDescriptor} {e : StoreSpec.Entry image.PacketDescriptor}
    (stored : SwitchArm.packets y packet.id.val = some e) (alike : Alike e.descriptor packet) (sprayed : sprays r.net packet = true)
    {value : U32} (drawn : drawnFor y packet.id = some value) (low : ∀ g m, entryOf plan packet.flow = some g → ways plan g = ok m → g.plb = none →
      plan.config.mode = .Random ∨ plan.config.mode = .Permute ∨ plan.config.mode = .Adaptive → value.val < m.val) :
    ∃ g way, entryOf plan packet.flow = some g ∧ (plan.config.mode ≠ .Adaptive → pathsOf r.values.chosen packet.id = some way) ∧ Routes r.net plan g value (HostArm.forward packet.kind) way := by
  have still := (during_of_sync after).still
  obtain ⟨g, way, entry, run, routes⟩ := path_exists woven has still sprayed drawn low
  exact ⟨g, way, entry, fun off => fixed_path on (ordinary_mode has off) after stored alike run, routes⟩

end DispatchProof.OnSpec
