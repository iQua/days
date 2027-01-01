import Proof.Dispatch.OnSpec.StageWaits
import Proof.Dispatch.OnSpec.AdaptiveTraffic
import Proof.Dispatch.AdaptiveFlows

/-! # What the validator checks of the senders and receivers

The theorems about the steps of a run need more of the image than the theorem about the run does: each sender, each receiver and
each stage starts in a state of its specification (`HostsStart`). `Checked` adds what the runs with HPCC and with Swift need of their
receivers. -/

namespace DispatchProof.OnSpec

open Aeneas Aeneas.Std Result RustTime
open HostArm (Staffed)

/-- **The checks of the validator hold for the senders and receivers of the image.** [ASSUMPTIONS.md](../ASSUMPTIONS.md) says
    for each field what the shipped code checks, and what only the compiler guarantees. -/
structure Checked (im : image.SimulationImage) : Prop extends HostsStart im where
  hpcc : scalar.image_has_hpcc im = ok true → HpccChecked im
  /-- Flows on links use the fabric. Initial feedback has a rank when it travels. -/
  fabric : ∀ plan, im.spray = some plan → plan.config.mode = .Adaptive →
    AdaptiveArm.UsesFabric im plan ∧ (scalar.image_has_hpcc im = ok false → ∀ q ∈ im.initial_packets.val, Adaptive.Eligible q)
  /-- Each Swift receiver starts in a valid state (`Vetted.rings`). -/
  rings : ∀ s ∈ im.host_states.val, ∀ r ∈ (HostArm.receiversOf s).swift, SwiftProof.RingInv r

/-- `Startable` for an image without stages. -/
theorem Startable.flat {im : image.SimulationImage} (none' : ∀ s ∈ im.host_states.val, ∀ o ∈ s.stages.val, o = none) : Startable im := by
  have off : ∀ s ∈ im.host_states.val, ∀ (p : Nat) (r : image.CollectiveStage), s.stages.val[p]? ≠ some (some r) :=
    fun s mem p r at' => by cases none' s mem _ (List.mem_of_getElem? at')
  exact {
    joined := ⟨fun s mem p r at' => absurd at' (off s mem p r), fun s mem p r at' => absurd at' (off s mem p r)⟩
    staffed := ⟨fun s mem _ _ _ _ _ at' => absurd at' (off s mem _ _)⟩
    within := fun s mem p r at' => absurd at' (off s mem p r)
    unsent := fun _ _ _ s mem _ _ ⟨r, at', _⟩ => absurd at' (off s mem _ r) }

end DispatchProof.OnSpec
