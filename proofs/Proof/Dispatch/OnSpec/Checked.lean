import Proof.Dispatch.OnSpec.SelectiveSound
import Proof.Dispatch.OnSpec.HpccReceiver
import Proof.Dispatch.OnSpec.StageRate
import Proof.Dispatch.OnSpec.StageSourceIds
import Proof.Dispatch.OnSpec.SwiftSound

/-! # What the validator checks of the senders and receivers

The theorems about the steps of a run need more of the image than the theorem about the run does: each sender and each
receiver starts in a state of its specification, and so does each stage. `Checked` joins these facts, one field for each part of the validator. -/

namespace DispatchProof.OnSpec

open Aeneas Aeneas.Std Result RustTime
open HostArm (Staffed)

/-- **The checks of the validator hold for the senders and receivers of the image.** [ASSUMPTIONS.md](../ASSUMPTIONS.md) says
    for each field what the shipped code checks, and what only the compiler guarantees. -/
structure Checked (im : image.SimulationImage) : Prop where
  recovery : Recovery im
  hpcc : scalar.image_has_hpcc im = ok true → HpccChecked im
  vetted : Vetted im
  constants : ConstantsAll im
  numbered : PacketsApart im
  rates : RatesAll im
  stages : Startable im
  silent : Silent im

/-- `Startable` for an image without stages. -/
theorem Startable.flat {im : image.SimulationImage} (none' : ∀ s ∈ im.host_states.val, ∀ o ∈ s.stages.val, o = none) : Startable im := by
  have off : ∀ s ∈ im.host_states.val, ∀ (p : Nat) (r : image.CollectiveStage), s.stages.val[p]? ≠ some (some r) :=
    fun s mem p r at' => by cases none' s mem _ (List.mem_of_getElem? at')
  exact {
    joined := ⟨fun s mem p r at' => absurd at' (off s mem p r), fun s mem p r at' => absurd at' (off s mem p r)⟩
    staffed := ⟨fun s mem _ _ _ _ _ at' => absurd at' (off s mem _ _)⟩
    within := fun s mem p r at' => absurd at' (off s mem p r)
    idle := fun s mem _ _ ⟨r, at', _⟩ => absurd at' (off s mem _ r)
    unparked := fun s mem _ _ _ ⟨r, at', _⟩ => absurd at' (off s mem _ r)
    unsent := fun _ _ _ s mem _ _ ⟨r, at', _⟩ => absurd at' (off s mem _ r) }

end DispatchProof.OnSpec
