import Proof.Accept.Together
import Proof.Dispatch.OnSpec.StageSourceImage
import Proof.Dispatch.OnSpec.StageWitness
import Proof.Dispatch.OnSpec.StageSourceIds

/-! # A compiled image meets the premises about constant sources in an image with stages

The compiler makes the image of [StageSourceImage.lean](StageSourceImage.lean) from the configuration there: the host 0 has a constant source and a
compute stage. The validator accepts it, and `sourcing_run` says without a premise about the image what `shipped_sourcing` says of its runs. The last
theorem shows why `ConstantsAll` asks only for the places without a stage: the compute stage fails `constant_shape`. -/

open Aeneas Aeneas.Std Result RustTime DaysExecutor DispatchSpec EventProof FelProof FelProof.Live
open DispatchProof Model Completion SwitchArm Assembly Start
open HostArm (kindOf pathsOf)
open DispatchProof.Small DispatchProof.Accept

namespace DispatchProof.Accept.StageSource
open DispatchProof.OnSpec

attribute [local congr] lazy
attribute [local simp] compiled nodes hosts switches flows packets links channels events
set_option maxHeartbeats 4000000

list_premises
extra_premises
answered_premise
table_premises 6#u64
notes_premise
path_premises
asked_premises
transport_premises false
staging_premise
/-- **The validator accepted the image.** -/
theorem image_accepted : ∃ last, Accepted false false false compiled last := by accepted

/-- **`shipped_sourcing` for the image**, with no premise about the image. -/
theorem sourcing_run {HeapT M A Y : Type} [Ord M] {c : Containers HeapT M A} {d : Driver A Rust Y} {sides : Start.Sides} {x final : Rust}
    {log : List (Visit HeapT M Rust)} {mode : scalar.ObservationMode} (start : Start.Starts compiled mode x)
    {t : DispatchProof.Tables d (Start.first false false c d sides compiled x log).setting.image}
    (o : Driven (Start.first false false c d sides compiled x log).setting t) {q last : Queue HeapT M} {before after : MachineState Rows} {y : Y}
    {frames : List (Frame Rows)} (init : InitialMachine (Start.first false false c d sides compiled x log).setting.image before)
    (run : let r := (Start.first false false c d sides compiled x log).setting
      Execution c d r.image (pinned (Dispatched (bodies r)) origin) r.shape q before x y last final log frames after) :
    ∀ f ∈ frames, Sourcing compiled f.node f.input f.parent := by
  obtain ⟨_, a⟩ := image_accepted
  have checks := a.checked
  exact shipped_sourcing a.premises.1 checks.recovery checks.stages checks.constants checks.silent checks.numbered start o init run

/-- **The condition on the place is needed.** The compute stage is stored as a constant source, and it fails the check of a source. -/
theorem stage_refused : ∃ g c, hosts[0].generators.val[1]? = some g ∧ g.kind = .Constant c ∧ validate.source.constant_shape c ≠ ok (.Ok ()) := by
  refine ⟨_, _, rfl, rfl, ?_⟩
  evaluate []

end DispatchProof.Accept.StageSource
