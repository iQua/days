import Proof.Accept.Together
import Proof.Accept.Images.StageSource

/-! # A compiled image with a constant source and a stage at the same host

The compiler makes the image of [StageSource.toml](../../../../tests/accept/StageSource.toml): the host 0 has a constant source and a
compute stage. The validator accepts it, so the theorem on accepted images ([RunOnSpec.lean](../../Accept/RunOnSpec.lean)) has a premise that such an
image meets. `stage_refused` shows why `ConstantsAll` asks only for the places without a stage: the compute stage fails
`constant_shape`. -/

open Aeneas Aeneas.Std Result RustTime DaysExecutor DispatchSpec EventProof FelProof FelProof.Live
open DispatchProof Model Completion SwitchArm Assembly Start
open HostArm (kindOf pathsOf)
open DispatchProof.Small DispatchProof.Accept

namespace DispatchProof.Accept.StageSource

attribute [local congr] lazy
set_option maxHeartbeats 4000000

list_premises
extra_premises
options_premise
answered_premise
table_premises 6#u64
notes_premise
path_premises
transport_premises false
sender_premises
durations_premise
/-- **The validator accepted the image.** -/
theorem image_accepted : ∃ last, Accepted false false false false compiled last := by accepted

/-- **The condition on the place is needed.** The compute stage is stored as a constant source, and it fails the check of a source. -/
theorem stage_refused : ∃ g c, hosts[0].generators.val[1]? = some g ∧ g.kind = .Constant c ∧ validate.source.constant_shape c ≠ ok (.Ok ()) := by
  refine ⟨_, _, rfl, rfl, ?_⟩
  evaluate []

end DispatchProof.Accept.StageSource
