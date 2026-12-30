import Proof.Accept.Sprayed
import Proof.Accept.Images.Spray

/-! # The image Spray is accepted

`image_accepted` is the theorem. The image is that of [Spray.toml](../../../tests/accept/Spray.toml): one flow with selective
recovery whose data packets are sprayed over the two paths of a rail fabric. The image has no data packet yet. -/

open Aeneas Aeneas.Std Result RustTime DaysExecutor DispatchSpec EventProof FelProof FelProof.Live
open DispatchProof Model Completion SwitchArm Assembly Start
open HostArm (kindOf pathsOf)
open DispatchProof.Small DispatchProof.Accept

namespace DispatchProof.Accept.Spray

attribute [local congr] lazy
set_option maxHeartbeats 4000000

list_premises
extra_premises
options_premise
answered_premise
table_premises 12#u64
path_premises
transport_premises false
spray_premises
sender_premises
durations_premise
/-- **The validator accepted the image.** -/
theorem image_accepted : ∃ last, Accepted false true false false compiled last := by accepted_spray

end DispatchProof.Accept.Spray
