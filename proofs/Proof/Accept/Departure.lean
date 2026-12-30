import Proof.Accept.Together
import Proof.Accept.Images.Departure

/-! # The image Departure is accepted

`image_accepted` is the theorem. The image is that of [Departure.toml](../../../tests/accept/Departure.toml). -/

open Aeneas Aeneas.Std Result RustTime DaysExecutor DispatchSpec EventProof FelProof FelProof.Live
open DispatchProof Model Completion SwitchArm Assembly Start
open HostArm (kindOf pathsOf)
open DispatchProof.Small DispatchProof.Accept

namespace DispatchProof.Accept.Departure

attribute [local congr] lazy
set_option maxHeartbeats 4000000

list_premises
extra_premises
options_premise
answered_premise
table_premises 14#u64
notes_premise
path_premises
transport_premises false
sender_premises
durations_premise
/-- **The validator accepted the image.** -/
theorem image_accepted : ∃ last, Accepted false false false true compiled last := by accepted

end DispatchProof.Accept.Departure
