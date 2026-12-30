import Proof.Accept.Together
import Proof.Accept.Images.StagesSwift
import Proof.Dispatch.SwiftImageWitness

/-! # A compiled image with stages and a Swift sender

[StagesSwift.toml](../../../../tests/accept/StagesSwift.toml) has a broadcast over three hosts with RoCE, and one Swift flow. The middle
host forwards the data, so its pair waits for them, and the same host has the Swift sender. `image_accepted` says that the validator accepted
the image. A run from it is in [StagesSwiftRun.lean](../../Accept/StagesSwiftRun.lean). -/

open Aeneas Aeneas.Std Result RustTime DaysExecutor DispatchSpec EventProof FelProof FelProof.Live
open DispatchProof Model Completion SwitchArm Assembly Start
open HostArm (kindOf pathsOf)
open DispatchProof.Small DispatchProof.Accept

namespace DispatchProof.Accept.StagesSwift

attribute [local congr] lazy
set_option maxHeartbeats 4000000

list_premises
extra_premises
options_premise
answered_premise
table_premises 10#u64
notes_premise
path_premises
transport_premises false
sender_premises
durations_premise
/-- **The validator accepted the image.** -/
theorem image_accepted : ∃ last, Accepted false false true false compiled last := by accepted

end DispatchProof.Accept.StagesSwift
