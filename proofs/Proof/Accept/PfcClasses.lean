import Proof.Accept.Together
import Proof.Accept.Images.PfcClasses

/-! # The image PfcClasses meets the premises about the image

`image_premises` is the theorem. The image is that of [PfcClasses.toml](../../../tests/accept/PfcClasses.toml). -/

open Aeneas Aeneas.Std Result RustTime DaysExecutor DispatchSpec EventProof FelProof FelProof.Live
open DispatchProof Model Completion SwitchArm Assembly Start
open HostArm (kindOf pathsOf)
open DispatchProof.Small DispatchProof.Accept

namespace DispatchProof.Accept.PfcClasses

attribute [local congr] lazy
set_option maxHeartbeats 4000000

list_premises
table_premises 6#u64
path_premises
walk_premises
asked_premises
transport_premises false
staging_premise
all_premises false

end DispatchProof.Accept.PfcClasses
