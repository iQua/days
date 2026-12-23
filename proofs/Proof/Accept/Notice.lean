import Proof.Accept.Together
import Proof.Accept.Images.Notice

/-! # The image Notice meets the premises about the image

`image_premises` is the theorem. The image is that of [Notice.toml](../../../tests/accept/Notice.toml). -/

open Aeneas Aeneas.Std Result RustTime DaysExecutor DispatchSpec EventProof FelProof FelProof.Live
open DispatchProof Model Completion SwitchArm Assembly Start
open HostArm (kindOf pathsOf)
open DispatchProof.Small DispatchProof.Accept

namespace DispatchProof.Accept.Notice

attribute [local congr] lazy
set_option maxHeartbeats 4000000

list_premises
table_premises 12#u64
path_premises
walk_premises
asked_premises
transport_premises false
staging_premise
all_premises false

end DispatchProof.Accept.Notice
