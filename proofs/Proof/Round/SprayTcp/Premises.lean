import Proof.Round.SprayTcp.Names
import Proof.Accept.Sprayed

/-! # The premises about the image of the sprayed run

What the validator checks for the image `SprayShort`. -/

open Aeneas Aeneas.Std Result RustTime DaysExecutor DispatchSpec EventProof FelProof FelProof.Live
open DispatchProof Model Completion SwitchArm Assembly Start
open HostArm (kindOf pathsOf)
open DispatchProof.Small DispatchProof.Accept

namespace DispatchProof.Accept.SprayTcp.Whole

attribute [local congr] lazy
set_option maxHeartbeats 4000000

list_premises
extra_premises
answered_premise
table_premises 12#u64
path_premises
transport_premises false
spray_premises
sender_premises
durations_premise

end DispatchProof.Accept.SprayTcp.Whole
