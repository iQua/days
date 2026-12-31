import Proof.Accept.FalconSend

/-! # Three switches carry packet zero -/

open Aeneas Aeneas.Std Result RustTime DaysExecutor DispatchSpec EventProof FelProof FelProof.Live FelProof.Live.Lists
open DispatchProof Model Completion SwitchArm Assembly Start
open HostArm (kindOf pathsOf)
open DispatchProof.Small DispatchProof.Accept

namespace DispatchProof.Accept.Falcon

attribute [local congr] lazy
set_option maxHeartbeats 8000000
set_option maxRecDepth 20000

driver_step e04 true false trimming ← e03
driver_step e05 true false trimming ← e04
driver_step e06 true false trimming ← e05
driver_step e07 true false trimming ← e06
driver_step e08 true false trimming ← e07
driver_step e09 true false trimming ← e08
driver_step e10 true false trimming ← e09
driver_step e11 true false trimming ← e10
driver_step e12 true false trimming ← e11

falcon_steps forwarding from e03 through e04 e05 e06 e07 e08 e09 e10 e11 e12

end DispatchProof.Accept.Falcon
