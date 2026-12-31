import Proof.Accept.FalconResend

/-! # The repair reaches the last link -/

open Aeneas Aeneas.Std Result RustTime DaysExecutor DispatchSpec EventProof FelProof FelProof.Live FelProof.Live.Lists
open DispatchProof Model Completion SwitchArm Assembly Start
open HostArm (kindOf pathsOf)
open DispatchProof.Small DispatchProof.Accept

namespace DispatchProof.Accept.Falcon

attribute [local congr] lazy
set_option maxHeartbeats 8000000
set_option maxRecDepth 20000

driver_step e71 true false trimming ← e70
driver_step e72 true false trimming ← e71
driver_step e73 true false trimming ← e72
driver_step e74 true false trimming ← e73
driver_step e75 true false trimming ← e74
driver_step e76 true false trimming ← e75
driver_step e77 true false trimming ← e76
driver_step e78 true false trimming ← e77
driver_step e79 true false trimming ← e78

falcon_steps delivering from e70 through e71 e72 e73 e74 e75 e76 e77 e78 e79

end DispatchProof.Accept.Falcon
