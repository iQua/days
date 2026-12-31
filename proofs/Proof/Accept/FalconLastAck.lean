import Proof.Accept.FalconConfirm

/-! # The cumulative ACK crosses the switches -/

open Aeneas Aeneas.Std Result RustTime DaysExecutor DispatchSpec EventProof FelProof FelProof.Live FelProof.Live.Lists
open DispatchProof Model Completion SwitchArm Assembly Start
open HostArm (kindOf pathsOf)
open DispatchProof.Small DispatchProof.Accept

namespace DispatchProof.Accept.Falcon

attribute [local congr] lazy
set_option maxHeartbeats 8000000
set_option maxRecDepth 20000

driver_step e83 true false trimming ← e82
driver_step e84 true false trimming ← e83
driver_step e85 true false trimming ← e84
driver_step e86 true false trimming ← e85
driver_step e87 true false trimming ← e86
driver_step e88 true false trimming ← e87
driver_step e89 true false trimming ← e88
driver_step e90 true false trimming ← e89
driver_step e91 true false trimming ← e90

falcon_steps returningLast from e82 through e83 e84 e85 e86 e87 e88 e89 e90 e91

end DispatchProof.Accept.Falcon
