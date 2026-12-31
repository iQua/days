import Proof.Accept.FalconLoss

/-! # Forwarding packet two past the gap -/

open Aeneas Aeneas.Std Result RustTime DaysExecutor DispatchSpec EventProof FelProof FelProof.Live FelProof.Live.Lists
open DispatchProof Model Completion SwitchArm Assembly Start
open HostArm (kindOf pathsOf)
open DispatchProof.Small DispatchProof.Accept

namespace DispatchProof.Accept.Falcon

attribute [local congr] lazy
set_option maxHeartbeats 8000000
set_option maxRecDepth 20000

driver_step e43 true false trimming ← e42
driver_step e44 true false trimming ← e43
driver_step e45 true false trimming ← e44
driver_step e46 true false trimming ← e45
driver_step e47 true false trimming ← e46
driver_step e48 true false trimming ← e47
driver_step e49 true false trimming ← e48
driver_step e50 true false trimming ← e49
driver_step e51 true false trimming ← e50
driver_step e52 true false trimming ← e51
driver_step e53 true false trimming ← e52
driver_step e54 true false trimming ← e53
driver_step e55 true false trimming ← e54

falcon_steps overtaking from e42 through e43 e44 e45 e46 e47 e48 e49 e50 e51 e52 e53 e54 e55

end DispatchProof.Accept.Falcon
