import Proof.Accept.FalconExtended

/-! # The extended ACK and its bitmap reach the last link -/

open Aeneas Aeneas.Std Result RustTime DaysExecutor DispatchSpec EventProof FelProof FelProof.Live FelProof.Live.Lists
open DispatchProof Model Completion SwitchArm Assembly Start
open HostArm (kindOf pathsOf)
open DispatchProof.Small DispatchProof.Accept

namespace DispatchProof.Accept.Falcon

attribute [local congr] lazy
set_option maxHeartbeats 8000000
set_option maxRecDepth 20000

driver_step e59 true false trimming ← e58
driver_step e60 true false trimming ← e59
driver_step e61 true false trimming ← e60
driver_step e62 true false trimming ← e61
driver_step e63 true false trimming ← e62
driver_step e64 true false trimming ← e63
driver_step e65 true false trimming ← e64
driver_step e66 true false trimming ← e65
driver_step e67 true false trimming ← e66

falcon_steps returningBits from e58 through e59 e60 e61 e62 e63 e64 e65 e66 e67

end DispatchProof.Accept.Falcon
