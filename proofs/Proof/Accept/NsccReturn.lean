import Proof.Accept.NsccAck

/-! # The three replies on their return paths -/

open Aeneas Aeneas.Std Result RustTime DaysExecutor DispatchSpec EventProof FelProof FelProof.Live FelProof.Live.Lists
open DispatchProof Model Completion SwitchArm Assembly Start
open HostArm (kindOf pathsOf)
open DispatchProof.Small DispatchProof.Accept

namespace DispatchProof.Accept.Nscc

attribute [local congr] lazy
set_option maxHeartbeats 8000000
set_option maxRecDepth 20000

driver_step e54 false false trimming ← e53
driver_step e55 false false trimming ← e54
driver_step e56 false false trimming ← e55
driver_step e57 false false trimming ← e56
driver_step e58 false false trimming ← e57
driver_step e59 false false trimming ← e58
driver_step e60 false false trimming ← e59
driver_step e61 false false trimming ← e60
driver_step e62 false false trimming ← e61
driver_step e63 false false trimming ← e62
driver_step e64 false false trimming ← e63
driver_step e65 false false trimming ← e64

nscc_steps returning from e53 through e54 e55 e56 e57 e58 e59 e60 e61 e62 e63 e64 e65

end DispatchProof.Accept.Nscc
