import Proof.Accept.NsccProgress

/-! # The second data packet and the first switch arrivals -/

open Aeneas Aeneas.Std Result RustTime DaysExecutor DispatchSpec EventProof FelProof FelProof.Live FelProof.Live.Lists
open DispatchProof Model Completion SwitchArm Assembly Start
open HostArm (kindOf pathsOf)
open DispatchProof.Small DispatchProof.Accept

namespace DispatchProof.Accept.Nscc

attribute [local congr] lazy
set_option maxHeartbeats 8000000
set_option maxRecDepth 20000

driver_step e05 false false trimming ← four
driver_step e06 false false trimming ← e05
driver_step e07 false false trimming ← e06
driver_step e08 false false trimming ← e07
driver_step e09 false false trimming ← e08
driver_step e10 false false trimming ← e09

nscc_steps ingress from four through e05 e06 e07 e08 e09 e10

end DispatchProof.Accept.Nscc
