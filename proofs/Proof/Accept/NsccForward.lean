import Proof.Accept.NsccTrim

/-! # The high queue sends the cut packet to the last switch -/

open Aeneas Aeneas.Std Result RustTime DaysExecutor DispatchSpec EventProof FelProof FelProof.Live FelProof.Live.Lists
open DispatchProof Model Completion SwitchArm Assembly Start
open HostArm (kindOf pathsOf)
open DispatchProof.Small DispatchProof.Accept

namespace DispatchProof.Accept.Nscc

attribute [local congr] lazy
set_option maxHeartbeats 8000000
set_option maxRecDepth 20000

driver_step e21 false false trimming ← e20
driver_step e22 false false trimming ← e21
driver_step e23 false false trimming ← e22
driver_step e24 false false trimming ← e23
driver_step e25 false false trimming ← e24
driver_step e26 false false trimming ← e25
driver_step e27 false false trimming ← e26
driver_step e28 false false trimming ← e27
driver_step e29 false false trimming ← e28
driver_step e30 false false trimming ← e29
driver_step e31 false false trimming ← e30

nscc_steps forwarding from e20 through e21 e22 e23 e24 e25 e26 e27 e28 e29 e30 e31

end DispatchProof.Accept.Nscc
