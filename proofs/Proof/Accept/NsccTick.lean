import Proof.Accept.NsccPlainTick
import Proof.Accept.NsccChecks

/-! # The NSCC pacing timer in the mixed image -/

open Aeneas Aeneas.Std Result RustTime DaysExecutor DispatchSpec EventProof FelProof FelProof.Live FelProof.Live.Lists
open DispatchProof Model Completion SwitchArm Assembly Start
open HostArm (kindOf pathsOf)
open DispatchProof.Small DispatchProof.Accept

namespace DispatchProof.Accept.Nscc

attribute [local congr] lazy
set_option maxHeartbeats 8000000
set_option maxRecDepth 20000

attribute [local simp] first_mtu
driver_step two false false trimming ← one

end DispatchProof.Accept.Nscc
