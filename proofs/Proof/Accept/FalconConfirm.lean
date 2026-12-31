import Proof.Accept.FalconDelivery

/-! # The receiver can now acknowledge all three packets -/

open Aeneas Aeneas.Std Result RustTime DaysExecutor DispatchSpec EventProof FelProof FelProof.Live FelProof.Live.Lists
open DispatchProof Model Completion SwitchArm Assembly Start
open HostArm (kindOf pathsOf)
open DispatchProof.Small DispatchProof.Accept

namespace DispatchProof.Accept.Falcon

attribute [local congr] lazy
set_option maxHeartbeats 8000000
set_option maxRecDepth 20000

/-- Normalize the mask of a contiguous prefix after the gap closes. -/
simproc_decl closedWord ((⟨_⟩ : UScalar .U64)) := closed
attribute [scoped simp] closedWord

driver_step e80 true false trimming ← e79
driver_step e81 true false trimming ← e80
driver_step e82 true false trimming ← e81

falcon_steps confirming from e79 through e80 e81 e82

end DispatchProof.Accept.Falcon
