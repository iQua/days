import Proof.Accept.FalconDeliver

/-! # The receiver acknowledges packet zero -/

open Aeneas Aeneas.Std Result RustTime DaysExecutor DispatchSpec EventProof FelProof FelProof.Live FelProof.Live.Lists
open DispatchProof Model Completion SwitchArm Assembly Start
open HostArm (kindOf pathsOf)
open DispatchProof.Small DispatchProof.Accept

namespace DispatchProof.Accept.Falcon

attribute [local congr] lazy
set_option maxHeartbeats 8000000
set_option maxRecDepth 20000

/-- Timestamps and flags in a Swift header are packed into a single word. -/
simproc_decl closedAnd ((HAnd.hAnd _ _ : UScalar _)) := closed
simproc_decl closedOr ((HOr.hOr _ _ : UScalar _)) := closed
attribute [scoped simp] closedAnd closedOr

driver_step e14 true false trimming ← e13
end DispatchProof.Accept.Falcon
