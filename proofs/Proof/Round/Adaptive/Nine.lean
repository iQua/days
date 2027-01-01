import Proof.Round.Adaptive.Eight

/-! The leaf completes packet 0. -/

open Aeneas Aeneas.Std Result RustTime DaysExecutor DispatchSpec EventProof FelProof FelProof.Live FelProof.Live.Lists
open DispatchProof Model Completion SwitchArm Assembly Start
open HostArm (kindOf pathsOf)
open DispatchProof.Small DispatchProof.Accept

namespace DispatchProof.Accept.Adaptive.Whole

open scoped DispatchProof.Accept.SprayTcp.Whole

attribute [local congr] lazy
attribute [local simp] Array.to_slice_mut Array.to_slice Array.empty Array.from_slice
set_option maxHeartbeats 8000000
set_option maxRecDepth 20000

driver_step nine false false spraying ← eight

end DispatchProof.Accept.Adaptive.Whole
