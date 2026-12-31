import Proof.Accept.FalconHeard

/-! # Two more Falcon frames and one competing frame -/

open Aeneas Aeneas.Std Result RustTime DaysExecutor DispatchSpec EventProof FelProof FelProof.Live FelProof.Live.Lists
open DispatchProof Model Completion SwitchArm Assembly Start
open HostArm (kindOf pathsOf)
open DispatchProof.Small DispatchProof.Accept

namespace DispatchProof.Accept.Falcon

attribute [local congr] lazy
set_option maxHeartbeats 8000000
set_option maxRecDepth 20000

driver_step e27 true false trimming ← e26
driver_step e28 true false trimming ← e27
driver_step e29 true false trimming ← e28
driver_step e30 true false trimming ← e29
driver_step e31 true false trimming ← e30

falcon_steps sendingMore from e26 through e27 e28 e29 e30 e31

end DispatchProof.Accept.Falcon
