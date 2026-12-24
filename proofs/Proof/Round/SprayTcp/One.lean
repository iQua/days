import Proof.Round.SprayTcp.First

/-! # The first step of the sprayed run

The source of the flow hands over its first two packets. The host draws the path choice of both. -/

open Aeneas Aeneas.Std Result RustTime DaysExecutor DispatchSpec EventProof FelProof FelProof.Live FelProof.Live.Lists
open DispatchProof Model Completion SwitchArm Assembly Start
open HostArm (kindOf pathsOf)
open DispatchProof.Small DispatchProof.Accept

namespace DispatchProof.Accept.SprayTcp.Whole

attribute [local congr] lazy
set_option maxHeartbeats 8000000
set_option maxRecDepth 20000

driver_step one false false spraying ← start

end DispatchProof.Accept.SprayTcp.Whole
