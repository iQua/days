import Proof.Round.SprayTcp.One
import Proof.Round.SprayTcp.Route

/-! # The second step of the sprayed run

The port of the host starts to send the first packet. -/

open Aeneas Aeneas.Std Result RustTime DaysExecutor DispatchSpec EventProof FelProof FelProof.Live FelProof.Live.Lists
open DispatchProof Model Completion SwitchArm Assembly Start
open HostArm (kindOf pathsOf)
open DispatchProof.Small DispatchProof.Accept

namespace DispatchProof.Accept.SprayTcp.Whole

attribute [local congr] lazy
set_option maxHeartbeats 8000000
set_option maxRecDepth 20000

driver_step two false false spraying ← one

end DispatchProof.Accept.SprayTcp.Whole
