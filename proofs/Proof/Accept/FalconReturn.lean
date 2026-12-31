import Proof.Accept.FalconReply

/-! # The first ACK crosses the switches -/

open Aeneas Aeneas.Std Result RustTime DaysExecutor DispatchSpec EventProof FelProof FelProof.Live FelProof.Live.Lists
open DispatchProof Model Completion SwitchArm Assembly Start
open HostArm (kindOf pathsOf)
open DispatchProof.Small DispatchProof.Accept

namespace DispatchProof.Accept.Falcon

attribute [local congr] lazy
set_option maxHeartbeats 8000000
set_option maxRecDepth 20000

driver_step e15 true false trimming ← e14

falcon_steps answering from e12 through e13 e14 e15

driver_step e16 true false trimming ← e15
driver_step e17 true false trimming ← e16
driver_step e18 true false trimming ← e17
driver_step e19 true false trimming ← e18
driver_step e20 true false trimming ← e19
driver_step e21 true false trimming ← e20
driver_step e22 true false trimming ← e21
driver_step e23 true false trimming ← e22
driver_step e24 true false trimming ← e23

falcon_steps returning from e15 through e16 e17 e18 e19 e20 e21 e22 e23 e24

end DispatchProof.Accept.Falcon
