import Proof.Round.SprayTcp.Workers1

/-! # The path choice of a message enters the worker of the port

The packet of the first message has path 0, and the worker of the port 3 puts this choice into its table. -/

open Aeneas Aeneas.Std Result RustTime DaysExecutor DispatchSpec EventProof FelProof FelProof.Live FelProof.Live.Lists
open DispatchProof Model Completion SwitchArm Assembly Start
open HostArm (kindOf pathsOf)
open DispatchProof.Small DispatchProof.Accept

namespace DispatchProof.Accept.SprayTcp.Whole

attribute [local congr] lazy
set_option maxHeartbeats 8000000
set_option maxRecDepth 20000

evaluation chosen3 := scalar.TransitionState.install_spray_choice local3 0#u64 0#u32 using [local3]

end DispatchProof.Accept.SprayTcp.Whole
