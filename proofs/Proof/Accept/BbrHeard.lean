import Proof.Accept.BbrBlock

/-! # The sender hears the block -/

open Aeneas Aeneas.Std Result RustTime DaysExecutor DispatchSpec EventProof FelProof FelProof.Live FelProof.Live.Lists
open DispatchProof Model Completion SwitchArm Assembly Start
open HostArm (kindOf pathsOf)
open DispatchProof.Small DispatchProof.Accept

namespace DispatchProof.Accept.Bbr

attribute [local congr] lazy
set_option maxHeartbeats 8000000
set_option maxRecDepth 20000

driver_step e045 false false trimming ← e044
driver_step e046 false false trimming ← e045
driver_step e047 false false trimming ← e046
driver_step e048 false false trimming ← e047
driver_step e049 false false trimming ← e048
driver_step e050 false false trimming ← e049

driver_steps heard false 200001#u64 from e044 through e045 e046 e047 e048 e049 e050

end DispatchProof.Accept.Bbr
