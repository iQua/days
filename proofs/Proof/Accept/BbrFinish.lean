import Proof.Accept.BbrSixth

/-! # The last ACK ends the flow -/

open Aeneas Aeneas.Std Result RustTime DaysExecutor DispatchSpec EventProof FelProof FelProof.Live FelProof.Live.Lists
open DispatchProof Model Completion SwitchArm Assembly Start
open HostArm (kindOf pathsOf)
open DispatchProof.Small DispatchProof.Accept

namespace DispatchProof.Accept.Bbr

attribute [local congr] lazy
set_option maxHeartbeats 8000000
set_option maxRecDepth 20000

driver_step e108 false false trimming ← e107
driver_step e109 false false trimming ← e108
driver_step e110 false false trimming ← e109
driver_step e111 false false trimming ← e110
driver_step e112 false false trimming ← e111
driver_step e113 false false trimming ← e112
driver_step e114 false false trimming ← e113
driver_step e115 false false trimming ← e114
driver_step e116 false false trimming ← e115
driver_step e117 false false trimming ← e116
driver_step e118 false false trimming ← e117
driver_step e119 false false trimming retiring ← e118

driver_steps finishing false 200001#u64 from e107 through e108 e109 e110 e111 e112 e113 e114 e115 e116 e117 e118 e119

end DispatchProof.Accept.Bbr
