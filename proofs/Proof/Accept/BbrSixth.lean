import Proof.Accept.BbrFifth

/-! # The repaired segment reaches the receiver -/

open Aeneas Aeneas.Std Result RustTime DaysExecutor DispatchSpec EventProof FelProof FelProof.Live FelProof.Live.Lists
open DispatchProof Model Completion SwitchArm Assembly Start
open HostArm (kindOf pathsOf)
open DispatchProof.Small DispatchProof.Accept

namespace DispatchProof.Accept.Bbr

attribute [local congr] lazy
set_option maxHeartbeats 8000000
set_option maxRecDepth 20000

driver_step e096 false false trimming ← e095
driver_step e097 false false trimming ← e096
driver_step e098 false false trimming ← e097
driver_step e099 false false trimming ← e098
driver_step e100 false false trimming ← e099
driver_step e101 false false trimming ← e100
driver_step e102 false false trimming ← e101
driver_step e103 false false trimming ← e102
driver_step e104 false false trimming ← e103
driver_step e105 false false trimming ← e104
driver_step e106 false false trimming ← e105
driver_step e107 false false trimming ← e106

driver_steps sixth false 200001#u64 from e095 through e096 e097 e098 e099 e100 e101 e102 e103 e104 e105 e106 e107

end DispatchProof.Accept.Bbr
