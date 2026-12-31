import Proof.Accept.BbrFourth

/-! # The sender hears the second report and sends the lost segment again -/

open Aeneas Aeneas.Std Result RustTime DaysExecutor DispatchSpec EventProof FelProof FelProof.Live FelProof.Live.Lists
open DispatchProof Model Completion SwitchArm Assembly Start
open HostArm (kindOf pathsOf)
open DispatchProof.Small DispatchProof.Accept

namespace DispatchProof.Accept.Bbr

attribute [local congr] lazy
set_option maxHeartbeats 8000000
set_option maxRecDepth 20000

attribute [scoped simp] pure_tc_eq

driver_step e083 false false trimming ← e082
driver_step e084 false false trimming ← e083
driver_step e085 false false trimming ← e084
driver_step e086 false false trimming ← e085
driver_step e087 false false trimming ← e086
driver_step e088 false false trimming ← e087
driver_step e089 false false trimming ← e088
driver_step e090 false false trimming ← e089
driver_step e091 false false trimming ← e090
driver_step e092 false false trimming ← e091
driver_step e093 false false trimming ← e092
driver_step e094 false false trimming ← e093
driver_step e095 false false trimming retiring ← e094

driver_steps fifth false 200001#u64 from e082 through e083 e084 e085 e086 e087 e088 e089 e090 e091 e092 e093 e094 e095

end DispatchProof.Accept.Bbr
