import Proof.Accept.BbrSecond

/-! # The receiver reports the hole with a block of SACK -/

open Aeneas Aeneas.Std Result RustTime DaysExecutor DispatchSpec EventProof FelProof FelProof.Live FelProof.Live.Lists
open DispatchProof Model Completion SwitchArm Assembly Start
open HostArm (kindOf pathsOf)
open DispatchProof.Small DispatchProof.Accept

namespace DispatchProof.Accept.Bbr

attribute [local congr] lazy
set_option maxHeartbeats 8000000
set_option maxRecDepth 20000

driver_step e033 false false trimming ← e032
driver_step e034 false false trimming ← e033
driver_step e035 false false trimming ← e034
driver_step e036 false false trimming ← e035
driver_step e037 false false trimming ← e036
driver_step e038 false false trimming ← e037
driver_step e039 false false trimming ← e038
driver_step e040 false false trimming ← e039
driver_step e041 false false trimming ← e040
driver_step e042 false false trimming ← e041
driver_step e043 false false trimming ← e042
driver_step e044 false false trimming ← e043

driver_steps block false 200001#u64 from e032 through e033 e034 e035 e036 e037 e038 e039 e040 e041 e042 e043 e044

end DispatchProof.Accept.Bbr
