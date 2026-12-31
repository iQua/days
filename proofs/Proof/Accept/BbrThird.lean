import Proof.Accept.BbrHeard

/-! # The third and the fourth segment travel -/

open Aeneas Aeneas.Std Result RustTime DaysExecutor DispatchSpec EventProof FelProof FelProof.Live FelProof.Live.Lists
open DispatchProof Model Completion SwitchArm Assembly Start
open HostArm (kindOf pathsOf)
open DispatchProof.Small DispatchProof.Accept

namespace DispatchProof.Accept.Bbr

attribute [local congr] lazy
set_option maxHeartbeats 8000000
set_option maxRecDepth 20000

driver_step e051 false false trimming ← e050
driver_step e052 false false trimming ← e051
driver_step e053 false false trimming ← e052
driver_step e054 false false trimming ← e053
driver_step e055 false false trimming ← e054
driver_step e056 false false trimming ← e055
driver_step e057 false false trimming ← e056
driver_step e058 false false trimming ← e057
driver_step e059 false false trimming ← e058
driver_step e060 false false trimming ← e059
driver_step e061 false false trimming ← e060
driver_step e062 false false trimming ← e061
driver_step e063 false false trimming ← e062
driver_step e064 false false trimming ← e063
driver_step e065 false false trimming ← e064
driver_step e066 false false trimming ← e065

driver_steps third false 200001#u64 from e050 through e051 e052 e053 e054 e055 e056 e057 e058 e059 e060 e061 e062 e063 e064 e065 e066

end DispatchProof.Accept.Bbr
