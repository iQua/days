import Proof.Accept.BbrDrop

/-! # The second segment of the flow reaches the receiver -/

open Aeneas Aeneas.Std Result RustTime DaysExecutor DispatchSpec EventProof FelProof FelProof.Live FelProof.Live.Lists
open DispatchProof Model Completion SwitchArm Assembly Start
open HostArm (kindOf pathsOf)
open DispatchProof.Small DispatchProof.Accept

namespace DispatchProof.Accept.Bbr

attribute [local congr] lazy
set_option maxHeartbeats 8000000
set_option maxRecDepth 20000

driver_step e025 false false trimming ← e024
driver_step e026 false false trimming ← e025
driver_step e027 false false trimming ← e026
driver_step e028 false false trimming ← e027
driver_step e029 false false trimming ← e028
driver_step e030 false false trimming ← e029
driver_step e031 false false trimming ← e030
driver_step e032 false false trimming ← e031

driver_steps second false 200001#u64 from e024 through e025 e026 e027 e028 e029 e030 e031 e032

end DispatchProof.Accept.Bbr
