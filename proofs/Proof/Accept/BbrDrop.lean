import Proof.Accept.BbrDepart

/-! # The port with one place loses the first packet of the flow -/

open Aeneas Aeneas.Std Result RustTime DaysExecutor DispatchSpec EventProof FelProof FelProof.Live FelProof.Live.Lists
open DispatchProof Model Completion SwitchArm Assembly Start
open HostArm (kindOf pathsOf)
open DispatchProof.Small DispatchProof.Accept

namespace DispatchProof.Accept.Bbr

attribute [local congr] lazy
set_option maxHeartbeats 8000000
set_option maxRecDepth 20000

driver_step e011 false false trimming ← e010
driver_step e012 false false trimming ← e011
driver_step e013 false false trimming ← e012
driver_step e014 false false trimming ← e013
driver_step e015 false false trimming ← e014
driver_step e016 false false trimming ← e015
driver_step e017 false false trimming ← e016
driver_step e018 false false trimming ← e017
driver_step e019 false false trimming ← e018
driver_step e020 false false trimming ← e019
driver_step e021 false false trimming ← e020
driver_step e022 false false trimming ← e021
driver_step e023 false false trimming ← e022
driver_step e024 false false trimming ← e023

driver_steps dropping false 200001#u64 from e010 through e011 e012 e013 e014 e015 e016 e017 e018 e019 e020 e021 e022 e023 e024

end DispatchProof.Accept.Bbr
