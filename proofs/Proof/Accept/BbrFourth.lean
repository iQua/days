import Proof.Accept.BbrThird

/-! # The receiver reports both, and the sender hears the first report -/

open Aeneas Aeneas.Std Result RustTime DaysExecutor DispatchSpec EventProof FelProof FelProof.Live FelProof.Live.Lists
open DispatchProof Model Completion SwitchArm Assembly Start
open HostArm (kindOf pathsOf)
open DispatchProof.Small DispatchProof.Accept

namespace DispatchProof.Accept.Bbr

attribute [local congr] lazy
set_option maxHeartbeats 8000000
set_option maxRecDepth 20000

driver_step e067 false false trimming ← e066
driver_step e068 false false trimming ← e067
driver_step e069 false false trimming ← e068
driver_step e070 false false trimming ← e069
driver_step e071 false false trimming ← e070
driver_step e072 false false trimming ← e071
driver_step e073 false false trimming ← e072
driver_step e074 false false trimming ← e073
driver_step e075 false false trimming ← e074
driver_step e076 false false trimming ← e075
driver_step e077 false false trimming ← e076
driver_step e078 false false trimming ← e077
driver_step e079 false false trimming ← e078
driver_step e080 false false trimming ← e079
driver_step e081 false false trimming ← e080
driver_step e082 false false trimming ← e081

driver_steps fourth false 200001#u64 from e066 through e067 e068 e069 e070 e071 e072 e073 e074 e075 e076 e077 e078 e079 e080 e081 e082

end DispatchProof.Accept.Bbr
