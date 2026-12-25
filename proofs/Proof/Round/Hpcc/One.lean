import Proof.Round.Hpcc.First
import Proof.Round.Hpcc.Setting

/-! # The serial engine with HPCC: the host builds a packet and starts to send it -/

open Aeneas Aeneas.Std Result RustTime DaysExecutor DispatchSpec EventProof FelProof FelProof.Live FelProof.Live.Lists
open DispatchProof Model Completion SwitchArm Assembly Start
open DispatchProof.Small DispatchProof.Accept

namespace DispatchProof.Accept.Hpcc.Whole

attribute [local congr] lazy
set_option maxHeartbeats 40000000
set_option maxRecDepth 20000

serial_step one ← start
serial_step two ← one

end DispatchProof.Accept.Hpcc.Whole
