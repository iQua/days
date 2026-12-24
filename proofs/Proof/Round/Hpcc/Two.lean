import Proof.Round.Hpcc.One

/-! # The serial engine with HPCC: the packet reaches port 3 -/

open Aeneas Aeneas.Std Result RustTime DaysExecutor DispatchSpec EventProof FelProof FelProof.Live FelProof.Live.Lists
open DispatchProof Model Completion SwitchArm Assembly Start
open DispatchProof.Small DispatchProof.Accept

namespace DispatchProof.Accept.Hpcc.Whole

attribute [local congr] lazy
set_option maxHeartbeats 40000000
set_option maxRecDepth 20000

serial_step three ← two
serial_step four ← three

end DispatchProof.Accept.Hpcc.Whole
