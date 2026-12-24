import Proof.Round.Hpcc.Two

/-! # The serial engine with HPCC: the host sends its second packet, and port 3 sends the first one on, with a telemetry record -/

open Aeneas Aeneas.Std Result RustTime DaysExecutor DispatchSpec EventProof FelProof FelProof.Live FelProof.Live.Lists
open DispatchProof Model Completion SwitchArm Assembly Start
open DispatchProof.Small DispatchProof.Accept

namespace DispatchProof.Accept.Hpcc.Whole

attribute [local congr] lazy
set_option maxHeartbeats 40000000
set_option maxRecDepth 20000

serial_step five ← four
serial_step six ← five

end DispatchProof.Accept.Hpcc.Whole
