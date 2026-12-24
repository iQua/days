import Proof.Round.SwiftRun.First

/-! # The first step of the run with Swift

The pacing timer of the Swift sender emits the first packet and arms the retransmission timer. -/

open Aeneas Aeneas.Std Result RustTime DaysExecutor DispatchSpec EventProof FelProof FelProof.Live FelProof.Live.Lists
open DispatchProof Model Completion SwitchArm Assembly Start
open DispatchProof.Small DispatchProof.Accept

namespace DispatchProof.Accept.Swift.Whole

attribute [local congr] lazy
set_option maxHeartbeats 8000000
set_option maxRecDepth 20000

driver_step one true false ← start

end DispatchProof.Accept.Swift.Whole
