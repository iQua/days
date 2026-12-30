import Proof.Round.SwiftRun.One

/-! # The second step of the run with Swift

The host starts sending the first Swift packet and arms its retransmission timer. -/

open Aeneas Aeneas.Std Result RustTime DaysExecutor DispatchSpec EventProof FelProof FelProof.Live FelProof.Live.Lists
open DispatchProof Model Completion SwitchArm Assembly Start
open DispatchProof.Small DispatchProof.Accept

namespace DispatchProof.Accept.Swift.Whole

attribute [local congr] lazy
set_option maxHeartbeats 8000000
set_option maxRecDepth 20000

driver_step two true false ← one

theorem two.room : records two.rest + two.children.val.length ≤ 100 := by
  simp [records, two.rest, two.children, vec_lit]

end DispatchProof.Accept.Swift.Whole
