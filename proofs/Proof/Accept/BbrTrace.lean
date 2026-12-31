import Proof.Accept.BbrRun
import Proof.Accept.BbrFinish

/-! # A complete run with a loss, reports of SACK and a repair -/

open Aeneas Aeneas.Std Result RustTime DaysExecutor DispatchSpec EventProof FelProof FelProof.Live FelProof.Live.Lists
open DispatchProof Model Completion SwitchArm Assembly Start
open DispatchProof.Small DispatchProof.Accept

namespace DispatchProof.Accept.Bbr

attribute [local congr] lazy
set_option maxHeartbeats 8000000
set_option maxRecDepth 20000

evaluation next := fel.ScalarFutureEvents.peek_min_time_ns heap timers Lists.storage e119.out using [e119.out, heap, timers, Lists.storage, drain_lit]

/-- Every call of the run, in the order of the driver. -/
noncomputable def visits : List (Visit L L State) :=
  departing.log ++ dropping.log ++ second.log ++ block.log ++ heard.log ++ third.log ++ fourth.log ++ fifth.log ++ sixth.log ++ finishing.log ++ []

theorem complete (marks : Mark) : Ran (TRIM := true) false compiled 200001#u64 marks start.out start.state
    (alloc.vec.Vec.new _) (alloc.vec.Vec.new _) visits e119.out e119.state := by
  simp only [visits, List.append_assoc]
  exact departing.ran <| dropping.ran <| second.ran <| block.ran <| heard.ran <| third.ran <| fourth.ran <| fifth.ran <| sixth.ran <| finishing.ran <|
    .stop next_eq (by decide)

/-- No event is left after the last ACK. -/
theorem empty : next = none := rfl

end DispatchProof.Accept.Bbr
