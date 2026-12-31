import Proof.Accept.FalconRun
import Proof.Accept.FalconFinish

/-! # A complete accepted run with a loss and an extended ACK -/

open Aeneas Aeneas.Std Result RustTime DaysExecutor DispatchSpec EventProof FelProof FelProof.Live FelProof.Live.Lists
open DispatchProof Model Completion SwitchArm Assembly Start
open HostArm (kindOf pathsOf)
open DispatchProof.Small DispatchProof.Accept

namespace DispatchProof.Accept.Falcon

attribute [local congr] lazy
set_option maxHeartbeats 8000000
set_option maxRecDepth 20000

evaluation next := fel.ScalarFutureEvents.peek_min_time_ns heap timers Lists.storage e92.out using
  [e92.out, heap, timers, Lists.storage, drain_lit]

/-- Every call from the first pacing timer through the final ACK, in driver order. -/
noncomputable def visits : List (Visit L L State) :=
  sending.log ++
    departing.log ++
    forwarding.log ++
    answering.log ++
    returning.log ++
    hearing.log ++
    sendingMore.log ++
    bottleneck.log ++
    overtaking.log ++
    reporting.log ++
    returningBits.log ++
    repairing.log ++
    delivering.log ++
    confirming.log ++
    returningLast.log ++
    finishing.log ++ []

theorem complete (marks : Mark) : Ran (TRIM := true) true compiled 20001#u64 marks start.out start.state
    (alloc.vec.Vec.new _) (alloc.vec.Vec.new _) visits e92.out e92.state :=
  sending.ran <|
    departing.ran <|
    forwarding.ran <|
    answering.ran <|
    returning.ran <|
    hearing.ran <|
    sendingMore.ran <|
    bottleneck.ran <|
    overtaking.ran <|
    reporting.ran <|
    returningBits.ran <|
    repairing.ran <|
    delivering.ran <|
    confirming.ran <|
    returningLast.ran <|
    finishing.ran <|
    .stop next_eq (by decide)

/-- No event remains pending after the last ACK. -/
theorem empty : next = none := rfl

/-- A history of every step, with all image checks and calls discharged. -/
theorem falcon_trace :
    let r := (launch (TRIM := true) true compiled 20001#u64 start.state visits).setting
    ∃ before frames after,
      Execution (containers (marking compiled start.state visits)) (driver (TRIM := true) true compiled 20001#u64)
        r.image (pinned (Dispatched (ranBodies true r)) origin) r.shape
        start.out before start.state () e92.out e92.state visits frames after ∧ frames.length = 92 ∧
      Ledger.Sees HostArm.kindOf (Completion.ledger e92.state) (observe after) ∧
      ∃ z : source.Ends, ∃ k, OnSpec.Falcon.Whole r (z.pair k) before z.first frames after :=
  on_spec complete

end DispatchProof.Accept.Falcon
