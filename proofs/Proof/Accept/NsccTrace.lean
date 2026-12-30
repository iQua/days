import Proof.Accept.NsccFinish
import Proof.Accept.NsccRun

/-! # The complete NSCC execution through the image stop -/

open Aeneas Aeneas.Std Result RustTime DaysExecutor DispatchSpec EventProof FelProof FelProof.Live FelProof.Live.Lists
open DispatchProof Model Completion SwitchArm Assembly Start
open HostArm (kindOf pathsOf)
open DispatchProof.Small DispatchProof.Accept

namespace DispatchProof.Accept.Nscc

attribute [local congr] lazy
set_option maxHeartbeats 8000000
set_option maxRecDepth 20000

evaluation next := fel.ScalarFutureEvents.peek_min_time_ns heap timers Lists.storage e98.out using
  [e98.out, heap, timers, Lists.storage, drain_lit]

/-- The calls in order, from the initial pacing timers. -/
noncomputable def visits : List (Visit L L State) :=
  sending.log ++
    ingress.log ++
    bottleneck.log ++
    forwarding.log ++
    answering.log ++
    plainReply.log ++
    outOfOrder.log ++
    returning.log ++
    repairing.log ++
    hearing.log ++
    receiving.log ++
    finishing.log ++ []

theorem complete (marks : Mark) : Ran (TRIM := true) false compiled 10001#u64 marks start.out start.state
    (alloc.vec.Vec.new _) (alloc.vec.Vec.new _) visits e98.out e98.state :=
  sending.ran <|
    ingress.ran <|
    bottleneck.ran <|
    forwarding.ran <|
    answering.ran <|
    plainReply.ran <|
    outOfOrder.ran <|
    returning.ran <|
    repairing.ran <|
    hearing.ran <|
    receiving.ran <|
    finishing.ran <|
    .stop next_eq (by decide)

/-- Both retransmission timers were removed. No further event is pending. -/
theorem empty : next = none := rfl

/-- A history of every step, with all image checks and calls discharged. -/
theorem nscc_trace :
    let r := (launch (TRIM := true) false compiled 10001#u64 start.state visits).setting
    ∃ before frames after,
      Execution (containers (marking compiled start.state visits)) (driver (TRIM := true) false compiled 10001#u64)
        r.image (pinned (Dispatched (bodies r)) origin) r.shape
        start.out before start.state () e98.out e98.state visits frames after ∧ frames.length = 98 ∧
      Ledger.Sees HostArm.kindOf (Completion.ledger e98.state) (observe after) ∧
      ∃ s n, source.Found s n ∧ OnSpec.Nscc.Whole r false (source.pair s n) before (source.first s n) frames after :=
  on_spec complete

end DispatchProof.Accept.Nscc
