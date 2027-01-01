import Proof.Round.SprayTcp.One
import Proof.Round.SprayTcp.Workers0

/-! # The first event of the host in the sprayed run

The worker of the host draws the path choices of the first two packets, as the serial engine does. -/

open Aeneas Aeneas.Std Result RustTime DaysExecutor DispatchSpec EventProof FelProof FelProof.Live FelProof.Live.Lists
open DispatchProof Model Completion SwitchArm Assembly Start
open HostArm (kindOf pathsOf)
open DispatchProof.Small DispatchProof.Accept

namespace DispatchProof.Accept.SprayTcp.Whole

attribute [local congr] lazy
set_option maxHeartbeats 8000000
set_option maxRecDepth 20000

evaluation first.shown := scalar.TransitionState.dispatch_selected false true false local0 one.node one.handler one.event (alloc.vec.Vec.new _) none
  using [local0, one.node, one.handler, one.event]
literal first.after := first.shown.2.1
literal first.children := first.shown.2.2.1
evaluation first.taken := scalar.ScalarRun.Insts.Days_executorScalarScalarDispatch.take_timers_into
    (HPCC := false) (SPRAY := true) (SWIFT := false) (TRIM_OR_DEPARTURE := false) first.after start.requests
  using [first.after, start.requests]
literal first.state := first.taken.1

end DispatchProof.Accept.SprayTcp.Whole
