import Proof.Round.SprayTcp.Two
import Proof.Round.SprayTcp.HostOne

/-! # The second event of the host in the sprayed run

The worker of the host starts to send the first packet and hands it over. The packet goes to the port of its path choice. -/

open Aeneas Aeneas.Std Result RustTime DaysExecutor DispatchSpec EventProof FelProof FelProof.Live FelProof.Live.Lists
open DispatchProof Model Completion SwitchArm Assembly Start
open HostArm (kindOf pathsOf)
open DispatchProof.Small DispatchProof.Accept

namespace DispatchProof.Accept.SprayTcp.Whole

attribute [local congr] lazy
set_option maxHeartbeats 8000000
set_option maxRecDepth 20000

evaluation second.shown := scalar.TransitionState.dispatch_selected false true false first.state two.node two.handler two.event (alloc.vec.Vec.new _) none
  using [first.state, two.node, two.handler, two.event]
literal second.after := second.shown.2.1
literal second.children := second.shown.2.2.1
evaluation second.taken := scalar.ScalarRun.Insts.Days_executorScalarScalarDispatch.take_timers_into
    (HPCC := false) (SPRAY := true) (SWIFT := false) (TRIM_OR_DEPARTURE := false) second.after start.requests
  using [second.after, start.requests]
literal second.state := second.taken.1
evaluation second.handed := scalar.residency.hand_over StoreProof.shippedStore second.state.packets two.event.payload false using [second.state, two.event, StoreProof.shippedStore]

end DispatchProof.Accept.SprayTcp.Whole
