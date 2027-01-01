import Proof.Round.SwiftRun.HostOne
import Proof.Round.SwiftRun.Two

/-! # The second event of the host in the run with Swift

The worker takes the replaced timers of the first event out of its state, and there are none. Then the worker of the host starts to send the first Swift packet and hands it over to the switch port. -/

open Aeneas Aeneas.Std Result RustTime
open DispatchProof Start
open DispatchProof.Small DispatchProof.Accept

namespace DispatchProof.Accept.Swift.Whole

attribute [local congr] lazy
set_option maxHeartbeats 8000000
set_option maxRecDepth 20000

evaluation first.taken := scalar.ScalarRun.Insts.Days_executorScalarScalarDispatch.take_timers_into (HPCC := false) (SPRAY := false) (SWIFT := true) (TRIM_OR_DEPARTURE := false) first.after start.requests
  using [first.after, start.requests]
literal first.state := first.taken.1

evaluation second.shown := scalar.TransitionState.dispatch_swift_selected false false first.state two.node two.handler two.event (alloc.vec.Vec.new _)
  using [first.state, two.node, two.handler, two.event]
literal second.after := second.shown.2.1
literal second.children := second.shown.2.2
evaluation second.taken := scalar.ScalarRun.Insts.Days_executorScalarScalarDispatch.take_timers_into (HPCC := false) (SPRAY := false) (SWIFT := true) (TRIM_OR_DEPARTURE := false) second.after start.requests
  using [second.after, start.requests]
literal second.state := second.taken.1
evaluation second.handed := scalar.residency.hand_over StoreProof.shippedStore second.state.packets 6#u64 false using [second.state, two.event, StoreProof.shippedStore]

end DispatchProof.Accept.Swift.Whole
