import Proof.Round.RenoFirst

/-! # The second event of the host before the first horizon

The worker of the host starts to send the first packet. The packet goes to the switch port, so the worker hands it over. -/

open Aeneas Aeneas.Std Result RustTime
open DispatchProof Start
open DispatchProof.Small DispatchProof.Accept

namespace DispatchProof.Accept.Reno.Whole

attribute [local congr] lazy
set_option maxHeartbeats 8000000
set_option maxRecDepth 20000

evaluation second.shown := scalar.TransitionState.dispatch_selected false false false first.state two.node two.handler two.event (alloc.vec.Vec.new _) none
  using [first.state, two.node, two.handler, two.event]
literal second.after := second.shown.2.1
literal second.children := second.shown.2.2.1
evaluation second.taken := scalar.ScalarRun.Insts.Days_executorScalarScalarDispatch.take_timers_into (HPCC := false) (SPRAY := false) (SWIFT := false) (TRIM_OR_DEPARTURE := false) second.after start.requests
  using [second.after, start.requests]
literal second.state := second.taken.1
evaluation second.handed := scalar.residency.hand_over StoreProof.shippedStore second.state.packets two.event.payload false using [second.state, two.event, StoreProof.shippedStore]

end DispatchProof.Accept.Reno.Whole
