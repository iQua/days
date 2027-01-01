import Proof.Round.SackShort.Start

/-! # The worker of the SACK sender handles its two local events

It hands over the first packet for delivery to the next LP. -/

open Aeneas Aeneas.Std Result RustTime
open DispatchProof Start
open DispatchProof.Small DispatchProof.Accept

namespace DispatchProof.Accept.SackShort

attribute [local congr] lazy
set_option maxHeartbeats 8000000
set_option maxRecDepth 20000

evaluation first.shown := scalar.TransitionState.dispatch_selected false false true local0 one.node one.handler one.event (alloc.vec.Vec.new _) none
  using [local0, one.node, one.handler, one.event]
literal first.after := first.shown.2.1
literal first.children := first.shown.2.2.1
evaluation first.taken := scalar.ScalarRun.Insts.Days_executorScalarScalarDispatch.take_timers_into (HPCC := false) (SPRAY := false) (SWIFT := false) (TRIM_OR_DEPARTURE := true) first.after start.requests
  using [first.after, start.requests]
literal first.state := first.taken.1

evaluation second.shown := scalar.TransitionState.dispatch_selected false false true first.state two.node two.handler two.event (alloc.vec.Vec.new _) none
  using [first.state, two.node, two.handler, two.event]
literal second.after := second.shown.2.1
literal second.children := second.shown.2.2.1
evaluation second.taken := scalar.ScalarRun.Insts.Days_executorScalarScalarDispatch.take_timers_into (HPCC := false) (SPRAY := false) (SWIFT := false) (TRIM_OR_DEPARTURE := true) second.after start.requests
  using [second.after, start.requests]
literal second.state := second.taken.1
evaluation second.handed := scalar.residency.hand_over StoreProof.shippedStore second.state.packets two.event.payload false using [second.state, two.event, StoreProof.shippedStore]

end DispatchProof.Accept.SackShort
