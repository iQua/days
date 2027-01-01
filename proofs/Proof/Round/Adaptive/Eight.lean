import Proof.Round.Adaptive.Loads
import Proof.Round.Adaptive.Receive

/-! The second arrival sees the packet in service and selects the first uplink. -/

open Aeneas Aeneas.Std Result RustTime DaysExecutor DispatchSpec EventProof FelProof FelProof.Live FelProof.Live.Lists
open DispatchProof Model Completion SwitchArm Assembly Start
open HostArm (kindOf pathsOf)
open DispatchProof.Small DispatchProof.Accept

namespace DispatchProof.Accept.Adaptive.Whole

open scoped DispatchProof.Accept.SprayTcp.Whole

attribute [local congr] lazy
set_option maxHeartbeats 1500000
set_option maxRecDepth 20000

evaluation pickAgain := scalar.adaptive.TransitionState.adaptive_choice seven.state leaf 6#u64 using [seven.state, leaf]

evaluation eight.time := fel.ScalarFutureEvents.peek_min_time_ns heap timers Lists.storage seven.out
  using [seven.out, heap, timers, Lists.storage, drain_lit]
evaluation eight.popped := fel.ScalarFutureEvents.pop_hot heap timers Lists.storage seven.out
  using [seven.out, heap, timers, Lists.storage, drain_lit]
literal eight.event := eventOf eight.popped
evaluation eight.target := scalar.dispatch_target compiled.nodes.deref eight.event using [eight.event]
literal eight.node := (targetOf eight.target).1
literal eight.handler := (targetOf eight.target).2

evaluation eight.queued := scalar.switch.TransitionState.switch_remote_arrival false true false pickAgain.2 leaf eight.event
    (alloc.vec.Vec.new _) using [pickAgain, leaf, eight.event, Array.to_slice_mut, Array.to_slice, Array.empty, Array.from_slice]
literal eight.after := eight.queued.2.1
literal eight.children := eight.queued.2.2

theorem eight.shown_eq : scalar.ScalarRun.Insts.Days_executorScalarScalarDispatch.dispatch_into
    (HPCC := false) (SPRAY := true) (SWIFT := false) (TRIM_OR_DEPARTURE := false)
    seven.state eight.node eight.handler eight.event seven.children = ok (.Ok (), eight.after, eight.children) :=
  dispatch (a := eight.event) (n := leaf) (w := pickAgain.2) pickAgain_eq eight.queued_eq

evaluation eight.taken := scalar.ScalarRun.Insts.Days_executorScalarScalarDispatch.take_timers_into
    (HPCC := false) (SPRAY := true) (SWIFT := false) (TRIM_OR_DEPARTURE := false)
    eight.after seven.requests using [eight.after, seven.requests]
literal eight.state := eight.taken.1
literal eight.requests := eight.taken.2
literal eight.rest := eight.popped.2
evaluation eight.out := drained eight.rest eight.children.val using
  [drained, added, eight.rest, eight.children, heap, timers, Lists.storage, drain_lit, place_cons, place_nil, Lists.same, Lists.copy]

end DispatchProof.Accept.Adaptive.Whole
