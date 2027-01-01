import Proof.Round.Adaptive.Pick
import Proof.Round.Adaptive.Receive

/-! The first arrival selects the second uplink. -/

open Aeneas Aeneas.Std Result RustTime DaysExecutor DispatchSpec EventProof FelProof FelProof.Live FelProof.Live.Lists
open DispatchProof Model Completion SwitchArm Assembly Start
open HostArm (kindOf pathsOf)
open DispatchProof.Small DispatchProof.Accept

namespace DispatchProof.Accept.Adaptive.Whole

open scoped DispatchProof.Accept.SprayTcp.Whole

attribute [local congr] lazy
set_option maxHeartbeats 1500000
set_option maxRecDepth 20000

evaluation six.time := fel.ScalarFutureEvents.peek_min_time_ns heap timers Lists.storage five.out
  using [five.out, heap, timers, Lists.storage, drain_lit]
evaluation six.popped := fel.ScalarFutureEvents.pop_hot heap timers Lists.storage five.out
  using [five.out, heap, timers, Lists.storage, drain_lit]
literal six.event := eventOf six.popped
evaluation six.target := scalar.dispatch_target compiled.nodes.deref six.event using [six.event]
literal six.node := (targetOf six.target).1
literal six.handler := (targetOf six.target).2

evaluation six.queued := scalar.switch.TransitionState.switch_remote_arrival false true false pick.2 leaf six.event
    (alloc.vec.Vec.new _) using [pick, leaf, six.event, Array.to_slice_mut, Array.to_slice, Array.empty, Array.from_slice]
literal six.after := six.queued.2.1
literal six.children := six.queued.2.2

theorem six.shown_eq : scalar.ScalarRun.Insts.Days_executorScalarScalarDispatch.dispatch_into
    (HPCC := false) (SPRAY := true) (SWIFT := false) (TRIM_OR_DEPARTURE := false)
    five.state six.node six.handler six.event five.children = ok (.Ok (), six.after, six.children) :=
  dispatch (a := six.event) (n := leaf) (w := pick.2) pick_eq six.queued_eq

evaluation six.taken := scalar.ScalarRun.Insts.Days_executorScalarScalarDispatch.take_timers_into
    (HPCC := false) (SPRAY := true) (SWIFT := false) (TRIM_OR_DEPARTURE := false)
    six.after five.requests using [six.after, five.requests]
literal six.state := six.taken.1
literal six.requests := six.taken.2
literal six.rest := six.popped.2
evaluation six.out := drained six.rest six.children.val using
  [drained, added, six.rest, six.children, heap, timers, Lists.storage, drain_lit, place_cons, place_nil, Lists.same, Lists.copy]

end DispatchProof.Accept.Adaptive.Whole
