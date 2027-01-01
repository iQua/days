import Proof.Round.SwiftRun.Workers
import Proof.Round.SwiftRun.One

/-! # The first event of the host in the run with Swift

The worker of the host handles the pacing timer of the Swift sender with the shipped handler. The state is the one of the worker. -/

open Aeneas Aeneas.Std Result RustTime
open DispatchProof Start
open DispatchProof.Small DispatchProof.Accept

namespace DispatchProof.Accept.Swift.Whole

attribute [local congr] lazy
set_option maxHeartbeats 8000000
set_option maxRecDepth 20000

evaluation first.shown := scalar.TransitionState.dispatch_swift_selected false false local0 one.node one.handler one.event (alloc.vec.Vec.new _)
  using [local0, one.node, one.handler, one.event]
literal first.after := first.shown.2.1
literal first.children := first.shown.2.2

end DispatchProof.Accept.Swift.Whole
