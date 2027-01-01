import Proof.Round.SprayTcp.Draw

/-! # The start of the sprayed run

The state of the serial engine and its queue, as the shipped code returns them. -/

open Aeneas Aeneas.Std Result RustTime DaysExecutor DispatchSpec EventProof FelProof FelProof.Live FelProof.Live.Lists
open DispatchProof Model Completion SwitchArm Assembly Start
open HostArm (kindOf pathsOf)
open DispatchProof.Small DispatchProof.Accept

namespace DispatchProof.Accept.SprayTcp.Whole

attribute [local congr] lazy
set_option maxHeartbeats 8000000
set_option maxRecDepth 20000

evaluation start.state := started compiled using [started, caches_lit, flows_lit, memory_lit, core.default.DefaultBool.default]
evaluation start.out := loaded compiled using [loaded, heap, timers, Lists.storage, drain_lit, place_cons, place_nil, Lists.same, Lists.copy]
literal start.children := (alloc.vec.Vec.new _ : Children)
literal start.requests := (alloc.vec.Vec.new _ : Timers)

/-- The initial packet is resident, but no packet has a path before the first call. -/
theorem start.undrawn (p : event.PayloadId) : drawnFor start.state p = none := rfl

end DispatchProof.Accept.SprayTcp.Whole
