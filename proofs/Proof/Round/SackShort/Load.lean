import Proof.Accept.SackShort

/-! # Loading the SACK state and the first event -/

open Aeneas Aeneas.Std Result RustTime DaysExecutor DispatchSpec EventProof FelProof FelProof.Live FelProof.Live.Lists
open DispatchProof Model Completion SwitchArm Assembly Start
open HostArm (kindOf pathsOf)
open DispatchProof.Small DispatchProof.Accept

namespace DispatchProof.Accept.SackShort

attribute [local congr] lazy
set_option maxHeartbeats 8000000
set_option maxRecDepth 20000

attribute [scoped simp] freshSender freshReceiver emptyRanges List.resize
attribute [scoped simp] Aeneas.Std.Array.to_slice_mut Aeneas.Std.Array.to_slice
attribute [scoped simp] Aeneas.Std.Array.empty Aeneas.Std.Array.from_slice

evaluation start.state := started compiled using [started, Cloned.copiedControl, Cloned.copiedTrim, core.ops.deref.DerefBoxInst, alloc.boxed.Box.deref]
evaluation start.out := loaded compiled using [loaded, heap, timers, Lists.storage, drain_lit, place_cons, place_nil, Lists.same, Lists.copy]
literal start.children := (alloc.vec.Vec.new _ : Children)
literal start.requests := (alloc.vec.Vec.new _ : Timers)
end DispatchProof.Accept.SackShort
