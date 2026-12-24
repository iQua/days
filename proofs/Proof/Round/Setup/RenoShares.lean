import Proof.Accept.RenoWhole
import Proof.Round.Setup.Loader

/-! # The shares of a concrete image

Lean runs the first half of the shipped loader (`share_all`) on the accepted Reno image of [RenoWhole.lean](../../Accept/RenoWhole.lean): it gives the events and the packets of the image to the six LPs. -/

open Aeneas Aeneas.Std Result RustTime FelProof FelProof.Live FelProof.Live.Lists
open DispatchProof Start
open DispatchProof.Small DispatchProof.Accept

namespace DispatchProof.Accept.Reno.Whole

attribute [local congr] lazy
set_option maxHeartbeats 8000000
set_option maxRecDepth 20000

/-- The loader builds every process. -/
abbrev accept : core.ops.function.Fn Unit Usize Bool := reads fun _ => true

def shared : Result (alloc.vec.Vec (cpu.start.Share L L) × U64) := do
  let r ← cpu.start.share_all heap timers accept compiled ()
  match r with
  | .Ok x => ok x
  | .Err _ => fail .panic

evaluation shares := shared using [shared, accept, reads, heap, timers, Lists.storage, drain_lit, place_cons, place_nil, Lists.same, Lists.copy]

end DispatchProof.Accept.Reno.Whole
