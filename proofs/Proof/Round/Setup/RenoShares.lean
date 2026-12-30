import Proof.Accept.RenoWhole
import Proof.Round.Setup.Loader

/-! # The shares of a concrete image

Lean runs `share_all`, the part of the shipped loader that the coordinator calls, on the accepted Reno image of [RenoWhole.lean](../../Accept/RenoWhole.lean): it gives the events and the packets of the image to the six LPs. -/

open Aeneas Aeneas.Std Result RustTime FelProof FelProof.Live FelProof.Live.Lists
open DispatchProof Start
open DispatchProof.Small DispatchProof.Accept

namespace DispatchProof.Accept.Reno.Whole

attribute [local congr] lazy
set_option maxHeartbeats 8000000
set_option maxRecDepth 20000

/-- The coordinator collects the shares of all LPs. -/
abbrev accept : core.ops.function.Fn Unit Usize Bool := reads fun _ => true

/-- What a call returns in `Ok`. -/
def okay {A E : Type} (call : Result (core.result.Result A E)) : Result A := do
  let r ← call
  match r with
  | .Ok x => ok x
  | .Err _ => fail .panic

theorem okay_is {A E : Type} {call : Result (core.result.Result A E)} {x : A} (run : okay call = ok x) : call = ok (.Ok x) := by
  obtain ⟨r, run, same⟩ := Start.bound run
  cases r with
  | Err => simp at same
  | Ok => cases Start.same same; exact run

evaluation shares := okay (cpu.start.share_all heap timers accept compiled ()) using [okay, accept, reads, heap, timers, Lists.storage, drain_lit, place_cons, place_nil, Lists.same, Lists.copy]

/-- The loader returns one share for each of the six slots. -/
theorem six_shares : shares.1.val.length = 6 := (congrArg List.length (vec_lit _ rfl)).trans rfl

end DispatchProof.Accept.Reno.Whole
