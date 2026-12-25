import Proof.Round.SprayTcp.Names
import Proof.Round.RenoStart

/-! # The workers of the sprayed run at the start: the host with the sender

`new_local` returns the state of the worker of each LP. The loader gives the first packet to the host with the sender, and nothing to the other LPs. -/

open Aeneas Aeneas.Std Result RustTime
open DispatchProof Start
open DispatchProof.Small DispatchProof.Accept

namespace DispatchProof.Accept.SprayTcp.Whole

attribute [local congr] lazy
set_option maxHeartbeats 8000000
set_option maxRecDepth 20000

/-- A worker copies the state of a flow. -/
theorem flow_again (s : spray.SprayFlowState) : spray.SprayFlowState.Insts.CoreCloneClone.clone s = ok s := Cloned.flows_copied s

/-- The worker's state for one LP, with the packets that the loader gives it and with its TCP segments. -/
def opened (n : image.NodeDescriptor) (resident segments : List image.PacketDescriptor) : Result Start.State := do
  let r ← scalar.TransitionState.new_local (TcpProof.Bank.Model.iterator image.PacketDescriptor) compiled n resident (lit segments) .Summary
  match r with
  | .Ok x => ok x
  | .Err _ => fail .panic

evaluation local0 := opened { id := #0, kind := .Host, state_slot := #0 } packets packets using [opened, flow_again, caches_lit, flows_lit, core.default.DefaultBool.default, TcpProof.Bank.Model.iterator, host_again, switch_again, Reno.Whole.part_lit, List.slice, Reno.Whole.owner_lit, Reno.Whole.single_lit]

end DispatchProof.Accept.SprayTcp.Whole
