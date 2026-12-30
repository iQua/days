import Proof.Round.RenoStart
import Proof.Round.Hpcc.Names

/-! # The workers of the run with HPCC at the start

`new_local` returns the state of the worker of each LP. The loader gives the timer packet of the queue pair to the host with the sender, and nothing to the other LPs. -/

open Aeneas Aeneas.Std Result RustTime
open DispatchProof Start
open DispatchProof.Small DispatchProof.Accept

namespace DispatchProof.Accept.Hpcc.Whole

attribute [local congr] lazy
set_option maxHeartbeats 8000000
set_option maxRecDepth 20000

/-- The worker's state for one LP, with the packets that the loader gives it and with its TCP segments. -/
def opened (n : image.NodeDescriptor) (resident segments : List image.PacketDescriptor) : Result Start.State := do
  let r ← scalar.TransitionState.new_local (TcpProof.Bank.Model.iterator image.PacketDescriptor) compiled n resident (lit segments) .Summary
  match r with
  | .Ok x => ok x
  | .Err _ => fail .panic

evaluation local0 := opened { id := #0, kind := .Host, state_slot := #0 } packets [] using [opened, TcpProof.Bank.Model.iterator, host_again, switch_again, Reno.Whole.part_lit, List.slice, Reno.Whole.owner_lit, Reno.Whole.single_lit]
evaluation local1 := opened { id := #1, kind := .Host, state_slot := #1 } [] [] using [opened, TcpProof.Bank.Model.iterator, host_again, switch_again, Reno.Whole.part_lit, List.slice, Reno.Whole.owner_lit, Reno.Whole.single_lit]
evaluation local2 := opened { id := #2, kind := .Switch, state_slot := #0 } [] [] using [opened, TcpProof.Bank.Model.iterator, host_again, switch_again, Cloned.copiedControl, Reno.Whole.part_lit, List.slice, Reno.Whole.owner_lit, Reno.Whole.single_lit]
evaluation local3 := opened { id := #3, kind := .Switch, state_slot := #1 } [] [] using [opened, TcpProof.Bank.Model.iterator, host_again, switch_again, Cloned.copiedControl, Reno.Whole.part_lit, List.slice, Reno.Whole.owner_lit, Reno.Whole.single_lit]
evaluation local4 := opened { id := #4, kind := .Switch, state_slot := #2 } [] [] using [opened, TcpProof.Bank.Model.iterator, host_again, switch_again, Cloned.copiedControl, Reno.Whole.part_lit, List.slice, Reno.Whole.owner_lit, Reno.Whole.single_lit]
evaluation local5 := opened { id := #5, kind := .Switch, state_slot := #3 } [] [] using [opened, TcpProof.Bank.Model.iterator, host_again, switch_again, Cloned.copiedControl, Reno.Whole.part_lit, List.slice, Reno.Whole.owner_lit, Reno.Whole.single_lit]

end DispatchProof.Accept.Hpcc.Whole
