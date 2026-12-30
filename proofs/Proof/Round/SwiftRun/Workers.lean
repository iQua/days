import Proof.Round.SwiftRun.First

/-! # The workers of the run with Swift at the start

The functions of the multicore engine run on the image: `new_local` for each of the six LPs. The host with the sender has the packet of its pacing timer, and the other
host has the one of its drain timer. -/

open Aeneas Aeneas.Std Result RustTime
open DispatchProof Start
open DispatchProof.Small DispatchProof.Accept

namespace DispatchProof.Accept.Swift.Whole

attribute [local congr] lazy
set_option maxHeartbeats 8000000
set_option maxRecDepth 20000

/-- The state of the worker for one LP, with the packets that the loader gives it. No packet is a TCP segment. -/
def opened (n : image.NodeDescriptor) (resident : List image.PacketDescriptor) : Result Start.State := do
  let r ← scalar.TransitionState.new_local (TcpProof.Bank.Model.iterator image.PacketDescriptor) compiled n resident (lit []) .Summary
  match r with
  | .Ok x => ok x
  | .Err _ => fail .panic

/-- A successful evaluation witnesses the call of the shipped local constructor. -/
theorem opened_ok {n : image.NodeDescriptor} {ps : List image.PacketDescriptor} {x : Start.State} (run : opened n ps = ok x) :
    scalar.TransitionState.new_local (TcpProof.Bank.Model.iterator image.PacketDescriptor) compiled n ps (lit []) .Summary = ok (.Ok x) := by
  unfold opened at run
  obtain ⟨r, new, same⟩ := Start.bound run
  cases r with
  | Err => simp at same
  | Ok => cases Start.same same; exact new

evaluation local0 := opened { id := #0, kind := .Host, state_slot := #0 } [packets[0]] using [opened, table_built, TcpProof.Bank.Model.iterator, host_again, switch_again, Reno.Whole.part_lit, List.slice, Reno.Whole.owner_lit, Reno.Whole.single_lit]
evaluation local1 := opened { id := #1, kind := .Host, state_slot := #1 } [packets[1]] using [opened, table_built, TcpProof.Bank.Model.iterator, host_again, switch_again, Reno.Whole.part_lit, List.slice, Reno.Whole.owner_lit, Reno.Whole.single_lit]
evaluation local2 := opened { id := #2, kind := .Switch, state_slot := #0 } [] using [opened, table_built, TcpProof.Bank.Model.iterator, host_again, switch_again, Reno.Whole.part_lit, List.slice, Reno.Whole.owner_lit, Reno.Whole.single_lit]
evaluation local3 := opened { id := #3, kind := .Switch, state_slot := #1 } [] using [opened, table_built, TcpProof.Bank.Model.iterator, host_again, switch_again, Reno.Whole.part_lit, List.slice, Reno.Whole.owner_lit, Reno.Whole.single_lit]
evaluation local4 := opened { id := #4, kind := .Switch, state_slot := #2 } [] using [opened, table_built, TcpProof.Bank.Model.iterator, host_again, switch_again, Reno.Whole.part_lit, List.slice, Reno.Whole.owner_lit, Reno.Whole.single_lit]
evaluation local5 := opened { id := #5, kind := .Switch, state_slot := #3 } [] using [opened, table_built, TcpProof.Bank.Model.iterator, host_again, switch_again, Reno.Whole.part_lit, List.slice, Reno.Whole.owner_lit, Reno.Whole.single_lit]

end DispatchProof.Accept.Swift.Whole
