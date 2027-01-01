import Proof.Round.SackShort.Run
import Proof.Round.RenoStart

/-! # The six SACK processes

Only the source host receives the resident packet. Even that host
has no segment in the TCP ledger, since the flow has a SACK sender. -/

open DispatchProof.Accept.Reno.Whole (part_lit owner_lit)
open Aeneas Aeneas.Std Result RustTime
open DispatchProof Start
open DispatchProof.Small DispatchProof.Accept

namespace DispatchProof.Accept.SackShort

attribute [local congr] lazy
set_option maxHeartbeats 8000000
set_option maxRecDepth 20000

/-- The worker's state for one LP, with the packets that the loader gives it and with its TCP segments. -/
def opened (n : image.NodeDescriptor) (resident segments : List image.PacketDescriptor) : Result Start.State := do
  let r ← scalar.TransitionState.new_local (TcpProof.Bank.Model.iterator image.PacketDescriptor) compiled n resident (lit segments) .Summary
  match r with
  | .Ok x => ok x
  | .Err _ => fail .panic

/-- A successful evaluation witnesses the call of the shipped local constructor. -/
theorem opened_ok {n : image.NodeDescriptor} {ps segments : List image.PacketDescriptor} {x : Start.State} (run : opened n ps segments = ok x) :
    scalar.TransitionState.new_local (TcpProof.Bank.Model.iterator image.PacketDescriptor) compiled n ps (lit segments) .Summary = ok (.Ok x) := by
  unfold opened at run
  obtain ⟨r, new, same⟩ := Start.bound run
  cases r with
  | Err => simp at same
  | Ok => cases Start.same same; exact new

theorem into_vec {T : Type} (l : List T) : alloc.slice.Slice.into_vec (lit l) = ⟨lit l⟩ := rfl

evaluation local0 := opened { id := #0, kind := .Host, state_slot := #0 } packets [] using [opened, TcpProof.Bank.Model.iterator, host_again, switch_again, part_lit, List.slice, owner_lit, into_vec, Cloned.copiedControl, Cloned.copiedTrim]
evaluation local1 := opened { id := #1, kind := .Host, state_slot := #1 } [] [] using [opened, TcpProof.Bank.Model.iterator, host_again, switch_again, part_lit, List.slice, owner_lit, into_vec, Cloned.copiedControl, Cloned.copiedTrim]
evaluation local2 := opened { id := #2, kind := .Switch, state_slot := #0 } [] [] using [opened, TcpProof.Bank.Model.iterator, host_again, switch_again, part_lit, List.slice, owner_lit, into_vec, Cloned.copiedControl, Cloned.copiedTrim]
evaluation local3 := opened { id := #3, kind := .Switch, state_slot := #1 } [] [] using [opened, TcpProof.Bank.Model.iterator, host_again, switch_again, part_lit, List.slice, owner_lit, into_vec, Cloned.copiedControl, Cloned.copiedTrim]
evaluation local4 := opened { id := #4, kind := .Switch, state_slot := #2 } [] [] using [opened, TcpProof.Bank.Model.iterator, host_again, switch_again, part_lit, List.slice, owner_lit, into_vec, Cloned.copiedControl, Cloned.copiedTrim]
evaluation local5 := opened { id := #5, kind := .Switch, state_slot := #3 } [] [] using [opened, TcpProof.Bank.Model.iterator, host_again, switch_again, part_lit, List.slice, owner_lit, into_vec, Cloned.copiedControl, Cloned.copiedTrim]

end DispatchProof.Accept.SackShort
