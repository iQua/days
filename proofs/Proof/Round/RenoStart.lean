import Proof.Accept.RenoWhole
import Proof.Round.Multicore

/-! # The workers of a concrete run

The image is the accepted Reno image of [RenoWhole.lean](../Accept/RenoWhole.lean): one TCP flow, two hosts and four switch ports. The functions of the multicore engine run on it here: `new_local` for
each of the six LPs, and the two events of the host with the sender before the first horizon. -/

open Aeneas Aeneas.Std Result RustTime
open DispatchProof Start
open DispatchProof.Small DispatchProof.Accept

namespace DispatchProof.Accept.Reno.Whole

attribute [local congr] lazy
set_option maxHeartbeats 8000000
set_option maxRecDepth 20000

/-- A part of a list. -/
theorem part_lit {T : Type} (l : List T) (i j : Nat) (hi hj) (small : Nat.ble l.length 4294967295 = true) (order : (Nat.ble i j && Nat.ble j l.length) = true) :
    core.slice.index.SliceIndexRangeUsizeSlice.index ⟨UScalar.ofNat i hi, UScalar.ofNat j hj⟩ (lit l) = ok (lit (l.slice i j)) := by
  have one : (UScalar.ofNat i hi : Usize).val = i := UScalar.ofNatCore_val_eq ..
  have two : (UScalar.ofNat j hj : Usize).val = j := UScalar.ofNatCore_val_eq ..
  simp only [Bool.and_eq_true] at order
  have le := Nat.le_of_ble_eq_true order.1
  have le' := Nat.le_of_ble_eq_true order.2
  unfold core.slice.index.SliceIndexRangeUsizeSlice.index
  rw [ite_eq_left ⟨by simpa [UScalar.le_equiv, one, two] using le, by simp only [Slice.length, lit_val l small, two]; exact le'⟩]
  simp only [one, two, lit_val l small, from_lit]

/-- The owner of the one switch of a worker, or no owner. -/
theorem owner_lit (id : event.NodeId) (n : Usize) :
    alloc.vec.from_elem_global (core.option.Option.Insts.CoreCloneClone event.NodeId.Insts.CoreCloneClone) (some id) n = ok ⟨lit (List.replicate n.val (some id))⟩ := by
  rw [clones _ _ (by simp [core.option.Option.Insts.CoreCloneClone.clone, event.NodeId.Insts.CoreCloneClone.clone]), vslice]

/-- The table of the one switch of a worker. -/
theorem single_lit {T : Type} (a : T) (h) : alloc.slice.Slice.into_vec (Array.make 1#usize [a] h).to_slice = ⟨lit [a]⟩ := by
  have : (Array.make 1#usize [a] h).to_slice = lit [a] := by
    rw [← from_lit [a] (by simp; scalar_tac)]; rfl
  rw [this]; rfl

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

evaluation local0 := opened { id := #0, kind := .Host, state_slot := #0 } packets packets using [opened, TcpProof.Bank.Model.iterator, host_again, switch_again, part_lit, List.slice, owner_lit, single_lit]
evaluation local1 := opened { id := #1, kind := .Host, state_slot := #1 } [] [] using [opened, TcpProof.Bank.Model.iterator, host_again, switch_again, part_lit, List.slice, owner_lit, single_lit]
evaluation local2 := opened { id := #2, kind := .Switch, state_slot := #0 } [] [] using [opened, TcpProof.Bank.Model.iterator, host_again, switch_again, part_lit, List.slice, owner_lit, single_lit]
evaluation local3 := opened { id := #3, kind := .Switch, state_slot := #1 } [] [] using [opened, TcpProof.Bank.Model.iterator, host_again, switch_again, part_lit, List.slice, owner_lit, single_lit]
evaluation local4 := opened { id := #4, kind := .Switch, state_slot := #2 } [] [] using [opened, TcpProof.Bank.Model.iterator, host_again, switch_again, part_lit, List.slice, owner_lit, single_lit]
evaluation local5 := opened { id := #5, kind := .Switch, state_slot := #3 } [] [] using [opened, TcpProof.Bank.Model.iterator, host_again, switch_again, part_lit, List.slice, owner_lit, single_lit]

end DispatchProof.Accept.Reno.Whole
