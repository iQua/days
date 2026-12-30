import Proof.Accept.Images.Plb
import Proof.Dispatch.OnSpec.SprayRoutes
import Proof.Dispatch.OnSpec.SprayStep

/-! # The labels of a compiled image with PLB

The compiler made this image from a scenario with a Swift flow that has PLB, over a fat tree. The specification gives the packets of the flow one label
until the row counts a move, and then another one. A reply with a label has a path of its own. -/

open Aeneas Aeneas.Std Result RustTime DispatchProof SpraySpec
open DispatchProof.Start SwitchArm Completion Model

namespace DispatchProof.OnSpec.PlbWitness


open DispatchProof.Accept.Plb (compiled)

/-- The plan of the image. -/
def plan : spray.SprayImage := compiled.spray.get (by decide +kernel)

theorem planned : compiled.spray = some plan := by simp [plan]

/-- The entry of the flow of the image. -/
def entry : spray.SprayFlowState := plan.flows.val.head (by decide +kernel)

/-- The entry after `n` moves of its row. -/
def moved (n : U64) : spray.SprayFlowState := { entry with plb := entry.plb.map fun row => { row with state := { row.state with moves := n } } }

/-- The choice of the specification for the next packet of the flow. -/
def choice (n : U64) : Option Nat := (nextChoice compiled plan 0 (moved n)).map (·.1)

/-- The links that the specification gives to a data packet (`true`) or a reply with the label `value`, as in `Routes`. -/
def ways (value : Nat) (data : Bool) : Option (List (RailSpec.Node × RailSpec.Node)) :=
  let fabric := SprayProof.fabricOf plan.fabric.kind plan.fabric.param_a.val plan.fabric.param_b.val
  let switch := fun slot : U32 => (plan.fabric.host_switch.val[slot.val]?).elim 0 (·.val)
  if data then fabric.ecmpRouteLinks compiled.seed.val entry.flow_key.val entry.src_slot.val entry.dst_slot.val (switch entry.src_slot) (switch entry.dst_slot) value
  else fabric.ecmpRouteLinks compiled.seed.val (entry.plb.elim 0 (·.feedback_key.val)) entry.dst_slot.val entry.src_slot.val (switch entry.dst_slot)
    (switch entry.src_slot) value

/-- **The label changes with each move of the row.** -/
theorem label_moves : choice 0#u64 = some 50276 ∧ choice 1#u64 = some 824046 ∧ choice 2#u64 = some 253402 := by decide +kernel

/-- **The labels name paths of the fabric.** The first two labels have the same path, and the label after the second move has another one. A reply with the first
    label comes back over a path of its own, because its key is another one. -/
theorem label_paths : ways 50276 true = some ([0#u64, 9#u64, 35#u64, 70#u64, 49#u64, 23#u64].map (endsOf compiled)) ∧
    ways 824046 true = ways 50276 true ∧ ways 253402 true = some ([0#u64, 10#u64, 38#u64, 74#u64, 53#u64, 23#u64].map (endsOf compiled)) ∧
    ways 50276 false = some ([5#u64, 24#u64, 50#u64, 64#u64, 32#u64, 8#u64].map (endsOf compiled)) := by decide +kernel

end DispatchProof.OnSpec.PlbWitness
