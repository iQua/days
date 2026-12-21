import Lean
import Proof.Roce.Witness

open Lean RoceProof.Witness
open PfcControl.HostRole.Witness (EventRow FlowRow HeaderRow PacketRow ConfigRow ControllerRow
  StateRow)

deriving instance FromJson for EventRow
deriving instance FromJson for FlowRow
deriving instance FromJson for HeaderRow
deriving instance FromJson for PacketRow
deriving instance FromJson for ConfigRow
deriving instance FromJson for ControllerRow
deriving instance FromJson for PfcControl.HostRole.Witness.PairRow
deriving instance FromJson for StateRow
deriving instance FromJson for PairRow
deriving instance FromJson for Control
deriving instance FromJson for StepRow
deriving instance FromJson for Capture

def main (args : List String) : IO Unit := do
  let [path] := args | throw (IO.userError "expected the RoCE capture")
  let input ← IO.FS.readFile path
  let actual ← IO.ofExcept (Json.parse input >>= fromJson? (α := Capture))
  if h : actual = captured then
    have _proof : Realized actual := h.symm ▸ applies
    IO.println s!"PASS {actual.steps.length} RoCE steps"
  else
    throw (IO.userError "RoCE capture mismatch")
