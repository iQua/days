import Lean
import Proof.Pfc.SwitchWitness

/-! Compare the three proof inputs and outcomes with independent
Scalar cuts, including controls, per-class accounting and child order. -/

open Lean PfcControl.Switch.Witness
open PfcControl.HostRole.Witness (EventRow FlowRow)

deriving instance FromJson for EventRow
deriving instance FromJson for FlowRow
deriving instance FromJson for MeterRow
deriving instance FromJson for Snapshot
deriving instance FromJson for FrameRow
deriving instance FromJson for ChangeRow
deriving instance FromJson for Cut
deriving instance FromJson for Capture

def main (args : List String) : IO Unit := do
  let [path] := args | throw (IO.userError "expected the switch role capture")
  let input ← IO.FS.readFile path
  let actual ← IO.ofExcept (Json.parse input >>= fromJson? (α := Capture))
  if h : actual = captured then
    have _proof : Realized actual := h.symm ▸ applies
    IO.println "PASS PFC switch role"
  else if actual.cuts ≠ captured.cuts then
    throw (IO.userError "PFC switch cut mismatch")
  else
    throw (IO.userError "PFC switch topology mismatch")
