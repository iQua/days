import Lean
import Proof.RoundRobin.Witness

open Lean RoundProof.Witness
open PfcControl.HostRole.Witness (EventRow FlowRow)
open PfcControl.Switch.Witness (MeterRow Snapshot FrameRow ChangeRow Cut)

deriving instance FromJson for EventRow
deriving instance FromJson for FlowRow
deriving instance FromJson for MeterRow
deriving instance FromJson for Snapshot
deriving instance FromJson for FrameRow
deriving instance FromJson for ChangeRow
deriving instance FromJson for Cut
deriving instance FromJson for StateRow
deriving instance FromJson for Row
deriving instance FromJson for Sample
deriving instance FromJson for Capture

def main (args : List String) : IO Unit := do
  let [path] := args | throw (IO.userError "expected the round-robin capture")
  let input ← IO.FS.readFile path
  let actual ← IO.ofExcept (Json.parse input >>= fromJson? (α := Capture))
  if h : actual = captured then
    have _proof : Realized actual := h.symm ▸ applies
    IO.println "PASS 2 round-robin switch services"
  else if actual.bypass ≠ captured.bypass then
    throw (IO.userError "DRR paused switch cut or record mismatch")
  else if actual.resume ≠ captured.resume then
    throw (IO.userError "WRR exhausted switch cut or record mismatch")
  else
    throw (IO.userError "round-robin flow descriptor mismatch")
