import Lean
import Proof.Sp.Witness

open Lean SpProof.Witness
open PfcControl.Switch.Witness (MeterRow Snapshot)
open PfcControl.HostRole.Witness (EventRow FlowRow)

deriving instance FromJson for EventRow
deriving instance FromJson for FlowRow
deriving instance FromJson for MeterRow
deriving instance FromJson for Snapshot
deriving instance FromJson for ServiceCut
deriving instance FromJson for Feedback
deriving instance FromJson for Capture

def main (args : List String) : IO Unit := do
  let [path] := args | throw (IO.userError "expected one SP capture")
  let input ← IO.FS.readFile path
  let actual ← IO.ofExcept (Json.parse input >>= fromJson? (α := Capture))
  if h : actual = captured then
    have _proof : Realized actual := h.symm ▸ applies
    IO.println "PASS 3 SP checkpoints with ties, bypass and feedback"
  else if actual.bypass ≠ captured.bypass then
    throw (IO.userError "SP bypass cut mismatch")
  else if actual.ties ≠ captured.ties then
    throw (IO.userError "SP ties cut mismatch")
  else
    throw (IO.userError "SP feedback cut mismatch")
