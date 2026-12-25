import Lean
import Proof.Swift.Witness

open Lean SwiftProof.Witness

deriving instance FromJson for SenderRow
deriving instance FromJson for RxResRow
deriving instance FromJson for ReceiverRow
deriving instance FromJson for AckHeaderRow
deriving instance FromJson for DataHeaderRow
deriving instance FromJson for AckStepRow
deriving instance FromJson for FrameStepRow
deriving instance FromJson for RxDataStepRow
deriving instance FromJson for DrainStepRow
deriving instance FromJson for ScaleTableRow
deriving instance FromJson for Capture

def main (args : List String) : IO Unit := do
  let [path] := args | throw (IO.userError "expected the Swift witness capture path")
  let input ← IO.FS.readFile path
  let actual ← IO.ofExcept (Json.parse input >>= fromJson? (α := Capture))
  if h : actual = captured then
    have _proof : Realized actual := h.symm ▸ applies
    IO.println "PASS 10 Swift witness checks"
  else
    throw (IO.userError "Swift capture mismatch")
