import Lean
import Proof.Plb.Witness

open Lean PlbProof.Witness

deriving instance FromJson for SprayProof.FabricCapture
deriving instance FromJson for SwiftProof.Witness.SenderRow
deriving instance FromJson for SwiftProof.Witness.AckHeaderRow
deriving instance FromJson for SwiftProof.Witness.AckStepRow
deriving instance FromJson for PlbSpec.Pair
deriving instance FromJson for PlbSpec.Config
deriving instance FromJson for PlbSpec.State
deriving instance FromJson for Source
deriving instance FromJson for Packet
deriving instance FromJson for Capture

def main (args : List String) : IO Unit := do
  let [path] := args | throw (IO.userError "expected the PLB witness capture")
  let input ← IO.FS.readFile path
  let actual ← IO.ofExcept (Json.parse input >>= fromJson? (α := Capture))
  if h : actual = captured then
    have _proof : Realized actual := witnessed h
    IO.println "PASS PLB witness: Swift move and both reply paths"
  else
    throw (IO.userError "PLB capture mismatch")
