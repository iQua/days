import Lean
import Proof.Spray.Witness

open Lean SprayWitness

deriving instance FromJson for SprayProof.FabricCapture
deriving instance FromJson for PermuteRunCapture
deriving instance FromJson for FeedbackCutCapture
deriving instance FromJson for RetryCutCapture
deriving instance FromJson for ReplyRunCapture
deriving instance FromJson for Capture

def main (args : List String) : IO Unit := do
  let [path] := args | throw (IO.userError "expected the per-packet spraying capture")
  let input ← IO.FS.readFile path
  let actual ← IO.ofExcept (Json.parse input >>= fromJson? (α := Capture))
  if h : actual = captured then
    have _proof := witnessed h
    IO.println "PASS spray witness: non-power-of-two fanout, all-paths-penalized saturation bypass, and retry across cut"
  else
    throw (IO.userError s!"spray witness mismatch: {repr actual}")
