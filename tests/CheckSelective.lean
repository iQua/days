import Lean
import Proof.Selective.Witness

open Lean SelectiveWitness

deriving instance FromJson for ReorderStep
deriving instance FromJson for CutSnapshot
deriving instance FromJson for Capture

def main (args : List String) : IO Unit := do
  let [path] := args | throw (IO.userError "expected the selective recovery capture")
  let input ← IO.FS.readFile path
  let actual ← IO.ofExcept (Json.parse input >>= fromJson? (α := Capture))
  if h : actual = captured then
    have _proof := witnessed h
    IO.println "PASS selective recovery witness: reorder 0,2,2,1+tail, dropped-last-ACK RTO, and wrapped cut"
  else
    throw (IO.userError s!"selective witness mismatch: {repr actual}")
