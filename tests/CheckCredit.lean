import Lean
import Proof.Credit.Witness

open Lean CreditWitness

deriving instance FromJson for LinkRow
deriving instance FromJson for Cut
deriving instance FromJson for Capture

def main (args : List String) : IO Unit := do
  let [path] := args | throw (IO.userError "expected the credit capture")
  let input ← IO.FS.readFile path
  let actual ← IO.ofExcept (Json.parse input >>= fromJson? (α := Capture))
  if h : actual = captured then
    have _proof : Realized actual := witnessed h
    IO.println s!"PASS credit conservation at {actual.cuts.length} cuts"
  else
    throw (IO.userError s!"credit witness mismatch: {repr actual}")
