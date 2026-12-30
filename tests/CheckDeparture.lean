import Lean
import Proof.Departure.Witness

open Lean DepartureWitness

deriving instance FromJson for Capture

def main (args : List String) : IO Unit := do
  let [path] := args | throw (IO.userError "expected a departure witness")
  let text ← IO.FS.readFile path
  let actual ← IO.ofExcept (Json.parse text >>= fromJson? (α := Capture))
  if h : actual = captured then
    have _proof : Realized actual := h.symm ▸ applies
    IO.println "PASS 1 selected-payload departure"
  else
    throw (IO.userError s!"departure witness mismatch {repr actual}")
