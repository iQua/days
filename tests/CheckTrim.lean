import Lean
import Proof.Trim.Witness

open Lean TrimWitness

deriving instance FromJson for Capture

def main (args : List String) : IO Unit := do
  let [path] := args | throw (IO.userError "expected a trimming witness")
  let text ← IO.FS.readFile path
  let actual ← IO.ofExcept (Json.parse text >>= fromJson? (α := Capture))
  if h : actual = captured then
    have _proof : Realized actual := h.symm ▸ applies
    IO.println s!"PASS {actual.rows.length} trim and departure decisions"
  else
    throw (IO.userError s!"trimming witness mismatch {repr actual}")
