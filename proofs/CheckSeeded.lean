import Lean
import Proof.Seeded.Witness

open Lean SeededWitness

deriving instance FromJson for Capture

def main (args : List String) : IO Unit := do
  let [path] := args | throw (IO.userError "expected a seeded all-to-all witness")
  let text ← IO.FS.readFile path
  let actual ← IO.ofExcept (Json.parse text >>= fromJson? (α := Capture))
  if h : actual = captured then
    have _proof : Realized actual := h.symm ▸ applies
    IO.println s!"PASS {actual.stages.length} seeded stages"
  else
    throw (IO.userError s!"seeded witness mismatch: {repr actual}")
