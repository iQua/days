import Lean
import Proof.Source.Witness

open Lean SourceWitness

deriving instance FromJson for Run
deriving instance FromJson for Capture

def main (args : List String) : IO Unit := do
  let [path] := args | throw (IO.userError "expected a source step witness")
  let text ← IO.FS.readFile path
  let actual ← IO.ofExcept (Json.parse text >>= fromJson? (α := Capture))
  if h : actual = captured then
    have _proof : Realized actual := h.symm ▸ applies
    let steps := actual.constants.foldl (fun n run => n + (pairs run.steps).length) 0 +
      (pairs actual.rate.steps).length
    IO.println s!"PASS {steps} source steps"
  else
    throw (IO.userError s!"source witness mismatch: {repr actual}")
