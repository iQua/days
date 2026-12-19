import Lean
import Proof.Queue.RecordWitness

open Lean QueueRecord.Witness

deriving instance FromJson for Step
deriving instance FromJson for Capture

def main (args : List String) : IO Unit := do
  let [path] := args | throw (IO.userError "expected a record step witness")
  let text ← IO.FS.readFile path
  let actual ← IO.ofExcept (Json.parse text >>= fromJson? (α := Capture))
  if h : actual = captured then
    have _proof : Realized actual := h.symm ▸ applies
    IO.println s!"PASS {actual.steps.length} record steps"
  else
    throw (IO.userError s!"record witness mismatch: {repr actual}")
