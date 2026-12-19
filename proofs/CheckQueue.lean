import Lean
import Proof.Queue.Witness

open Lean QueueWitness

deriving instance FromJson for Capture

def main (args : List String) : IO Unit := do
  let [path] := args | throw (IO.userError "expected an ECN decision witness")
  let text ← IO.FS.readFile path
  let actual ← IO.ofExcept (Json.parse text >>= fromJson? (α := Capture))
  if h : actual = captured then
    have _proof : Realized actual := h.symm ▸ applies
    IO.println s!"PASS {actual.rows.length} ECN decisions"
  else
    throw (IO.userError s!"ECN witness mismatch: {repr actual}")
