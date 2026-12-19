import Lean
import Proof.Shortest.Witness

open Lean ShortestWitness

deriving instance FromJson for Capture

def main (args : List String) : IO Unit := do
  let [path] := args | throw (IO.userError "expected a chain route witness")
  let text ← IO.FS.readFile path
  let actual ← IO.ofExcept (Json.parse text >>= fromJson? (α := Capture))
  if h : actual = captured then
    have _proof : Realized actual := h.symm ▸ applies
    IO.println s!"PASS {actual.paths.length} shortest paths"
  else
    throw (IO.userError s!"route witness mismatch: {repr actual}")
