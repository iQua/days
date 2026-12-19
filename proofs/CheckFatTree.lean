import Lean
import Proof.FatTree.Witness

open Lean FatTreeWitness

deriving instance FromJson for Capture

def main (args : List String) : IO Unit := do
  let [path] := args | throw (IO.userError "expected a fat-tree ECMP witness")
  let text ← IO.FS.readFile path
  let actual ← IO.ofExcept (Json.parse text >>= fromJson? (α := Capture))
  if h : actual = captured then
    have _proof : Realized actual := h.symm ▸ applies
    IO.println s!"PASS {actual.flows.length} fat-tree flows"
  else
    throw (IO.userError s!"fat-tree witness mismatch: {repr actual}")
