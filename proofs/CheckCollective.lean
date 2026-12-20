import Lean
import Proof.Collective.Witness

open Lean CollectiveWitness

deriving instance FromJson for CollectiveWitness.Group
deriving instance FromJson for CollectiveWitness.Decl
deriving instance FromJson for Capture

def main (args : List String) : IO Unit := do
  let [path] := args | throw (IO.userError "expected a collective witness")
  let text ← IO.FS.readFile path
  let actual ← IO.ofExcept (Json.parse text >>= fromJson? (α := Capture))
  if h : actual = captured then
    have _proof : Realized actual := h.symm ▸ applies
    IO.println s!"PASS {(actual.groups.map (·.stages.length)).sum} collective stages, \
      {actual.declarations.length} declarations, {actual.descriptors.length} descriptors"
  else
    throw (IO.userError s!"collective witness mismatch: {repr actual}")
