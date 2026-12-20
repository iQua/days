import Lean
import Proof.Collective.DependencyWitness

open Lean DependencyWitness

deriving instance FromJson for DependencyWitness.KeyRow
deriving instance FromJson for DependencyWitness.InRow
deriving instance FromJson for DependencyWitness.Entry
deriving instance FromJson for DependencyWitness.GroupRow
deriving instance FromJson for Capture

def main (args : List String) : IO Unit := do
  let [path] := args | throw (IO.userError "expected a dependency witness")
  let text ← IO.FS.readFile path
  let actual ← IO.ofExcept (Json.parse text >>= fromJson? (α := Capture))
  if h : actual = captured then
    have _proof : Realized actual := h.symm ▸ applies
    IO.println s!"PASS {actual.entries.length} entry waits, {actual.groups.length} groups"
  else
    throw (IO.userError s!"dependency witness mismatch: {repr actual}")
