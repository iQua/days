import Lean
import Proof.Trees.ReadBack

open Lean TreeWitness

deriving instance FromJson for Row
deriving instance FromJson for Capture

def main (args : List String) : IO Unit := do
  let [path] := args | throw (IO.userError "expected the tree capture")
  let text ← IO.FS.readFile path
  let actual ← IO.ofExcept (Json.parse text >>= fromJson? (α := Capture))
  if h : actual = captured then
    have _proof : Realized actual := h.symm ▸ applies
    have _checked := read_back
    let transfers := actual.rows.countP fun r => r.role.head? == some 0
    IO.println s!"PASS {transfers} tree transfers, {actual.rows.length - transfers} compute stages"
  else
    let mismatch := (actual.rows.zip captured.rows).find? fun (a,b) => a != b
    throw (IO.userError s!"tree schedule mismatch {repr actual.groups} {repr mismatch}")
