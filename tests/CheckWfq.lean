import Lean
import Proof.Wfq.Witness

open Lean WfqWitness

deriving instance FromJson for Capture

def main (args : List String) : IO Unit := do
  let [path] := args | throw (IO.userError "expected a WFQ witness")
  let text ← IO.FS.readFile path
  let actual ← IO.ofExcept (Json.parse text >>= fromJson? (α := Capture))
  if h : actual = captured then
    have _proof : Realized actual := h.symm ▸ applies
    IO.println s!"PASS {actual.rows.length} WFQ transitions"
  else
    throw (IO.userError s!"WFQ witness mismatch: {repr actual}")
