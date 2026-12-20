import Lean
import Proof.Dcqcn.Witness

open Lean DcqcnWitness

deriving instance FromJson for Step
deriving instance FromJson for Capture

def main (args : List String) : IO Unit := do
  let [path] := args | throw (IO.userError "expected a DCQCN step witness")
  let text ← IO.FS.readFile path
  let actual ← IO.ofExcept (Json.parse text >>= fromJson? (α := Capture))
  if h : actual = captured then
    have _proof : Realized actual := h.symm ▸ applies
    IO.println s!"PASS {actual.steps.length} DCQCN steps"
  else
    throw (IO.userError s!"DCQCN witness mismatch: {repr actual}")
