import Lean
import Proof.Endpoints.FlowWitness

/-! The compiler emits the full host and pair columns. Equality with the
corpus witness specializes the sampler and assembly theorems to this run. -/

open Lean EndpointWitness

deriving instance FromJson for Capture

def main (args : List String) : IO Unit := do
  let [path] := args | throw (IO.userError "expected a CUBIC endpoint witness")
  let text ← IO.FS.readFile path
  let actual ← IO.ofExcept (Json.parse text >>= fromJson? (α := Capture))
  if h : actual = captured then
    have _proof : FlowWitness.Realized actual := h.symm ▸ FlowWitness.applies
    IO.println s!"PASS {actual.count} CUBIC endpoints"
  else
    throw (IO.userError s!"endpoint witness mismatch: {repr actual}")
