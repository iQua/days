import Lean
import Proof.Rendezvous.ScenarioWitness

open Lean RendezvousScenario

def main (args : List String) : IO Unit := do
  let [text] := args | throw (IO.userError "expected the captured stages")
  let actual ← IO.ofExcept (Json.parse text >>= fromJson? (α := List Snapshot))
  if h : actual = captured then
    have _proof : Realized actual := h.symm ▸ applies
    IO.println s!"PASS {actual.length} rendezvous stages including finish"
  else
    throw (IO.userError s!"rendezvous witness mismatch: {repr actual}")
