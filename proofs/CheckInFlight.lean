import Lean
import Proof.Pfc.InFlightWitness

open Lean PfcControl.InFlight.Witness

deriving instance FromJson for Capture

def main (args : List String) : IO Unit := do
  let [raw] := args | throw (IO.userError "expected one FIFO checkpoint")
  let actual ← IO.ofExcept (Json.parse raw >>= fromJson? (α := Capture))
  if h : actual = captured then
    have _proof : Realized actual := h.symm ▸ applies
    IO.println "PASS PFC checkpoint order"
  else
    throw (IO.userError s!"checkpoint mismatch {repr actual}")
