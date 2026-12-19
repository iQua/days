import Lean
import Proof.Pfc.ValidatedWitness

open Lean PfcControl.Validated.Witness

deriving instance FromJson for MonitorRow, FlowRow, Capture

def main (args : List String) : IO Unit := do
  let [raw] := args | throw (IO.userError "expected the FIFO admission checkpoint")
  let actual ← IO.ofExcept (Json.parse raw >>= fromJson? (α := Capture))
  if h : actual = captured then
    have _proof : Realized actual := h.symm ▸ applies
    IO.println "PASS PFC checkpoint admission"
  else
    throw (IO.userError s!"admission checkpoint mismatch {repr actual}")
