import Lean
import Proof.Hpcc.Witness

open Lean HpccProof.Witness

deriving instance FromJson for ConfigRow
deriving instance FromJson for StateRow
deriving instance FromJson for StepRow
deriving instance FromJson for Capture

def main (args : List String) : IO Unit := do
  let [path] := args | throw (IO.userError "expected the HPCC capture")
  let input ← IO.FS.readFile path
  let actual ← IO.ofExcept (Json.parse input >>= fromJson? (α := Capture))
  if h : actual = captured then
    have _proof : Realized actual := h.symm ▸ applies
    IO.println s!"PASS {actual.steps.length} HPCC steps"
  else
    throw (IO.userError "HPCC capture mismatch")
