import Lean
import Proof.Nvlink.Witness

open Lean NvlinkWitness

deriving instance FromJson for Case

def main (args : List String) : IO Unit := do
  let [path] := args | throw (IO.userError "expected an NVLink witness")
  let text ← IO.FS.readFile path
  let actual ← IO.ofExcept (Json.parse text >>= fromJson? (α := Capture))
  if h : actual = captured then
    have _proof : Captured actual := h.symm ▸ applies
    let flows := actual.foldl (fun n c => n + c.messages.length) 0
    IO.println s!"PASS {flows} NVLink flows"
  else
    throw (IO.userError s!"NVLink witness mismatch: {repr actual}")
