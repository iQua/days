import Lean
import Proof.Nscc.Witness

/-! The states of a run of `tests/nscc/witness.toml` against the replay in the specification. -/

open Lean NsccProof.Witness

deriving instance FromJson for NsccSpec.State
deriving instance FromJson for Row
deriving instance FromJson for Frame
deriving instance FromJson for NsccProof.Witness.Trim
deriving instance FromJson for Reply
deriving instance FromJson for Capture

def main (args : List String) : IO Unit := do
  let [path] := args | throw (IO.userError "expected the NSCC witness capture")
  let input ← IO.FS.readFile path
  let actual ← IO.ofExcept (Json.parse input >>= fromJson? (α := Capture))
  if h : some actual = replay then
    have _proof : Realized actual := witnessed h
    IO.println "PASS NSCC witness: timeout, both NACKs, late ACK, repair and resume"
  else
    throw (IO.userError "NSCC capture mismatch")
