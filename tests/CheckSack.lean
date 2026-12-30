import Lean
import Proof.Sack.Witness

open Lean SackProof.Witness

deriving instance FromJson for DataRow
deriving instance FromJson for ReceiverRow
deriving instance FromJson for ReplyRow
deriving instance FromJson for SenderRow
deriving instance FromJson for Capture

def main (args : List String) : IO Unit := do
  let [path] := args | throw (IO.userError "expected the SACK witness capture")
  let input ← IO.FS.readFile path
  let actual ← IO.ofExcept (Json.parse input >>= fromJson? (α := Capture))
  if h : actual = captured then
    have _proof : Realized actual := witnessed h
    IO.println "PASS SACK witness: receiver, recovery and live timeout"
  else
    throw (IO.userError "SACK capture mismatch")
