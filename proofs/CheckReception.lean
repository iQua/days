import Lean
import Proof.Pfc.ReceptionWitness

/-! Connect real Scalar arrival cuts from tests/pfc_control.rs to the
instantiations of the two reception refinement theorems. -/

open Lean PfcControl.Reception.Witness

deriving instance FromJson for WaitingAt, ParkedAt, Capture

private def check (cuts : Array Capture) (expected : Capture) (realized : Capture → Prop)
    (witness : realized expected) : IO Unit := do
  let some actual := cuts.find? (fun c => c.node == expected.node && c.now == expected.now)
    | throw (IO.userError s!"no arrival at node {expected.node} at {expected.now} ns")
  if same : actual = expected then
    have _application : realized actual := same.symm ▸ witness
    pure ()
  else
    throw (IO.userError s!"reception mismatch {repr actual} vs {repr expected}")

def main (args : List String) : IO Unit := do
  let [path] := args | throw (IO.userError "expected a PFC trace")
  let lines ← IO.FS.lines path
  let cuts ← lines.mapM fun line => IO.ofExcept (Json.parse line >>= fromJson? (α := Capture))
  check cuts (Fifo.pause.capture []) (Fifo.Realized Fifo.pause) Fifo.pause_applies
  check cuts (Fifo.resume.capture []) (Fifo.Realized Fifo.resume) Fifo.resume_applies
  check cuts Sender.captured Sender.Realized Sender.applies
  IO.println "PASS PFC switch and host reception witnesses"
