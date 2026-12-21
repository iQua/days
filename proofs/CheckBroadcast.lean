import Lean
import Proof.Broadcast.Witness
import Proof.Hierarchy.Check

open Lean BroadcastWitness LeanGuard.Days.CollectiveEventLog
open private Rail.gpusPerServer GroupDecl.hosts GroupDecl.algorithm GroupDecl.totalBytes
  GroupDecl.broadcast GroupDecl.transport sameServer from LeanGuard.Days.CollectiveWitness

deriving instance FromJson for RecursiveWitness.Row
deriving instance FromJson for RecursiveWitness.Capture

private def verify : RailCapture.Declaration := fun rail g lookup => do
  unless GroupDecl.algorithm g == some .broadcast && GroupDecl.transport g == "tcp" do
    throw "wrong broadcast operation"
  if h : GroupDecl.broadcast g = BroadcastGuard.layout p ∧
      GroupDecl.totalBytes g = p.total ∧ (GroupDecl.hosts g).toList = hosts ∧
      Rail.gpusPerServer rail = 2 then
    let carrier := fun s t => if sameServer rail s t then "notify" else GroupDecl.transport g
    have _stages := BroadcastGuard.derive p g carrier lookup #[] valid h.1 h.2.1
    have _exits := fun r hr => BroadcastGuard.exit (r := r) g valid hr h.1
    pure ()
  else throw "broadcast declaration mismatch"

private def replay : RailCapture.Replay := fun rows =>
  match pass : checkRows rows with
  | .error msg => .error msg
  | .ok () =>
    have _agrees := (BroadcastGuard.replay_iff rows).mp pass
    .ok ()

def main (args : List String) : IO Unit := do
  let [path] := args | throw (IO.userError "expected a broadcast capture")
  let json ← IO.ofExcept (Json.parse (← IO.FS.readFile path))
  let x ← IO.ofExcept (fromJson? (α := Capture) json)
  if h : x = captured then
    let words ← IO.ofExcept (json.getObjValAs? (List Nat) "stage_joins")
    if hj : words = [0,6] then
      have _proof : Realized x words := by rw [h,hj]; exact applies
      RailCapture.check "broadcast" "broadcast" x p.ranks p.total 8 2 7 verify replay json
      IO.println s!"PASS {words.length} terminal broadcast join words"
    else throw (IO.userError "broadcast join mismatch")
  else throw (IO.userError "broadcast schedule mismatch")
