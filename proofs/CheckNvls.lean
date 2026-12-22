import Lean
import Proof.Nvls.Witness
import Proof.Hierarchy.Check

open Lean NvlsWitness LeanGuard.Days.CollectiveEventLog
open private Rail.gpusPerServer Rail.nvlinkRateBps Rail.nvlinkDelayNs Rail.loadModel GroupDecl.hosts
  GroupDecl.algorithm GroupDecl.totalBytes GroupDecl.mtu GroupDecl.nvls GroupDecl.transport
  from LeanGuard.Days.CollectiveWitness

deriving instance FromJson for RecursiveWitness.Row
deriving instance FromJson for RecursiveWitness.Capture

private def verify : RailCapture.Declaration := fun rail g lookup => do
  unless GroupDecl.algorithm g == some .nvlsAllReduce && GroupDecl.transport g == "tcp" do
    throw "wrong NVLS operation"
  if h : GroupDecl.nvls g = NvlsGuard.layout p a.width ∧ GroupDecl.totalBytes g = p.total ∧
      (GroupDecl.hosts g).toList = hosts ∧ GroupDecl.mtu g = a.mtu ∧
      Rail.gpusPerServer rail = a.width ∧ Rail.nvlinkRateBps rail = a.rate ∧
      Rail.nvlinkDelayNs rail = a.prop ∧ Rail.loadModel rail = false then
    have _stages := NvlsGuard.derive p a g lookup #[] valid h.1 h.2.1
    have _exits := fun r => NvlsGuard.exit g r h.1
    pure ()
  else throw "NVLS declaration mismatch"

private def replay : RailCapture.Replay := fun rows =>
  match pass : checkRows rows with
  | .error msg => .error msg
  | .ok () =>
    have _agrees := (NvlsGuard.replay_iff rows).mp pass
    .ok ()

def main (args : List String) : IO Unit := do
  let [path] := args | throw (IO.userError "expected an NVLS capture")
  let json ← IO.ofExcept (Json.parse (← IO.FS.readFile path))
  let x ← IO.ofExcept (fromJson? (α := Capture) json)
  if h : x = captured then
    let words ← IO.ofExcept (json.getObjValAs? (List Nat) "stage_joins")
    if hj : words = expectedJoins then
      let csv ← IO.ofExcept (json.getObjValAs? String "progress_csv")
      let rows ← IO.ofExcept (parseCsv csv)
      let events := rows.filter (·.activated) |>.map (fun row => (row.flowId,row.key.timeNs))
      let actual := events.mergeSort (fun x y => x.1 ≤ y.1)
      if ht : actual = activations then
        have _proof : Realized x words actual := by
          rw [h,hj,ht]
          exact applies
        RailCapture.check "NVLS" "NVLS" x p.ranks p.total a.gpus a.width 8 verify replay json
        IO.println s!"PASS {words.length} NVLS join words"
        IO.println s!"PASS {actual.length} NVLS release times"
      else throw (IO.userError "NVLS release time mismatch")
    else throw (IO.userError "NVLS join mismatch")
  else throw (IO.userError "NVLS schedule mismatch")
