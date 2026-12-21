import Lean
import Proof.Hierarchy.Witness

open Lean HierarchyWitness LeanGuard.Days.CollectiveEventLog
open private Rail.gpusPerServer GroupDecl.hosts GroupDecl.algorithm GroupDecl.totalBytes
  GroupDecl.hierarchy GroupDecl.transport from LeanGuard.Days.CollectiveWitness

deriving instance FromJson for RecursiveWitness.Row
deriving instance FromJson for RecursiveWitness.Capture

private def verify (p : HierarchySpec.Profile) (stride : Nat) : RailCapture.Declaration :=
    fun rail g lookup => do
  unless GroupDecl.algorithm g == some .hierarchicalAllReduce &&
      GroupDecl.transport g == "tcp" do throw "wrong hierarchy operation"
  if h : HierarchySpec.profile p stride (GroupDecl.hosts g).toList = some p ∧
      Rail.gpusPerServer rail = stride ∧ GroupDecl.hierarchy g = HierarchyGuard.layout p stride ∧
      GroupDecl.totalBytes g = p.total then
    have _stages := HierarchyGuard.derive p stride g rail lookup #[] h.1 h.2.1 h.2.2.1 h.2.2.2
    have _exits := fun r hr => HierarchyGuard.exit g r hr h.2.2.1
    pure ()
  else throw "hierarchy declaration mismatch"

private def replay : RailCapture.Replay := fun rows =>
  match pass : checkRows rows with
  | .error msg => .error msg
  | .ok () =>
    have _agrees := (HierarchyGuard.replay_iff rows).mp pass
    .ok ()

private def check (label : String) (x : Capture) (p : HierarchySpec.Profile)
    (n stride : Nat) (json : Json) : IO Unit :=
  RailCapture.check "hierarchy" label x p.ranks p.total n stride 6 (verify p stride) replay json

def main (args : List String) : IO Unit := do
  let [path] := args | throw (IO.userError "expected a hierarchy capture")
  let json ← IO.ofExcept (Json.parse (← IO.FS.readFile path))
  let a ← IO.ofExcept (json.getObjVal? "wide")
  let b ← IO.ofExcept (json.getObjVal? "single")
  let x ← IO.ofExcept (fromJson? (α := Capture) a)
  let y ← IO.ofExcept (fromJson? (α := Capture) b)
  if h : x = wide ∧ y = single then
    let xs ← IO.ofExcept (a.getObjValAs? (List Nat) "stage_joins")
    let ys ← IO.ofExcept (b.getObjValAs? (List Nat) "stage_joins")
    if hj : xs = [] ∧ ys = [] then
      have _proof : Realized x y xs ys := by rw [h.1,h.2,hj.1,hj.2]; exact applies
      check "hierarchical" x wideProfile 8 2 a
      check "singleton" y singleProfile 6 3 b
    else throw (IO.userError "hierarchy join mismatch")
  else throw (IO.userError "hierarchy schedule mismatch")
