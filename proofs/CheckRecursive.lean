import Lean
import Proof.Recursive.Witness

open Lean RecursiveWitness
open private parseGroups deriveStages bindMessages collectDeps StagePos GroupDecl.hosts
  GroupDecl.algorithm GroupDecl.totalBytes GroupDecl.transport GroupDecl.after
  DerivedStage.localDeps DerivedStage.inboundDeps DerivedStage.inboundBytes sortAsc algOrd phaseOrd
  from LeanGuard.Days.CollectiveWitness

deriving instance FromJson for Row
deriving instance FromJson for Capture

/-- Replay the real declarations and compare all resolved dependency IDs,
including dependencies on timers, with the initial image. -/
private def declarations (x : Capture) (header messages : String) : Except String Unit := do
  let csv := String.intercalate "\n" (header :: x.groups) ++ "\n"
  let hosts := Std.HashMap.ofList (xs.map fun i => (i,i))
  let (groups, names) ← parseGroups csv hosts none x.rows.length
  for (i,p) in [(0,globalProfile), (1,shardProfile), (2,gatherProfile)] do
    let some g := groups[i]? | throw "missing recursive declaration"
    unless GroupDecl.algorithm g == some (RecursiveGuard.algorithm p.op) do
      throw "wrong recursive algorithm"
    if h : p.fits = true ∧ (GroupDecl.hosts g).size = p.ranks ∧ GroupDecl.totalBytes g = p.total then
      have _derived := fun prior => RecursiveGuard.derive p g (fun _ _ => GroupDecl.transport g)
        (fun src => collectDeps groups names (GroupDecl.after g) src (groups.size + 1))
        prior h.1 h.2.1 h.2.2
      pure ()
    else throw "recursive declaration mismatch"
  let (stages, _) ← deriveStages groups names none
  let (positions, table) ← bindMessages messages stages x.rows.length groups
  unless table.size == x.rows.length do throw "incomplete recursive declaration table"
  let ids := fun (deps : List StagePos) => do
    let keys ← deps.mapM fun k => match positions.get? k with
      | some id => pure id
      | none => throw "unresolved dependency"
    return sortAsc keys
  for row in x.rows do
    let some id := row.flow.head? | throw "missing flow ID"
    let some s := table.get? id | throw "missing stage"
    let acks ← ids (DerivedStage.localDeps s)
    let inbound ← ids (DerivedStage.inboundDeps s)
    unless row.acks == acks && row.inbound == inbound &&
        row.progress.head? == some (DerivedStage.inboundBytes s) do
      throw s!"recursive dependency mismatch for flow {id}"

open LeanGuard.Days.CollectiveEventLog in
private def progress (x : Capture) (csv : String) : Except String Nat := do
  let rows ← parseCsv csv
  match pass : checkRows rows with
  | .error msg => throw msg
  | .ok () =>
    have _agrees := (RecursiveGuard.replay_iff rows).mp pass
    let released := (rows.filter (·.activated) |>.map (·.flowId)).mergeSort
    let gated := x.rows.filter (·.progress[3]? == some 0) |>.filterMap (·.flow.head?)
    unless released == gated do throw "release coverage differs from the image"
    for r in rows do
      let some s := x.rows[r.flowId]? | throw "unknown flow ID"
      let role := match r.algorithm, r.collectivePhase with
        | some alg, some ph =>
          [0,r.collectiveId,r.groupSize,r.rank,algOrd alg,r.declaredTotalBytes,phaseOrd ph,
            r.channel,r.step,0,5,r.chunkOffsetBytes,r.chunkBytes]
        | _, _ => [1,r.collectiveId,r.groupSize,r.rank,r.durationNs]
      unless s.role == role && s.flow[3]? == some r.nodeId && s.flow[4]? == some r.targetNode &&
          s.acks == r.localPredecessors && s.inbound == r.inboundPredecessors &&
          s.progress.head? == some r.inboundPredecessorBytes do
        throw s!"release disagrees with initial flow {r.flowId}"
    return rows.length

def main (args : List String) : IO Unit := do
  let [path] := args | throw (IO.userError "expected a recursive capture")
  let json ← IO.ofExcept (Json.parse (← IO.FS.readFile path))
  let actual ← IO.ofExcept (fromJson? (α := Capture) json)
  if h : actual = captured then
    let actualJoins ← IO.ofExcept (json.getObjValAs? (List Nat) "stage_joins")
    if hj : actualJoins = expectedJoins then
      have _proof : Realized actual actualJoins := by rw [h,hj]; exact applies
      let header ← IO.ofExcept (json.getObjValAs? String "groups_header")
      let messages ← IO.ofExcept (json.getObjValAs? String "messages_csv")
      let csv ← IO.ofExcept (json.getObjValAs? String "progress_csv")
      IO.ofExcept (declarations actual header messages)
      let events ← IO.ofExcept ((progress actual csv).mapError ("recursive progress mismatch: " ++ ·))
      let transfers := actual.rows.filter fun row => row.role.head? == some 0
      let count := fun tag => transfers.countP fun row => row.role[4]? == some tag
      IO.println s!"PASS {transfers.length} recursive transfers ({count 6}, {count 7}, {count 8}), {actual.rows.length - transfers.length} compute stages"
      IO.println s!"PASS {events} recursive progress records"
      IO.println s!"PASS {actualJoins.length} recursive join words"
    else
      throw (IO.userError s!"recursive join mismatch {repr actualJoins}")
  else
    let mismatch := (actual.rows.zip captured.rows).find? fun (a,b) => a != b
    throw (IO.userError s!"recursive schedule mismatch {repr actual.groups} {repr mismatch}")
