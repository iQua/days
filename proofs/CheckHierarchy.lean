import Lean
import Proof.Hierarchy.Witness

open Lean HierarchyWitness LeanGuard.Days.MechanismEventLog
open private parseGroups parseRail deriveStages bindMessages collectDeps checkNotifyChannels
  parseInitialStages StageBoundary StageBoundary.mk Rail.gpusPerServer StagePos StagePos.collective
  StagePos.compute GroupDecl.hosts GroupDecl.algorithm GroupDecl.totalBytes GroupDecl.hierarchy
  GroupDecl.transport GroupDecl.after DerivedStage.localDeps DerivedStage.inboundDeps
  DerivedStage.inboundBytes DerivedStage.srcPhys DerivedStage.dstPhys DerivedStage.pos
  DerivedStage.offset DerivedStage.chunk DerivedStage.carrier DerivedStage.lead DerivedStage.lane
  sortAsc algOrd phaseOrd from LeanGuard.Days.CollectiveWitness

deriving instance FromJson for RecursiveWitness.Row
deriving instance FromJson for RecursiveWitness.Capture

/-- Recompute the rail placement, ECMP paths, message intervals, local lane
latencies, typed dependencies and initial stage records from declarations. -/
private def declarations (x : Capture) (p : HierarchySpec.Profile) (n stride : Nat)
    (json : Json) : Except String Unit := do
  let text := fun k => json.getObjValAs? String k
  let some rail ← parseRail (← text "rail_csv") | throw "missing rail"
  let seed ← json.getObjValAs? Nat "seed"
  let network ← EcmpLog.checkRoutes (← text "routing_csv") (← text "flows_csv")
    (← text "links_csv") seed
  let m := network.manifest
  unless seed == 26 && m.policy == .simAiEcmp && m.hosts.length == n &&
      m.hosts.all (fun h => h.hostId == h.hostLp) &&
      m.flows.length == x.rows.length &&
      m.topology == .spectrumX n stride 2 (n / 2) 2 &&
      HierarchyGuard.fabric rail n == fabric n stride do
    throw "hierarchical fabric mismatch"
  let hosts := Std.HashMap.ofList (m.hosts.map fun h => (h.hostId,h.hostLp))
  let csv := String.intercalate "\n" ((← text "groups_header") :: x.groups) ++ "\n"
  let (groups, names) ← parseGroups csv hosts (some rail) x.rows.length
  let some g := groups[0]? | throw "missing hierarchy declaration"
  unless GroupDecl.algorithm g == some .hierarchicalAllReduce &&
      GroupDecl.transport g == "tcp" do throw "wrong hierarchy operation"
  if h : HierarchySpec.profile p stride (GroupDecl.hosts g).toList = some p ∧
      Rail.gpusPerServer rail = stride ∧ GroupDecl.hierarchy g = HierarchyGuard.layout p stride ∧
      GroupDecl.totalBytes g = p.total then
    have _stages := HierarchyGuard.derive p stride g rail
      (fun src => collectDeps groups names (GroupDecl.after g) src (groups.size + 1))
      #[] h.1 h.2.1 h.2.2.1 h.2.2.2
    have _exits := fun r hr => HierarchyGuard.exit g r hr h.2.2.1
    pure ()
  else throw "hierarchy declaration mismatch"
  let (stages, lanes) ← deriveStages groups names (some rail)
  let (positions, table) ← bindMessages (← text "messages_csv") stages x.rows.length
  checkNotifyChannels (← text "channels_csv") hosts lanes
  let initial ← parseInitialStages (← text "stages_csv")
  unless table.size == x.rows.length && initial.size == table.size do
    throw "incomplete hierarchical declaration table"
  let ids := fun (deps : List StagePos) => do
    let keys ← deps.mapM fun key => match positions.get? key with
      | some id => pure id
      | none => throw "unknown hierarchy dependency"
    return sortAsc keys
  for row in x.rows, flow in m.flows do
    let id := flow.flowId
    let some s := table.get? id | throw "missing hierarchy message"
    let some b := initial.get? id | throw "missing hierarchy stage"
    let src := DerivedStage.srcPhys s
    let dst := DerivedStage.dstPhys s
    let size := DerivedStage.chunk s
    let off := DerivedStage.offset s
    let acks ← ids (DerivedStage.localDeps s)
    let inbound ← ids (DerivedStage.inboundDeps s)
    let bytes := DerivedStage.inboundBytes s
    let active := acks.isEmpty && inbound.isEmpty
    let car := match DerivedStage.carrier s with
      | "notify" => [3,size,DerivedStage.lead s,DerivedStage.lane s]
      | "tcp" => [0,size,500]
      | _ => [2,0,0]
    let (key,expected) : EcmpLog.FlowKeyInputs × StageBoundary := match DerivedStage.pos s with
      | StagePos.collective gid ph ch rank step =>
        let k := if flow.routed then
            EcmpLog.FlowKeyInputs.collectiveStage p.ranks 0 (phaseOrd ph) ch rank step
          else .nonRouted
        (k, StageBoundary.mk src "collective" gid rank (some ph) ch step off size acks inbound
          bytes 0 0 active)
      | StagePos.compute gid rank =>
        (.nonRouted, StageBoundary.mk src "compute" gid rank none 0 0 0 0 acks inbound
          bytes 0 0 active)
    unless row.flow == [id,src,dst,src,dst,0,0,flow.routed.toNat] && row.carrier == car &&
        flow.srcHost == src && flow.dstHost == dst && flow.key == key &&
        row.acks == acks && row.inbound == inbound && row.progress == [bytes,0,0,active.toNat] &&
        b == expected do throw s!"hierarchy manifest mismatch for flow {id}"
    if flow.routed then
      let some traffic := flow.traffic | throw "missing hierarchy traffic"
      unless traffic.initialDelayNs == 0 && traffic.packetSizeBytes == 500 &&
          traffic.termination == .bytes p.total && traffic.kind == .tcpReno do
        throw "wrong hierarchy traffic"

open LeanGuard.Days.CollectiveEventLog in
private def progress (x : Capture) (stop : Nat) (csv : String) : Except String Nat := do
  let rows ← parseCsv csv
  match pass : checkRows rows with
  | .error msg => throw msg
  | .ok () =>
    have _agrees := (HierarchyGuard.replay_iff rows).mp pass
    let released := (rows.filter (·.activated) |>.map (·.flowId)).mergeSort
    let gated := x.rows.filter (·.progress[3]? == some 0) |>.filterMap (·.flow.head?)
    unless released == gated do throw "release coverage differs from the image"
    for r in rows do
      let some s := x.rows[r.flowId]? | throw "unknown release"
      let some cause := x.rows[r.causeFlowId]? | throw "unknown cause"
      -- Root computes are absent from the progress log. A uniformly shifted
      -- trace can still be internally consistent, so bind the declared timer.
      if r.causeKind == .compute && cause.role[4]? != some r.causeDelayNs then
        throw "compute cause delay differs from its declaration"
      let role := match r.algorithm, r.collectivePhase with
        | some alg, some ph =>
          [0,r.collectiveId,r.groupSize,r.rank,algOrd alg,r.declaredTotalBytes,phaseOrd ph,
            r.channel,r.step,0,6,r.chunkOffsetBytes,r.chunkBytes]
        | _, _ => [1,r.collectiveId,r.groupSize,r.rank,r.durationNs]
      let car := match r.stageKind with
        | .notify => [3,r.chunkBytes,r.intervalNs,r.durationNs - r.intervalNs]
        | .tcp => [0,r.chunkBytes,r.packetSizeBytes]
        | .roce => [1,r.chunkBytes,r.packetSizeBytes]
        | .compute => [2,0,0]
      let causeTag := match r.causeKind with
        | .tcp => 0 | .roce => 1 | .compute => 2 | .notify => 3
      unless s.role == role && s.carrier == car && r.stopTimeNs == stop &&
          s.flow[3]? == some r.nodeId && s.flow[4]? == some r.targetNode &&
          cause.flow[4]? == some r.causeTargetNode && cause.carrier.head? == some causeTag &&
          cause.carrier[1]? == some r.causeTotalBytes &&
          s.acks == r.localPredecessors && s.inbound == r.inboundPredecessors &&
          s.progress.head? == some r.inboundPredecessorBytes do
        throw s!"release disagrees with initial flow {r.flowId}"
    return rows.length

private def check (label : String) (x : Capture) (p : HierarchySpec.Profile)
    (n stride : Nat) (json : Json) : IO Unit := do
  IO.ofExcept (declarations x p n stride json)
  let stop ← IO.ofExcept (json.getObjValAs? Nat "stop_time_ns")
  unless stop == 10000000 do throw (IO.userError "wrong hierarchy stop")
  let csv ← IO.ofExcept (json.getObjValAs? String "progress_csv")
  let events ← IO.ofExcept ((progress x stop csv).mapError ("hierarchy progress mismatch: " ++ ·))
  let localCount := x.rows.countP (·.carrier.head? == some 3)
  let routed := x.rows.countP (·.carrier.head? == some 0)
  let total := localCount + routed
  IO.println s!"PASS {total} {label} transfers ({localCount} local, {routed} routed), {x.rows.length - total} compute stages"
  IO.println s!"PASS {events} {label} progress records"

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
