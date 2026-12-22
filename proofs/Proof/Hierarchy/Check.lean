import Lean
import Proof.Hierarchy.Capture

/-!
Shared live checks for a rail witness with one TCP collective and compute
timers. The schedule supplies its own group interpretation and progress
theorem. ECMP, C4, the two manifest tables and cause records are common.
-/

namespace RailCapture

open Lean HierarchyWitness LeanGuard.Days.MechanismEventLog
open private parseGroups parseRail deriveStages bindMessages collectDeps checkNotifyChannels
  parseInitialStages StageBoundary StageBoundary.mk Rail.gpusPerServer StagePos StagePos.collective
  StagePos.compute GroupDecl Rail
  GroupDecl.after DerivedStage.localDeps DerivedStage.inboundDeps
  DerivedStage.inboundBytes DerivedStage.srcPhys DerivedStage.dstPhys DerivedStage.pos
  DerivedStage.offset DerivedStage.chunk DerivedStage.carrier DerivedStage.lead DerivedStage.lane
  sortAsc algOrd phaseOrd from LeanGuard.Days.CollectiveWitness

abbrev Declaration := Rail → GroupDecl →
  (Nat → Except String (LeanGuard.Days.Collective.Recursive.Waits StagePos)) → Except String Unit

abbrev Replay := List LeanGuard.Days.CollectiveEventLog.Row → Except String Unit

/-- Recompute the rail placement, ECMP paths, message intervals, local lane
latencies, typed dependencies and initial stage records from declarations. -/
private def declarations (x : Capture) (ranks total n stride : Nat) (verify : Declaration)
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
    throw "rail fabric mismatch"
  let hosts := Std.HashMap.ofList (m.hosts.map fun h => (h.hostId,h.hostLp))
  let csv := String.intercalate "\n" ((← text "groups_header") :: x.groups) ++ "\n"
  let (groups, names) ← parseGroups csv hosts (some rail) x.rows.length
  let some g := groups[0]? | throw "missing collective declaration"
  verify rail g (fun src => collectDeps groups names (GroupDecl.after g) src (groups.size + 1))
  let (stages, lanes) ← deriveStages groups names (some rail)
  let (positions, table) ← bindMessages (← text "messages_csv") stages x.rows.length groups
  checkNotifyChannels (← text "channels_csv") hosts lanes
  let initial ← parseInitialStages (← text "stages_csv")
  unless table.size == x.rows.length && initial.size == table.size do
    throw "incomplete collective declaration table"
  let ids := fun (deps : List StagePos) => do
    let keys ← deps.mapM fun key => match positions.get? key with
      | some id => pure id
      | none => throw "unknown collective dependency"
    return sortAsc keys
  for row in x.rows, flow in m.flows do
    let id := flow.flowId
    let some s := table.get? id | throw "missing collective message"
    let some b := initial.get? id | throw "missing collective stage"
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
            EcmpLog.FlowKeyInputs.collectiveStage ranks 0 (phaseOrd ph) ch rank step
          else .nonRouted
        (k, StageBoundary.mk src "collective" gid rank (some ph) ch step off size acks inbound
          bytes 0 0 active)
      | StagePos.compute gid rank =>
        (.nonRouted, StageBoundary.mk src "compute" gid rank none 0 0 0 0 acks inbound
          bytes 0 0 active)
    unless row.flow == [id,src,dst,src,dst,0,0,flow.routed.toNat] && row.carrier == car &&
        flow.srcHost == src && flow.dstHost == dst && flow.key == key &&
        row.acks == acks && row.inbound == inbound && row.progress == [bytes,0,0,active.toNat] &&
        b == expected do throw s!"collective manifest mismatch for flow {id}"
    if flow.routed then
      let some traffic := flow.traffic | throw "missing collective traffic"
      unless traffic.initialDelayNs == 0 && traffic.packetSizeBytes == 500 &&
          traffic.termination == .bytes total && traffic.kind == .tcpReno do
        throw "wrong collective traffic"

open LeanGuard.Days.CollectiveEventLog in
private def progress (x : Capture) (policy stop : Nat) (replay : Replay)
    (csv : String) : Except String Nat := do
  let rows ← parseCsv csv
  replay rows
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
          r.channel,r.step,0,policy,r.chunkOffsetBytes,r.chunkBytes]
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

def check (name label : String) (x : Capture) (ranks total n stride policy : Nat)
    (verify : Declaration) (replay : Replay) (json : Json) : IO Unit := do
  IO.ofExcept (declarations x ranks total n stride verify json)
  let stop ← IO.ofExcept (json.getObjValAs? Nat "stop_time_ns")
  unless stop == 10000000 do throw (IO.userError s!"wrong {name} stop")
  let csv ← IO.ofExcept (json.getObjValAs? String "progress_csv")
  let events ← IO.ofExcept ((progress x policy stop replay csv).mapError (s!"{name} progress mismatch: " ++ ·))
  let localCount := x.rows.countP (·.carrier.head? == some 3)
  let routed := x.rows.countP (·.carrier.head? == some 0)
  let count := localCount + routed
  IO.println s!"PASS {count} {label} transfers ({localCount} local, {routed} routed), {x.rows.length - count} compute stages"
  IO.println s!"PASS {events} {label} progress records"

end RailCapture
