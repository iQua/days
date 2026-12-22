import LeanGuard.Days.CollectiveEventLog
import LeanGuard.Days.EcmpEventLog
import LeanGuard.Days.TransportMain

namespace LeanGuard.Days.CollectiveWitness

open LeanGuard.Shared Witness LeanGuard.Days Collective CollectiveEventLog Transport
open LeanGuard.Days.MechanismEventLog

/-! Replay collective lowering alongside the runtime witnesses and transport replay.
Reconstruct stages, chunks, channel rotations, seeded matrix pairs, NVLink delays, lane
latencies, sender leads, folded ring durations and dependencies from `groups.csv`,
`rail.csv` and `routing.csv`. Check the resulting messages against `messages.csv` and
verify runtime execution, including ungated root starts and compute and notify timers. -/

private structure Rail where
  gpusPerServer : Nat
  nvlinkRateBps : Nat
  nvlinkDelayNs : Nat
  loadModel : Bool := false
deriving BEq, Repr

private def ceilDiv (num den : Nat) : Nat :=
  (num + den - 1) / den

private def sameServer (r : Rail) (a b : Nat) : Bool :=
  a != b && a / r.gpusPerServer == b / r.gpusPerServer

private def nvlinkMessageDelay (r : Rail) (bytes concurrency mtu : Nat) : Option Nat :=
  if bytes == 0 || concurrency == 0 || mtu == 0 then none
  else
    let scale := 8 * 1000000000
    let total := 2 * r.nvlinkDelayNs +
      ceilDiv (bytes * concurrency * scale) r.nvlinkRateBps +
      ceilDiv (min bytes mtu * scale) r.nvlinkRateBps
    if total ≤ Collective.maxU64 then some total else none

private def nvlinkLoadMessageDelay (r : Rail) (bytes rowBytes colBytes mtu : Nat) : Option Nat :=
  if bytes == 0 || mtu == 0 || rowBytes < bytes || colBytes < bytes then none
  else
    let scale := 8 * 1000000000
    let total := 2 * r.nvlinkDelayNs +
      ceilDiv (max rowBytes colBytes * scale) r.nvlinkRateBps +
      ceilDiv (min bytes mtu * scale) r.nvlinkRateBps
    if total ≤ Collective.maxU64 then some total else none

private inductive GroupKind where
  | collective
  | compute
  | folded
deriving DecidableEq, Repr, Inhabited

private structure GroupDecl where
  line : Nat
  kind : GroupKind
  id : Nat
  name : Option String
  after : List String
  hosts : Array Nat
  hostRank : Std.HashMap Nat Nat
  sinks : List Nat
  channels : Array (Array Nat)
  positions : Array (Array Nat)
  algorithm : Option Algorithm
  chunk : Option ChunkPolicy
  transport : String
  issue : Option Nat
  startNs : Nat
  durationNs : Nat
  totalBytes : Nat
  mtu : Nat
  seeded : Option SeededMatrix.Params
  pairBytes : Array Nat
  tree : Tree.Layout
  hierarchy : Hierarchy.Layout
  broadcast : Broadcast.Layout
  nvls : Nvls.Layout
deriving Inhabited

private inductive StagePos where
  | collective (groupId : Nat) (phase : Phase) (channel rank step : Nat)
  | compute (groupId rank : Nat)
deriving DecidableEq, Hashable, Repr

instance : Inhabited StagePos := ⟨.compute 0 0⟩

private def treePos (g : GroupDecl) (e : Tree.Edge) : StagePos :=
  .collective g.id e.phase e.channel e.source (e.step g.hosts.size)

private def broadcastPos (g : GroupDecl) (e : Broadcast.Edge) : StagePos :=
  .collective g.id .broadcast e.channel e.rank e.step

private def nvlsPos (g : GroupDecl) (e : Nvls.Stage) : StagePos :=
  let h := g.nvls.head e.stripe
  let ch := g.nvls.width + e.stripe
  match e with
  | .gather _ r => .collective g.id .reduce ch r (Nvls.step h r)
  | .timer j => .compute (Nvls.timerId g.id j) 0
  | .multicast _ r => .collective g.id .broadcast ch h (Nvls.step h r)

private def recursivePos (g : GroupDecl) (e : Recursive.Edge) : StagePos :=
  .collective g.id e.phase 0 e.rank e.step

private def hierarchyPos (g : GroupDecl) (e : Recursive.Edge) : StagePos :=
  .collective g.id e.phase g.hierarchy.channel e.rank e.step

private def exchangeLast (g : GroupDecl) (a : Algorithm) (r : Nat) :
    Option (StagePos × StagePos × Nat) :=
  if a == .hierarchicalAllReduce then
    (g.hierarchy.last r).map fun (s, t, b) => (hierarchyPos g s, hierarchyPos g t, b)
  else
    (Recursive.last a g.hosts.size g.totalBytes r).map fun (s, t, b) =>
      (recursivePos g s, recursivePos g t, b)

private structure DerivedStage where
  pos : StagePos
  srcPhys : Nat
  dstPhys : Nat
  carrier : String
  offset : Nat
  chunk : Nat
  lead : Nat
  lane : Nat
  startNs : Nat
  totalBytes : Nat
  mtu : Nat
  localDeps : List StagePos
  inboundDeps : List StagePos
  inboundBytes : Nat
deriving Inhabited

private structure StageBoundary where
  nodeId : Nat
  groupKind : String
  groupId : Nat
  rank : Nat
  phase : Option Phase
  channel : Nat
  step : Nat
  offset : Nat
  chunk : Nat
  localPreds : List Nat
  inboundPreds : List Nat
  inboundRequired : Nat
  localCompleted : Nat
  inboundBytes : Nat
  activated : Bool
deriving BEq

private inductive TimerPhase where
  | gated
  | stopped (deadline : Nat)
  | armed (deadline payload : Nat)
  | inFlight (arrival payload : Nat)
  | done (deadline payload : Nat)

private def isLowerHexChar (c : Char) : Bool :=
  ('0' ≤ c && c ≤ '9') || ('a' ≤ c && c ≤ 'f')

private def parseHexOpt (s : String) : Except String (Option String) := do
  if s.isEmpty then return none
  if !s.startsWith "0x" then throw s!"invalid hex name: '{s}'"
  let body := (s.drop 2).chars.toList
  if body.length % 2 != 0 || !body.all isLowerHexChar then
    throw s!"invalid hex name: '{s}'"
  return some s

private def parseHexList (s : String) : Except String (List String) := do
  if s.isEmpty then return []
  (s.splitOn ";").mapM fun item => do
    let some h ← parseHexOpt item | throw "empty dependency name in after_hex"
    return h

private def parseChannels (s : String) : Except String (List (List Nat)) := do
  if s.isEmpty then return []
  (s.splitOn "|").mapM fun ring => do
    if ring.isEmpty then throw "empty channel ring"
    (ring.splitOn ";").mapM u64

private def parseRail (csv : String) : Except String (Option Rail) := do
  let firstLine := ((csv.splitOn "\n").headD "").trimAsciiEnd.copy
  let withModel := firstLine == "gpus_per_server,nvlink_rate_bps,nvlink_delay_ns,nvlink_delay_model"
  let header :=
    if withModel then "gpus_per_server,nvlink_rate_bps,nvlink_delay_ns,nvlink_delay_model"
    else "gpus_per_server,nvlink_rate_bps,nvlink_delay_ns"
  let list ← rows csv header fun line get => do
    let g ← u64 (← get "gpus_per_server")
    let r ← u64 (← get "nvlink_rate_bps")
    let d ← u64 (← get "nvlink_delay_ns")
    let loadModel ← if withModel then
      match ← get "nvlink_delay_model" with
      | "port" => pure false
      | "load" => pure true
      | other => throw s!"invalid nvlink_delay_model: '{other}'"
    else pure false
    require line (g > 0 && r > 0 && d > 0) "rail parameters must be positive"
    return Rail.mk g r d loadModel
  match list with
  | [] => pure none
  | [r] => pure (some r)
  | _ => throw "rail.csv must have at most one row"

private def ringPhases : Algorithm → List Phase
  | .ringAllReduce => [.reduceScatter, .allGather]
  | .reduceScatter => [.reduceScatter]
  | _ => [.allGather]

private def GroupDecl.numChannels (g : GroupDecl) : Nat :=
  max 1 g.channels.size

private def GroupDecl.posOf (g : GroupDecl) (ch rank : Nat) : Nat :=
  match g.positions[ch]? with
  | some p => p.getD rank rank
  | none => rank

private def GroupDecl.rankAt (g : GroupDecl) (ch pos : Nat) : Nat :=
  match g.channels[ch]? with
  | some ring => ring.getD pos pos
  | none => pos

private def GroupDecl.prevRank (g : GroupDecl) (ch rank : Nat) : Nat :=
  let n := g.hosts.size
  g.rankAt ch ((g.posOf ch rank + n - 1) % n)

private def GroupDecl.nextRank (g : GroupDecl) (ch rank : Nat) : Nat :=
  let n := g.hosts.size
  g.rankAt ch ((g.posOf ch rank + 1) % n)

private def GroupDecl.ringChunk (g : GroupDecl) (alg : Algorithm) (phase : Phase)
    (ch rank step : Nat) : Nat × Nat :=
  let n := g.hosts.size
  let ownerPos := (g.posOf ch rank + n - step + Collective.ownerOffset alg phase) % n
  let owner := g.rankAt ch ownerPos
  match g.chunk with
  | some .uniformFloor =>
    let c := g.numChannels
    let bytes := g.totalBytes / n / c
    ((owner * c + ch) * bytes, bytes)
  | _ => Collective.chunkBounds g.totalBytes n owner

private def parseGroups (csv : String) (hostToLp : Std.HashMap Nat Nat) (rail : Option Rail)
    (flowCount : Nat) :
    Except String (Array GroupDecl × Std.HashMap String Nat) := do
  let header := "group_kind,group_id,name_hex,after_hex,hosts,sinks,channels,algorithm,chunk,transport,issue,stream,start_ns,duration_ns,total_bytes,mtu,seeded"
  let mut groups : Array GroupDecl := #[]
  let mut named : Std.HashMap String Nat := ∅
  let mut nextColl := 0
  let mut nextComp := 0
  let raw ← rows csv header fun line get => do
    let kind ← match ← get "group_kind" with
      | "collective" => pure GroupKind.collective
      | "compute" => pure GroupKind.compute
      | "folded" => pure GroupKind.folded
      | other => throw s!"invalid group kind: '{other}'"
    let gid ← u64 (← get "group_id")
    let name ← parseHexOpt (← get "name_hex")
    let after ← parseHexList (← get "after_hex")
    let hosts := (← ids (← get "hosts")).toArray
    let sinks ← ids (← get "sinks")
    let chRaw ← parseChannels (← get "channels")
    let alg ← parseOpt parseAlgorithm (← get "algorithm")
    let chunk ← parseOpt parseChunkPolicy (← get "chunk")
    let transport ← get "transport"
    let issue ← parseOpt u64 (← get "issue")
    let stream ← u64 (← get "stream")
    let startNs ← u64 (← get "start_ns")
    let durationNs ← u64 (← get "duration_ns")
    let totalBytes ← u64 (← get "total_bytes")
    let mtu ← u64 (← get "mtu")
    let seeded ← parseSeededMatrix (← get "seeded")
    require line (!hosts.isEmpty) "group must have at least one host"
    let mut hostRank : Std.HashMap Nat Nat := ∅
    for idx in [0:hosts.size] do
      let h := hosts[idx]!
      require line (hostToLp.contains h && !hostRank.contains h)
        s!"unknown or duplicate group host {h}"
      hostRank := hostRank.insert h idx
    let n := hosts.size
    let mut channels : Array (Array Nat) := #[]
    let mut positions : Array (Array Nat) := #[]
    let mut pairBytes : Array Nat := #[]
    let mut tree : Tree.Layout := {}
    let mut hierarchy : Hierarchy.Layout := default
    let mut broadcast : Broadcast.Layout := default
    let mut nvls : Nvls.Layout := default
    match kind with
    | .compute =>
      require line (name.isSome && sinks.isEmpty && chRaw.isEmpty && alg.isNone && chunk.isNone &&
        transport == "compute" && issue.isNone && startNs == 0 && durationNs > 0 &&
        totalBytes == 0 && mtu == 0 && seeded.isNone) "invalid compute group declaration"
    | .collective | .folded =>
      let some a := alg | throw "collective group missing algorithm"
      let some cp := chunk | throw "collective group missing chunk policy"
      require line ((transport == "tcp" || transport == "roce") && totalBytes > 0 && mtu > 0)
        "invalid collective transport, total, or mtu"
      require line ((cp == .seeded) == seeded.isSome) "seeded parameters mismatch chunk policy"
      if a == .sendRecv then
        require line (n == 2 && sinks.isEmpty && chRaw.isEmpty && cp == .equalRemainderLast)
          "invalid send_recv group"
      else if a == .nvlsAllReduce then
        let some r := rail | throw "NVLS requires rail.csv"
        let some p := Nvls.decode n totalBytes r.gpusPerServer chRaw
          | throw "NVLS needs heads, chunk width and reduction duration"
        require line (kind == .collective && sinks.isEmpty && cp == .equalRemainderLast &&
          gid < 2^30 && stream ≤ Collective.maxU32 && (stream == 0 || name.isSome) &&
          issue.all (· < Collective.maxU32) && p.fits && p.count ≤ flowCount &&
          p.placed hosts && hostToLp.size % r.gpusPerServer == 0)
          "invalid NVLS declaration or single-server placement"
        nvls := p
        channels := (chRaw.map List.toArray).toArray
      else if a == .broadcast then
        let some p := Broadcast.decode n totalBytes chRaw | throw "broadcast needs a root rank"
        require line (kind == .collective && sinks.isEmpty && cp == .equalRemainderLast &&
          stream ≤ Collective.maxU32 && (stream == 0 || name.isSome) &&
          issue.all (· < Collective.maxU32) && p.fits && p.count ≤ flowCount)
          "invalid broadcast root, channels or group"
        broadcast := p
        if !chRaw.tail.isEmpty then channels := p.rings.map (·.order)
      else if a == .hierarchicalAllReduce then
        let some r := rail | throw "hierarchical group requires rail.csv"
        let [[g, s]] := chRaw | throw "hierarchical group needs two dimensions"
        hierarchy := ⟨r.gpusPerServer, g, s, totalBytes⟩
        require line (kind == .collective && sinks.isEmpty && cp == .equalRemainderLast &&
          stream ≤ Collective.maxU32 && (stream == 0 || name.isSome) &&
          issue.all (· < Collective.maxU32) && hierarchy.fits n && hierarchy.count ≤ flowCount &&
          hierarchy.placement hosts) "invalid hierarchical group or rail placement"
      else if a.isRecursive then
        require line (kind == .collective && sinks.isEmpty && chRaw.isEmpty &&
          cp == .equalRemainderLast && stream ≤ Collective.maxU32 && (stream == 0 || name.isSome) &&
          issue.all (· < Collective.maxU32) && Recursive.fits a n totalBytes &&
          Recursive.count a n ≤ flowCount) "invalid recursive group"
      else if a == .treeAllReduce then
        let [[count]] := chRaw | throw "tree group needs one stripe count"
        require line (kind == .collective && sinks.isEmpty && cp == .equalRemainderLast &&
          stream ≤ Collective.maxU32 && (stream == 0 || name.isSome) &&
          issue.all (· < Collective.maxU32) && Tree.fits n count totalBytes &&
          2 * (n - 1) * count ≤ flowCount)
          "invalid tree group or stripe count"
        let servers := hosts.map fun h => (rail.map fun r => h / r.gpusPerServer).getD h
        let some layout := Tree.ofServers servers count | throw "tree server ranks are not contiguous"
        tree := layout
      else if a == .allToAll then
        require line (sinks.isEmpty && chRaw.isEmpty && (cp == .uniformFloor || cp == .seeded))
          "invalid all_to_all group"
        if let some params := seeded then
          let copies := params.tokens * params.topk
          require line (copies ≤ Collective.maxU64 && copies * params.bytesPerCopy == totalBytes)
            "seeded total disagrees with tokens * topk * bytes_per_copy"
          let some matrix := SeededMatrix.bytes params n
            | throw "invalid seeded matrix parameters"
          pairBytes := matrix
        else if n > 1 then
          require line (totalBytes ≥ n && totalBytes / n > 0) "uniform all_to_all sends empty pair"
          pairBytes := Array.ofFn (n := n * n) fun idx =>
            let r := idx.val / n
            let t := idx.val % n
            if r == t then 0 else totalBytes / n
      else
        require line (cp == .equalRemainderLast || cp == .uniformFloor) "invalid ring chunk policy"
        if !chRaw.isEmpty then
          -- A one-rank AllGather or ReduceScatter on one channel emits no stage, so its chunk
          -- policy divides nothing.
          let silent := n == 1 && chRaw.length == 1 && a != .ringAllReduce
          require line (sinks.isEmpty && (kind == .folded || cp == .uniformFloor || silent))
            "invalid ring channels or chunk policy"
          for ring in chRaw do
            require line (ring.length == n) "channel ring length disagrees with group size"
            let mut pos := Array.replicate n n
            let arr := ring.toArray
            for p in [0:n] do
              let r := arr[p]!
              require line (r < n && pos[r]! == n) "channel ring is not a permutation of ranks"
              pos := pos.set! r p
            channels := channels.push arr
            positions := positions.push pos
        else if n > 1 then
          let expectedSinks := (List.range n).map fun i => hosts[(i + 1) % n]!
          require line (sinks == expectedSinks) "ring sinks must rotate hosts by one"
        let chCount := max 1 chRaw.length
        if n > 1 then
          let msg := if cp == .uniformFloor then totalBytes / n / chCount else totalBytes / n
          require line (totalBytes ≥ n && msg > 0) "ring sends empty chunk"
      let isLocalRing := a.isRing && n > 1 &&
        (rail.map fun r => (List.range (n - 1)).all fun i => sameServer r hosts[0]! hosts[i + 1]!).getD false
      if kind == .folded then
        let some r := rail | throw "folded ring requires rail.csv"
        require line isLocalRing "folded group is not a single-server ring"
        let c := if chRaw.isEmpty then n else chRaw.length
        let steps := if a == .ringAllReduce then 2 * (n - 1) else n - 1
        let some stepDelay := nvlinkMessageDelay r (totalBytes / n / c) c mtu
          | throw "invalid folded ring NVLink delay"
        let work := steps * stepDelay
        let expectedDur := if after.isEmpty then startNs + work else work
        require line (work ≤ Collective.maxU64 && expectedDur ≤ Collective.maxU64 &&
          durationNs == expectedDur)
          s!"folded ring duration {durationNs} disagrees with derived {expectedDur}"
      else
        require line (!isLocalRing && durationNs == 0)
          "unfolded single-server ring or nonzero collective duration"
    return GroupDecl.mk line kind gid name after hosts hostRank sinks channels positions
      alg chunk transport issue startNs durationNs totalBytes mtu seeded pairBytes tree hierarchy broadcast nvls
  for g in raw do
    match g.kind with
    | .collective =>
      require g.line (g.id == nextColl) "collective group_id must be dense from zero"
      nextColl := nextColl + 1
    | .compute | .folded =>
      require g.line (g.id == nextComp) "compute/folded group_id must be dense from zero"
      nextComp := nextComp + 1
    if let some nm := g.name then
      require g.line (!named.contains nm) "duplicate group name in groups.csv"
      named := named.insert nm groups.size
    groups := groups.push g
  -- Validate `after` references, host-matching, compute-gate rule, and DAG acyclicity.
  for g in groups do
    let starts := if g.algorithm == some .sendRecv then #[g.hosts[0]!]
      else if g.algorithm == some .broadcast then #[g.hosts[g.broadcast.root]!]
      else g.hosts
    let mut seenAfter : Std.HashSet String := ∅
    let mut followsCompute := false
    let mut predGroups : Array GroupDecl := #[]
    for dep in g.after do
      require g.line (!seenAfter.contains dep) "duplicate dependency in after_hex"
      seenAfter := seenAfter.insert dep
      let some idx := named.get? dep | throw s!"line {g.line}: unknown dependency in after_hex"
      let pred := groups[idx]!
      if pred.kind == .compute then followsCompute := true
      else if pred.kind == .collective then
        require g.line (pred.hosts.size > 1) "dependency on single-host collective"
      require g.line (starts.any fun h => pred.hostRank.contains h)
        "after dependency shares no start host with dependent group"
      predGroups := predGroups.push pred
    if !g.after.isEmpty then
      require g.line (starts.all fun h => predGroups.any fun p => p.hostRank.contains h)
        "dependent start host has no matching after dependency"
      if g.kind != .compute then
        require g.line followsCompute "gated collective must follow at least one compute group"
  -- Acyclicity check (iterative DFS over groups).
  let mut color : Array Nat := Array.replicate groups.size 0
  for start in [0:groups.size] do
    if color[start]! != 0 then continue
    let mut stack : List (Nat × List String) := [(start, groups[start]!.after)]
    color := color.set! start 1
    while !stack.isEmpty do
      match stack with
      | [] => break
      | (u, []) :: rest =>
        color := color.set! u 2
        stack := rest
      | (u, dep :: more) :: rest =>
        let v := named.getD dep 0
        if color[v]! == 1 then throw s!"line {groups[u]!.line}: cycle in groups.csv dependencies"
        else if color[v]! == 0 then
          color := color.set! v 1
          stack := (v, groups[v]!.after) :: (u, more) :: rest
        else
          stack := (u, more) :: rest
  return (groups, named)

private def collectDeps (groups : Array GroupDecl) (named : Std.HashMap String Nat)
    (after : List String) (host : Nat) (fuel : Nat) :
    Except String (List StagePos × List StagePos × Nat) := do
  let rec follow (deps : List String) (skip direct : List String) (fuel : Nat)
      (locSet inbSet : Std.HashSet StagePos) (loc inb : List StagePos) (bytes : Nat) :
      Except String (Std.HashSet StagePos × Std.HashSet StagePos × List StagePos × List StagePos × Nat) := do
    let mut ls := locSet
    let mut is := inbSet
    let mut l := loc
    let mut ib := inb
    let mut b := bytes
    for name in deps do
      if skip.contains name then continue
      let some idx := named.get? name | throw "unknown group in dependency expansion"
      let pred := groups[idx]!
      let some r := pred.hostRank.get? host | continue
      match pred.kind with
      | .compute | .folded =>
        let pos := StagePos.compute pred.id r
        if !ls.contains pos then
          ls := ls.insert pos
          l := pos :: l
      | .collective =>
        let some alg := pred.algorithm | throw "missing algorithm"
        let n := pred.hosts.size
        match alg with
        | .sendRecv =>
          let pos := StagePos.collective pred.id .sendRecv 0 0 1
          if r == 0 then
            if !ls.contains pos then ls := ls.insert pos; l := pos :: l
          else
            if !is.contains pos then is := is.insert pos; ib := pos :: ib; b := b + pred.totalBytes
        | .hierarchicalAllReduce | .recursiveAllReduce | .recursiveReduceScatter | .recursiveAllGather =>
          if let some (ack, delivery, bytes) := exchangeLast pred alg r then
            if !ls.contains ack then ls := ls.insert ack; l := ack :: l
            if !is.contains delivery then
              is := is.insert delivery
              ib := delivery :: ib
              b := b + bytes
        | .nvlsAllReduce =>
          for stage in pred.nvls.sends r do
            let pos := nvlsPos pred stage
            if !ls.contains pos then ls := ls.insert pos; l := pos :: l
          for stage in pred.nvls.receipts r do
            let pos := nvlsPos pred stage
            if !is.contains pos then
              is := is.insert pos
              ib := pos :: ib
              b := b + (pred.nvls.bounds stage.stripe).2
        | .broadcast =>
          for edge in pred.broadcast.sends r do
            let pos := broadcastPos pred edge
            if !ls.contains pos then ls := ls.insert pos; l := pos :: l
          for edge in pred.broadcast.receipts r do
            let pos := broadcastPos pred edge
            if !is.contains pos then
              is := is.insert pos
              ib := pos :: ib
              b := b + (pred.broadcast.chunk edge).2
        | .treeAllReduce =>
          for ch in [0:pred.tree.channels] do
            for edge in pred.tree.sends ch r do
              let pos := treePos pred edge
              if !ls.contains pos then ls := ls.insert pos; l := pos :: l
            if let some delivery := pred.tree.delivery ch r then
              let pos := treePos pred delivery
              if !is.contains pos then
                is := is.insert pos
                ib := pos :: ib
                b := b + (chunkBounds pred.totalBytes pred.tree.channels ch).2
        | .allToAll =>
          let mut sends := false
          for s in [1:n] do
            let target := (r + s) % n
            if pred.pairBytes.getD (r * n + target) 0 > 0 then
              sends := true
              let pos := StagePos.collective pred.id .allToAll 0 r s
              if !ls.contains pos then ls := ls.insert pos; l := pos :: l
          for s in [1:n] do
            let src := (r + n - s) % n
            let sz := pred.pairBytes.getD (src * n + r) 0
            if sz > 0 then
              let pos := StagePos.collective pred.id .allToAll 0 src s
              if !is.contains pos then is := is.insert pos; ib := pos :: ib; b := b + sz
          if !sends then
            match fuel with
            | 0 => throw "dependency depth exceeded"
            | fuel' + 1 =>
              let (ls', is', l', ib', b') ← follow pred.after direct direct fuel' ls is l ib b
              ls := ls'; is := is'; l := l'; ib := ib'; b := b'
        | _ =>
          let phase := alg.lastPhase
          let lastStep := n - 1
          for ch in [0:pred.numChannels] do
            let locPos := StagePos.collective pred.id phase ch r lastStep
            if !ls.contains locPos then ls := ls.insert locPos; l := locPos :: l
            let prev := pred.prevRank ch r
            let inbPos := StagePos.collective pred.id phase ch prev lastStep
            if !is.contains inbPos then
              is := is.insert inbPos
              ib := inbPos :: ib
              b := b + (pred.ringChunk alg phase ch prev lastStep).2
    return (ls, is, l, ib, b)
  let (_, _, l, ib, b) ← follow after [] after fuel ∅ ∅ [] [] 0
  if b > Collective.maxU64 then throw "inbound dependency bytes exceed u64"
  return (l, ib, b)

/-- Only a first exchange needs an external lookup. Accumulate in flow order
and propagate that lookup's first failure. -/
private def recursiveStages (g : GroupDecl) (alg : Algorithm) (carrierFor : Nat → Nat → String)
    (lookup : Nat → Except String (Recursive.Waits StagePos)) (prior : Array DerivedStage) :
    Except String (Array DerivedStage) := do
  let n := g.hosts.size
  let mut stages := prior
  for e in Recursive.stages alg n do
    let src := g.hosts[e.rank]!
    let dst := g.hosts[e.peer n]!
    let (off, bytes) := e.chunk n g.totalBytes
    let entry ← if (e.previous alg n).isNone then lookup src
      else pure ([], [], 0)
    let (acks, incoming, need) := e.gate alg n g.totalBytes (recursivePos g) entry
    stages := stages.push ⟨recursivePos g e, src, dst, carrierFor src dst,
      off, bytes, 0, 0, g.startNs, g.totalBytes, g.mtu, acks, incoming, need⟩
  return stages

/-- Only the first send takes the group's entry. Derive the local timer
or routed carrier from the same placement as the other collectives. -/
private def hierarchyStages (g : GroupDecl) (carrierFor : Nat → Nat → String)
    (lookup : Nat → Except String (Recursive.Waits StagePos)) (prior : Array DerivedStage) :
    Except String (Array DerivedStage) := do
  let p := g.hierarchy
  let mut stages := prior
  for e in p.stages do
    let src := g.hosts[e.rank]!
    let dst := g.hosts[p.target e]!
    let (off, bytes) := p.chunk e
    let entry ← if (p.previous e).isNone then lookup src else pure ([], [], 0)
    let (acks, incoming, need) := p.gate e (hierarchyPos g) entry
    stages := stages.push ⟨hierarchyPos g e, src, dst, carrierFor src dst,
      off, bytes, 0, 0, g.startNs, g.totalBytes, g.mtu, acks, incoming, need⟩
  return stages

private def broadcastStages (g : GroupDecl) (carrierFor : Nat → Nat → String)
    (lookup : Nat → Except String (Recursive.Waits StagePos)) (prior : Array DerivedStage) :
    Except String (Array DerivedStage) := do
  let p := g.broadcast
  let mut stages := prior
  for e in p.stages do
    let src := g.hosts[e.rank]!
    let dst := g.hosts[p.target e]!
    let (off, bytes) := p.chunk e
    let entry ← if e.rank == p.root then lookup src else pure ([], [], 0)
    let (acks, incoming, need) := p.gate e (broadcastPos g) entry
    stages := stages.push ⟨broadcastPos g e, src, dst, carrierFor src dst,
      off, bytes, 0, 0, g.startNs, g.totalBytes, g.mtu, acks, incoming, need⟩
  return stages

/-- The head uses a private timer in its gather slot. Its external entry
and all incoming contributions must be ready before the timer can start. -/
private def nvlsStages (g : GroupDecl) (rate : Nat)
    (lookup : Nat → Except String (Recursive.Waits StagePos)) (prior : Array DerivedStage) :
    Except String (Array DerivedStage) := do
  let p := g.nvls
  let mut stages := prior
  for e in p.stages do
    let src := g.hosts[p.source e]!
    let dst := g.hosts[p.target e]!
    let entry ← if e.entry then lookup src else pure ([], [], 0)
    let (acks, incoming, need) := p.gate e (nvlsPos g) entry
    require g.line (acks.length ≤ Collective.maxU32 && incoming.length ≤ Collective.maxU32 &&
      need ≤ Collective.maxU64) "NVLS dependency counter overflow"
    match e with
    | .timer j =>
      let delay := p.duration rate j
      require g.line (delay ≤ Collective.maxU64) "NVLS sender timer overflow"
      stages := stages.push ⟨nvlsPos g e, src, dst, "compute", 0, 0, delay, 0,
        0, 0, 0, acks, incoming, need⟩
    | _ =>
      let (off, bytes) := p.bounds e.stripe
      stages := stages.push ⟨nvlsPos g e, src, dst, "notify", off, bytes, 0, 0,
        g.startNs, g.totalBytes, g.mtu, acks, incoming, need⟩
  return stages

/-- A rank looks up the group's entry once for all its stripes. Its reductions and
the root's broadcasts wait for that entry. -/
private def treeStages (g : GroupDecl) (carrierFor : Nat → Nat → String)
    (lookup : Nat → Except String (Recursive.Waits StagePos)) (prior : Array DerivedStage) :
    Except String (Array DerivedStage) := do
  let n := g.hosts.size
  let mut stages := prior
  for r in [0:n] do
    let src := g.hosts[r]!
    let entry ← lookup src
    for ch in [0:g.tree.channels] do
      let (off, sz) := chunkBounds g.totalBytes g.tree.channels ch
      for edge in g.tree.sends ch r do
        let dst := g.hosts[edge.target]!
        let (atEntry, waits) := g.tree.waits edge
        let (loc, inb, b) := if atEntry then entry else ([], [], 0)
        let bytes := b + waits.length * sz
        require g.line (bytes ≤ Collective.maxU64) "tree inbound join exceeds u64"
        stages := stages.push ⟨treePos g edge, src, dst, carrierFor src dst,
          off, sz, 0, 0, g.startNs, g.totalBytes, g.mtu,
          loc, waits.map (treePos g) ++ inb, bytes⟩
  return stages

/-- Every channel's first step of the first phase looks up the group's entry. Each
later step waits for the step before it on the same ring. -/
private def ringStages (g : GroupDecl) (alg : Algorithm) (carrierFor : Nat → Nat → String)
    (lookup : Nat → Except String (Recursive.Waits StagePos)) (prior : Array DerivedStage) :
    Except String (Array DerivedStage) := do
  let n := g.hosts.size
  let mut stages := prior
  let phases := ringPhases alg
  let mut prevPhase : Option Phase := none
  for phase in phases do
    for ch in [0:g.numChannels] do
      for r in [0:n] do
        let src := g.hosts[r]!
        let prev := g.prevRank ch r
        let dst := g.hosts[g.nextRank ch r]!
        let car := carrierFor src dst
        for s in [1:n] do
          let (off, sz) := g.ringChunk alg phase ch r s
          let (loc, inb, b) ←
            if s > 1 then
              pure ([StagePos.collective g.id phase ch r (s - 1)],
                [StagePos.collective g.id phase ch prev (s - 1)], sz)
            else if let some first := prevPhase then
              pure ([StagePos.collective g.id first ch r (n - 1)],
                [StagePos.collective g.id first ch prev (n - 1)], sz)
            else
              lookup src
          stages := stages.push ⟨StagePos.collective g.id phase ch r s, src, dst, car,
            off, sz, 0, 0, g.startNs, g.totalBytes, g.mtu, loc, inb, b⟩
    prevPhase := some phase
  return stages

private def deriveStages (groups : Array GroupDecl) (named : Std.HashMap String Nat)
    (rail : Option Rail) :
    Except String (Std.HashMap StagePos DerivedStage × Std.HashMap (Nat × Nat) Nat) := do
  let mut stages : Array DerivedStage := #[]
  let mut a2aPeers : Std.HashMap (Nat × Nat) Nat := ∅
  let mut a2aRow : Std.HashMap (Nat × Nat) Nat := ∅
  let mut a2aCol : Std.HashMap (Nat × Nat) Nat := ∅
  let useLoadModel := (rail.map (·.loadModel)).getD false
  let fuel := groups.size + 1
  for g in groups do
    match g.kind with
    | .compute | .folded =>
      for r in [0:g.hosts.size] do
        let h := g.hosts[r]!
        let (loc, inb, b) ← collectDeps groups named g.after h fuel
        stages := stages.push ⟨StagePos.compute g.id r, h, h, "compute", 0, 0, g.durationNs, 0,
          0, 0, 0, loc, inb, b⟩
    | .collective =>
      let n := g.hosts.size
      if n ≤ 1 || g.totalBytes == 0 then continue
      let some alg := g.algorithm | throw "missing algorithm"
      let carrierFor := fun src dst =>
        if (rail.map (sameServer · src dst)).getD false then "notify" else g.transport
      match alg with
      | .nvlsAllReduce =>
        let some r := rail | throw "NVLS requires rail.csv"
        stages ← nvlsStages g r.nvlinkRateBps
          (fun src => collectDeps groups named g.after src fuel) stages
      | .broadcast =>
        stages ← broadcastStages g carrierFor
          (fun src => collectDeps groups named g.after src fuel) stages
      | .hierarchicalAllReduce =>
        stages ← hierarchyStages g carrierFor
          (fun src => collectDeps groups named g.after src fuel) stages
      | .recursiveAllReduce | .recursiveReduceScatter | .recursiveAllGather =>
        stages ← recursiveStages g alg carrierFor
          (fun src => collectDeps groups named g.after src fuel) stages
      | .treeAllReduce =>
        stages ← treeStages g carrierFor
          (fun src => collectDeps groups named g.after src fuel) stages
      | .allToAll =>
        for r in [0:n] do
          let src := g.hosts[r]!
          let (loc, inb, b) ← collectDeps groups named g.after src fuel
          for s in [1:n] do
            let dst := g.hosts[(r + s) % n]!
            let sz := g.pairBytes.getD (r * n + (r + s) % n) 0
            if sz == 0 then continue
            let car := carrierFor src dst
            if car == "notify" then
              if useLoadModel then
                a2aRow := a2aRow.insert (g.id, src) (a2aRow.getD (g.id, src) 0 + sz)
                a2aCol := a2aCol.insert (g.id, dst) (a2aCol.getD (g.id, dst) 0 + sz)
              else
                a2aPeers := a2aPeers.insert (g.id, r) (a2aPeers.getD (g.id, r) 0 + 1)
            stages := stages.push ⟨StagePos.collective g.id .allToAll 0 r s, src, dst, car,
              0, sz, 0, 0, g.startNs, g.totalBytes, g.mtu, loc, inb, b⟩
      | .sendRecv =>
        let src := g.hosts[0]!
        let dst := g.hosts[1]!
        let (loc, inb, b) ← collectDeps groups named g.after src fuel
        stages := stages.push ⟨StagePos.collective g.id .sendRecv 0 0 1, src, dst,
          carrierFor src dst, 0, g.totalBytes, 0, 0, g.startNs, g.totalBytes, g.mtu, loc, inb, b⟩
      | _ =>
        stages ← ringStages g alg carrierFor
          (fun src => collectDeps groups named g.after src fuel) stages
  -- Derive NVLink notify delays, per-pair minimum lanes, and sender leads.
  let mut lanes : Std.HashMap (Nat × Nat) Nat := ∅
  let mut delays : Array Nat := Array.replicate stages.size 0
  for i in [0:stages.size] do
    let s := stages[i]!
    if s.carrier == "notify" then
      let some r := rail | throw "notify stage requires rail.csv"
      let delayOpt := match s.pos with
        | .collective gid .allToAll _ rank _ =>
          if r.loadModel then
            nvlinkLoadMessageDelay r s.chunk
              (a2aRow.getD (gid, s.srcPhys) 0)
              (a2aCol.getD (gid, s.dstPhys) 0)
              s.mtu
          else
            nvlinkMessageDelay r s.chunk (a2aPeers.getD (gid, rank) 1) s.mtu
        | _ => nvlinkMessageDelay r s.chunk 1 s.mtu
      let some d := delayOpt | throw "NVLink message delay overflow"
      if d < 2 then throw "NVLink message delay must be at least 2 ns"
      delays := delays.set! i d
      let pair := (s.srcPhys, s.dstPhys)
      let lane := d - 1
      lanes := lanes.insert pair (match lanes.get? pair with | some cur => min cur lane | none => lane)
  let mut map : Std.HashMap StagePos DerivedStage := ∅
  for i in [0:stages.size] do
    let mut s := stages[i]!
    if s.carrier == "notify" then
      let lane := lanes.getD (s.srcPhys, s.dstPhys) 0
      s := { s with lead := delays[i]! - lane, lane }
    map := map.insert s.pos s
  return (map, lanes)

private def sortAsc (xs : List Nat) : List Nat :=
  (xs.toArray.qsort (· < ·)).toList

private def phaseOrd : Phase → Nat
  | .reduceScatter => 0
  | .allGather => 1
  | .allToAll => 2
  | .sendRecv => 3
  | .reduce => 4
  | .broadcast => 5

private def algOrd : Algorithm → Nat
  | .ringAllReduce => 0
  | .allGather => 1
  | .reduceScatter => 2
  | .allToAll => 3
  | .sendRecv => 4
  | .treeAllReduce => 5
  | .recursiveAllReduce => 6
  | .recursiveReduceScatter => 7
  | .recursiveAllGather => 8
  | .hierarchicalAllReduce => 9
  | .broadcast => 10
  | .nvlsAllReduce => 11

private def chunkOrd : ChunkPolicy → Nat
  | .equalRemainderLast => 0
  | .uniformFloor => 1
  | .seeded => 2

private def posOrdKey (groups : Array GroupDecl) : StagePos → List Nat
  | .collective gid ph ch rank step => [0, gid, phaseOrd ph, ch, rank, step]
  | .compute gid rank =>
    -- A head's timer sorts between the gathers at lower and higher ranks.
    match Nvls.timerGroup gid with
    | none => [1, gid, 0, 0, rank, 0]
    | some parent =>
      let p := (groups.getD parent default).nvls
      let j := gid % 2^32
      [0, parent, phaseOrd .reduce, p.width + j, p.head j, 1]

private def seededOrdKey (p : SeededMatrix.Params) : List Nat :=
  [p.seed, p.matrix, p.group, if p.transpose then 1 else 0, p.experts, p.topk,
    p.tokens, p.bytesPerCopy, match p.skew with | .uniform => 0 | .zipf1 => 1]

private def cmpOpt [Ord α] : Option α → Option α → Ordering
  | none, none => .eq
  | none, some _ => .lt
  | some _, none => .gt
  | some a, some b => compare a b

private def cmpList [Ord α] : List α → List α → Ordering
  | [], [] => .eq
  | [], _ :: _ => .lt
  | _ :: _, [] => .gt
  | a :: as, b :: bs => match compare a b with | .eq => cmpList as bs | o => o

private def cmpCollectiveKey (g1 g2 : GroupDecl)
    (prio1 prio2 : Option Nat) (tr1 tr2 : Option EcmpLog.TrafficInputs) : Option Ordering :=
  let step (o : Ordering) (k : Unit → Option Ordering) : Option Ordering :=
    if o == .eq then k () else some o
  step (cmpOpt g1.issue g2.issue) fun _ =>
  step (compare (g1.algorithm.map algOrd |>.getD 0) (g2.algorithm.map algOrd |>.getD 0)) fun _ =>
  step (compare g1.hosts.size g2.hosts.size) fun _ =>
  step (cmpList g1.hosts.toList g2.hosts.toList) fun _ =>
  step (cmpList g1.sinks g2.sinks) fun _ =>
  match prio1, prio2 with
  | some p1, some p2 =>
    step (compare p1 p2) fun _ =>
    let trafficCmp : Option Ordering := match tr1, tr2 with
      | some t1, some t2 => some (cmpList t1.ordKey t2.ordKey)
      | _, _ =>
        match compare g1.startNs g2.startNs with
        | .eq =>
          if g1.transport == "tcp" && g2.transport == "tcp" then
            match cmpList [g1.mtu, g1.totalBytes] [g2.mtu, g2.totalBytes] with
            | .eq => none
            | o => some o
          else none
        | o => some o
    match trafficCmp with
    | none => none
    | some o =>
      step o fun _ =>
      step (cmpOpt g1.name g2.name) fun _ =>
      let afterCmp : Option Ordering :=
        if g1.after == g2.after then some .eq
        -- Broadcast and NVLS keys normalize the optional value to None, One or Many.
        else if g1.algorithm == some .broadcast || g1.algorithm == some .nvlsAllReduce then
          some (match compare (min 2 g1.after.length) (min 2 g2.after.length) with
            | .eq => cmpList g1.after g2.after
            | o => o)
        else if g1.after.length != 1 && g2.after.length != 1 then
          some (if g1.after.isEmpty then .lt
                else if g2.after.isEmpty then .gt
                else cmpList g1.after g2.after)
        else none
      match afterCmp with
      | none => none
      | some o =>
        step o fun _ =>
        let hasShape (g : GroupDecl) :=
          !g.channels.isEmpty || g.seeded.isSome || g.tree.channels > 0 || g.algorithm == some .broadcast
        step (compare (if hasShape g1 then 1 else 0) (if hasShape g2 then 1 else 0)) fun _ =>
        step (compare g1.broadcast.root g2.broadcast.root) fun _ =>
        let chCmp :=
          let c1 := g1.channels.toList.map Array.toList
          let c2 := g2.channels.toList.map Array.toList
          let rec go : List (List Nat) → List (List Nat) → Ordering
            | [], [] => .eq | [], _ :: _ => .lt | _ :: _, [] => .gt
            | a :: as, b :: bs => match cmpList a b with | .eq => go as bs | o => o
          go c1 c2
        step chCmp fun _ =>
        let seedCmp := match g1.seeded, g2.seeded with
          | none, none => .eq | none, some _ => .lt | some _, none => .gt
          | some s1, some s2 => cmpList (seededOrdKey s1) (seededOrdKey s2)
        step seedCmp fun _ =>
        step (compare g1.tree.channels g2.tree.channels) fun _ =>
        some (compare (g1.chunk.map chunkOrd |>.getD 0) (g2.chunk.map chunkOrd |>.getD 0))
  | _, _ => none

private def bindMessages (csv : String) (derived : Std.HashMap StagePos DerivedStage)
    (totalFlows : Nat) (groups : Array GroupDecl) :
    Except String (Std.HashMap StagePos Nat × Std.HashMap Nat DerivedStage) := do
  let header := "flow_id,group_kind,group_id,rank,phase,channel,step,src,dst,carrier,offset_bytes,chunk_bytes,lead_ns,lane_ns"
  let entries ← rows csv header fun line get => do
    let flow ← u64 (← get "flow_id")
    let kind ← get "group_kind"
    let gid ← u64 (← get "group_id")
    let rank ← u64 (← get "rank")
    let phase ← parseOpt parsePhase (← get "phase")
    let ch ← u64 (← get "channel")
    let step ← u64 (← get "step")
    let pos ← match kind, phase with
      | "collective", some ph => pure (StagePos.collective gid ph ch rank step)
      | "compute", none =>
        require line (ch == 0 && step == 0) "compute message carries ring position"
        pure (StagePos.compute gid rank)
      | _, _ => throw "invalid message group_kind or phase"
    return (line, flow, pos, ← u64 (← get "src"), ← u64 (← get "dst"), ← get "carrier",
      ← u64 (← get "offset_bytes"), ← u64 (← get "chunk_bytes"),
      ← u64 (← get "lead_ns"), ← u64 (← get "lane_ns"))
  let mut posToFlow : Std.HashMap StagePos Nat := ∅
  let mut flowToStage : Std.HashMap Nat DerivedStage := ∅
  let mut expectedFlow : Nat := totalFlows - derived.size
  let mut prevPosKey : Option (List Nat) := none
  for (line, flow, pos, src, dst, car, off, chunk, lead, lane) in entries do
    require line (flow == expectedFlow)
      s!"messages.csv flow_id {flow} disagrees with canonical suffix position {expectedFlow}"
    expectedFlow := expectedFlow + 1
    let key := posOrdKey groups pos
    require line (prevPosKey.all (fun p => cmpList p key == .lt))
      s!"messages.csv stage order disagrees with canonical FlowKey order at flow {flow}"
    prevPosKey := some key
    require line (!posToFlow.contains pos) "duplicate stage position in messages.csv"
    let some s := derived.get? pos | throw s!"line {line}: unexpected stage in messages.csv"
    require line (src == s.srcPhys && dst == s.dstPhys && car == s.carrier &&
      off == s.offset && chunk == s.chunk && lead == s.lead && lane == s.lane)
      s!"messages.csv disagrees with derived stage for flow {flow}"
    posToFlow := posToFlow.insert pos flow
    flowToStage := flowToStage.insert flow s
  unless posToFlow.size == derived.size && expectedFlow == totalFlows do
    throw s!"messages.csv missing derived stages: expected {derived.size}, found {posToFlow.size}"
  return (posToFlow, flowToStage)

private def parseInitialStages (csv : String) : Except String (Std.HashMap Nat StageBoundary) := do
  let header := "at,node_id,flow_id,group_kind,group_id,rank,phase,channel,step,offset_bytes,chunk_bytes,local,inbound,inbound_required,local_completed,inbound_bytes,activated"
  let entries ← rows csv header fun _ get => do
    return (← stamp (← get "at"), ← u64 (← get "flow_id"),
      StageBoundary.mk (← u64 (← get "node_id")) (← get "group_kind") (← u64 (← get "group_id"))
        (← u64 (← get "rank")) (← parseOpt parsePhase (← get "phase")) (← u64 (← get "channel"))
        (← u64 (← get "step")) (← u64 (← get "offset_bytes")) (← u64 (← get "chunk_bytes"))
        (← ids (← get "local")) (← ids (← get "inbound")) (← u64 (← get "inbound_required"))
        (← u64 (← get "local_completed")) (← u64 (← get "inbound_bytes"))
        (← bit (← get "activated")))
  let mut init : Std.HashMap Nat StageBoundary := ∅
  for (at_, flow, b) in entries do
    if at_ == .initial then
      if init.contains flow then throw s!"duplicate initial stage {flow}"
      init := init.insert flow b
  return init

private def checkNotifyChannels (csv : String) (hostToLp : Std.HashMap Nat Nat)
    (lanes : Std.HashMap (Nat × Nat) Nat) : Except String Unit := do
  let header := "channel_id,source,target,link_id,kind,min_delay_ns"
  let entries ← rows csv header fun _ get => do
    return (← u64 (← get "source"), ← u64 (← get "target"), ← get "kind", ← u64 (← get "min_delay_ns"))
  let mut pairs : Std.HashSet (Nat × Nat × Nat) := ∅
  for (src, dst, kind, delay) in entries do
    if kind == "remote_arrival" then pairs := pairs.insert (src, dst, delay)
  for ((srcPhys, dstPhys), lane) in lanes do
    let some srcLp := hostToLp.get? srcPhys | throw "missing notify source LP"
    let some dstLp := hostToLp.get? dstPhys | throw "missing notify target LP"
    unless pairs.contains (srcLp, dstLp, lane) do
      throw s!"missing notify channel ({srcLp} -> {dstLp}, min_delay_ns={lane}) in channels.csv"

private def expectedTimerSender (s : DerivedStage) (phase : TimerPhase) : Sender :=
  let isNotify := s.carrier == "notify"
  match phase with
  | .gated => ⟨0, 0, "blocked", 0, 0, 0, 0, 0, 0, 0⟩
  | .stopped d => ⟨0, 0, "stopped", d, 0, 0, 0, 0, 0, 0⟩
  | .armed d p => ⟨0, 0, "scheduled", d, p, 0, 0, 0, 0, 0⟩
  | .inFlight _ p =>
    ⟨if isNotify then 1 else 0, if isNotify then s.chunk else 0, "finished",
      0, p, 0, 0, 0, 0, 0⟩
  | .done d p =>
    ⟨if isNotify then 1 else 0, if isNotify then s.chunk else 0, "finished",
      d, p, 0, 0, 0, 0, 0⟩

/-- Initial and released timers use the same host and descriptor checks. -/
@[inline] private def timerMatches (e : Event) (p : Witness.Packet) (label : Stamp)
    (srcLp flow deadline : Nat) (isNotify : Bool) (chunk : Nat) : Bool :=
  let expectedKind := if isNotify then "stage_notify" else "data"
  let expectedBytes := if isNotify then chunk else 0
  e.kind == "pacing_timer" && e.key.time == deadline && e.key.phase == 1 &&
    e.key.origin == srcLp && e.target == srcLp && p.stamp == label && p.flow == flow &&
    p.kind == expectedKind && p.bytes == expectedBytes && !p.ce

@[inline] private def deliveryMatches (c : Event) (srcLp dstLp arrival payload : Nat) : Bool :=
  c.kind == "remote_arrival" && c.key.time == arrival && c.key.phase == 0 &&
    c.key.origin == srcLp && c.target == dstLp && c.payload == payload && c.hop.isNone

private def checkComputeAndNotifyRuntime (t : Trace) (flowToStage : Std.HashMap Nat DerivedStage)
    (hostToLp : Std.HashMap Nat Nat) : Except String Unit := do
  -- Index initial events by flow for compute/notify stages.
  let mut initByFlow : Std.HashMap Nat (List Event) := ∅
  for e in t.initial do
    if let some p := t.packets.get? e.payload then
      if flowToStage.contains p.flow then
        initByFlow := initByFlow.insert p.flow (e :: initByFlow.getD p.flow [])
  let mut timers : Std.HashMap Nat (DerivedStage × Nat × Nat × TimerPhase × Nat) := ∅
  let mut allocatedPackets := 0
  let mut senderRowCount := 0
  for (f, s) in flowToStage do
    let some srcLp := hostToLp.get? s.srcPhys | throw "missing host LP"
    let some dstLp := hostToLp.get? s.dstPhys | throw "missing target LP"
    let isRoot := s.localDeps.isEmpty && s.inboundDeps.isEmpty
    let evs := initByFlow.getD f []
    if s.carrier == "tcp" || s.carrier == "roce" then
      let some initSender := t.senders.get? (.initial, f) | throw s!"missing initial sender {f}"
      let some src := t.sources.get? f | throw s!"missing source {f}"
      if isRoot then
        let [e] := evs | throw s!"ungated {s.carrier} root {f} must have exactly one initial event"
        let some p := t.packets.get? e.payload | throw "missing root initial packet"
        if s.carrier == "tcp" then
          unless e.kind == "packet_arrival" && e.key.time == s.startNs && e.key.phase == 0 &&
              e.target == srcLp && e.key.origin == srcLp && p.sentTime == some s.startNs &&
              initSender.nextTime == s.startNs && initSender.status == "scheduled" do
            throw s!"ungated TCP root {f} start time disagrees with groups.csv start_ns={s.startNs}"
        else
          unless e.kind == "pacing_timer" && e.key.time == s.startNs && e.key.phase == 1 &&
              e.target == srcLp && e.key.origin == srcLp && src.first == s.startNs &&
              initSender.nextTime == s.startNs do
            throw s!"ungated RoCE root {f} start time disagrees with groups.csv start_ns={s.startNs}"
      else
        unless evs.isEmpty && initSender.status == "blocked" && initSender.nextTime == 0 &&
            (s.carrier != "roce" || src.first == 0) do
          throw s!"gated {s.carrier} stage {f} must start blocked without initial event"
      continue
    -- Compute or StageNotify stage.
    let isNotify := s.carrier == "notify"
    let phase ← if !isRoot then
        unless evs.isEmpty do throw s!"gated {s.carrier} stage {f} has initial event"
        pure TimerPhase.gated
      else
        let deadline := if isNotify then s.startNs + s.lead else s.lead
        unless deadline ≤ Collective.maxU64 do throw s!"root {s.carrier} deadline overflow"
        if deadline > t.run.stop then
          unless evs.isEmpty do throw s!"stopped root {s.carrier} stage {f} has initial event"
          pure (TimerPhase.stopped deadline)
        else
          let [e] := evs | throw s!"root {s.carrier} stage {f} missing initial pacing_timer"
          let some p := t.packets.get? e.payload | throw s!"missing initial packet for {f}"
          unless timerMatches e p .initial srcLp f deadline isNotify s.chunk do
            throw s!"root {s.carrier} stage {f} initial timer disagrees with lowering"
          allocatedPackets := allocatedPackets + 1
          pure (TimerPhase.armed deadline e.payload)
    unless t.senders.get? (.initial, f) == some (expectedTimerSender s phase) do
      throw s!"initial {s.carrier} sender mismatch for flow {f}"
    timers := timers.insert f (s, srcLp, dstLp, phase, 0)
    senderRowCount := senderRowCount + 2
  -- Index progress dispatches targeting compute/notify stages.
  let mut progressByStep : Std.HashMap Nat (List Nat) := ∅
  for (stepId, f) in t.progress do
    if timers.contains f then
      progressByStep := progressByStep.insert stepId (f :: progressByStep.getD stepId [])
  -- Replay compute/notify stages across all dispatches.
  for step in t.steps do
    let e := step.row.event
    let now := e.key.time
    let label := Stamp.step step.id
    let line := step.row.line
    for p in step.enqueued do
      require line (!timers.contains p.flow) "compute or notify stage must not enqueue wire packets"
    let mut expectedChildren : Std.HashMap Nat (List Event) := ∅
    for c in step.children do
      if let some p := t.packets.get? c.payload then
        if timers.contains p.flow then
          expectedChildren := expectedChildren.insert p.flow (c :: expectedChildren.getD p.flow [])
    -- Handle stage progress / activation on compute/notify stages.
    for f in progressByStep.getD step.id [] do
      let some (s, srcLp, dstLp, phase, firedAt) := timers.get? f | throw "missing timer state"
      let isNotify := s.carrier == "notify"
      let .gated := phase | throw s!"line {line}: progress on already-activated {s.carrier} {f}"
      let nextPhase ← if t.activated.contains (step.id, f) then
          let deadline := now + s.lead
          require line (deadline ≤ Collective.maxU64) "compute/notify deadline exceeds u64"
          if deadline > t.run.stop then
            require line ((expectedChildren.getD f []).isEmpty)
              "stopped compute/notify emitted pacing_timer"
            pure (TimerPhase.stopped deadline)
          else
            let [c] := expectedChildren.getD f []
              | throw s!"line {line}: activated {s.carrier} {f} must emit one pacing_timer"
            expectedChildren := expectedChildren.erase f
            let some p := t.packets.get? c.payload | throw "missing timer packet"
            require line (timerMatches c p label srcLp f deadline isNotify s.chunk)
              s!"activated {s.carrier} {f} pacing_timer disagrees with lead"
            allocatedPackets := allocatedPackets + 1
            pure (TimerPhase.armed deadline c.payload)
        else
          pure TimerPhase.gated
      require line (t.senders.get? (label, f) == some (expectedTimerSender s nextPhase))
        s!"{s.carrier} sender mismatch at progress dispatch for flow {f}"
      timers := timers.insert f (s, srcLp, dstLp, nextPhase, firedAt)
      senderRowCount := senderRowCount + 1
    -- Handle timer firing or notify delivery of this dispatch itself.
    if let some pkt := step.packet then
      if let some (s, srcLp, dstLp, phase, _) := timers.get? pkt.flow then
        let f := pkt.flow
        let isNotify := s.carrier == "notify"
        if e.kind == "pacing_timer" then
          let .armed deadline payload := phase
            | throw s!"line {line}: unexpected pacing_timer for {s.carrier} {f}"
          require line (now == deadline && e.payload == payload && e.key.origin == srcLp &&
            e.target == srcLp && step.row.disposition.isEmpty)
            s!"{s.carrier} {f} pacing_timer does not match armed deadline or host"
          let nextPhase ← if isNotify then
              let arrival := now + s.lane
              require line (arrival ≤ Collective.maxU64) "notify arrival exceeds u64"
              let [c] := expectedChildren.getD f []
                | throw s!"line {line}: notify {f} must emit one remote_arrival"
              expectedChildren := expectedChildren.erase f
              require line (deliveryMatches c srcLp dstLp arrival payload)
                s!"notify {f} remote_arrival disagrees with lane={s.lane}"
              pure (TimerPhase.inFlight arrival payload)
            else
              pure (TimerPhase.done deadline payload)
          let expectedSnd : Sender := ⟨if isNotify then 1 else 0, if isNotify then s.chunk else 0,
            "finished", deadline, payload, 0, 0, 0, 0, 0⟩
          require line (t.senders.get? (label, f) == some expectedSnd)
            s!"{s.carrier} {f} post-timer sender mismatch"
          timers := timers.insert f (s, srcLp, dstLp, nextPhase, deadline)
          senderRowCount := senderRowCount + 1
        else if e.kind == "remote_arrival" && isNotify then
          let .inFlight arrival payload := phase
            | throw s!"line {line}: unexpected remote_arrival for notify {f}"
          require line (now == arrival && e.payload == payload && e.key.origin == srcLp &&
            e.target == dstLp && e.hop.isNone && step.row.disposition.isEmpty)
            s!"notify {f} remote_arrival disagrees with expected lane delivery"
          let firedAt := arrival - s.lane
          timers := timers.insert f (s, srcLp, dstLp, TimerPhase.done firedAt payload, firedAt)
        else
          throw s!"line {line}: unexpected event {e.kind} for {s.carrier} {f}"
    require line expectedChildren.isEmpty "unexpected child event for compute or notify stage"
  -- Verify final boundary senders, residency, and exact counts.
  for (f, (s, _, _, phase, firedAt)) in timers do
    let expectedFinal := match phase with
      | .inFlight _ p =>
        let isNotify := s.carrier == "notify"
        ⟨if isNotify then 1 else 0, if isNotify then s.chunk else 0, "finished",
          firedAt, p, 0, 0, 0, 0, 0⟩
      | other => expectedTimerSender s other
    unless t.senders.get? (.final, f) == some expectedFinal do
      throw s!"final {s.carrier} sender mismatch for flow {f}"
    match phase with
    | .armed _ p | .inFlight _ p =>
      unless t.resident.contains p do throw s!"live {s.carrier} packet {p} missing at cut"
    | .done _ p =>
      unless !t.resident.contains p do throw s!"completed {s.carrier} packet {p} still resident"
    | _ => pure ()
  let actualSenderRows := t.senders.fold (fun n k _ => if timers.contains k.2 then n + 1 else n) 0
  let actualPackets := t.packets.fold (fun n _ p => if p.kind != "pfc" && timers.contains p.flow then n + 1 else n) 0
  unless actualSenderRows == senderRowCount && actualPackets == allocatedPackets do
    throw "extra compute or notify sender observation or packet"

def check (t : Trace) (routingCsv flowsCsv linksCsv groupsCsv messagesCsv railCsv channelsCsv
    stagesCsv : String) : Except String Unit := do
  let rail ← parseRail railCsv
  let net ← EcmpLog.checkRoutes routingCsv flowsCsv linksCsv t.run.seed
  let hostToLp := Std.HashMap.ofList (net.manifest.hosts.map fun h => (h.hostId, h.hostLp))
  let manifestFlows := net.manifest.flows.toArray
  if net.manifest.policy == .simAiEcmp then
    let some r := rail | throw "simai_ecmp requires rail.csv"
    match net.manifest.topology with
    | .spectrumX _ gps _ _ _ =>
      unless gps == r.gpusPerServer do
        throw "rail.csv gpus_per_server disagrees with routing.csv"
    | _ => throw "invalid SpectrumX topology_params in routing.csv"
  let (groups, named) ← parseGroups groupsCsv hostToLp rail manifestFlows.size
  let (derived, lanes) ← deriveStages groups named rail
  unless derived.size ≤ manifestFlows.size do
    throw s!"derived stages {derived.size} exceed routing manifest flows {manifestFlows.size}"
  let (posToFlow, flowToStage) ← bindMessages messagesCsv derived manifestFlows.size groups
  -- Verify collective groups are sorted in canonical CollectiveKey order (leading with `issue`)
  -- and derive per-group duplicate ordinals for routing.csv `collective_stage` keys.
  let mut groupPrio : Std.HashMap Nat Nat := ∅
  let mut groupTraffic : Std.HashMap Nat EcmpLog.TrafficInputs := ∅
  let mut groupSize : Std.HashMap Nat Nat := ∅
  for (f, s) in flowToStage do
    if let .collective gid _ _ _ _ := s.pos then
      if !groupPrio.contains gid then
        if let some src := t.sources.get? f then
          groupPrio := groupPrio.insert gid src.priority
      if !groupTraffic.contains gid then
        if let some decl := manifestFlows[f]? then
          if let some tr := decl.traffic then
            groupTraffic := groupTraffic.insert gid tr
  let mut prevColl : Option GroupDecl := none
  let mut groupDup : Std.HashMap Nat (Option Nat) := ∅
  let mut curDup : Option Nat := some 0
  for g in groups do
    if g.kind != .collective then continue
    groupSize := groupSize.insert g.id g.hosts.size
    if let some prev := prevColl then
      match cmpCollectiveKey prev g (groupPrio.get? prev.id) (groupPrio.get? g.id)
          (groupTraffic.get? prev.id) (groupTraffic.get? g.id) with
      | some .gt =>
        throw s!"collective group {g.id} precedes group {prev.id} in canonical issue/key order"
      | some .eq => curDup := curDup.map (· + 1)
      | some .lt => curDup := some 0
      | none => curDup := none
    groupDup := groupDup.insert g.id curDup
    prevColl := some g
  checkNotifyChannels channelsCsv hostToLp lanes
  let initStages ← parseInitialStages stagesCsv
  unless initStages.size == flowToStage.size do
    throw s!"stages.csv initial count {initStages.size} disagrees with derived stages {flowToStage.size}"
  -- Verify every non-stage flow has no compute/notify carrier and is not a collective stage in routing.csv.
  for (f, src) in t.sources do
    if !flowToStage.contains f then
      unless src.kind != "compute" && src.kind != "notify" do
        throw s!"undeclared {src.kind} flow {f} missing from messages.csv"
      if let some decl := manifestFlows[f]? then
        match decl.key with
        | .collectiveStage .. | .nonRouted =>
          throw s!"undeclared stage flow {f} in routing.csv"
        | _ =>
          if src.kind == "tcp" then
            let some tr := decl.traffic | throw s!"missing TCP traffic declaration for flow {f}"
            unless src.first == tr.initialDelayNs do
              throw s!"TCP flow {f} first_ns {src.first} disagrees with routing.csv initial_delay {tr.initialDelayNs}"
  -- Verify every derived stage against routing.csv, sources.csv, and initial stages.csv.
  for (f, s) in flowToStage do
    let some srcLp := hostToLp.get? s.srcPhys | throw "missing host LP"
    let some dstLp := hostToLp.get? s.dstPhys | throw "missing target LP"
    let some decl := manifestFlows[f]? | throw s!"flow {f} missing from routing.csv"
    let expectRouted := s.carrier == "tcp" || s.carrier == "roce"
    unless decl.routed == expectRouted && decl.srcHost == s.srcPhys && decl.dstHost == s.dstPhys do
      throw s!"routing.csv disagrees with derived stage for flow {f}"
    if expectRouted then
      let .collective gid ph ch rank step := s.pos
        | throw s!"routed flow {f} is not a collective stage"
      let .collectiveStage fc dupOrd rPh rCh rRank rStep := decl.key
        | throw s!"routing.csv flow {f} missing collective_stage key_fields"
      let expFc := groupSize.getD gid 0
      let expDup := groupDup.getD gid none
      unless fc == expFc && expDup.all (· == dupOrd) && rPh == phaseOrd ph &&
          rCh == ch && rRank == rank && rStep == step do
        throw s!"routing.csv collective_stage key_fields disagree with groups.csv for flow {f}"
      let some tr := decl.traffic | throw s!"routing.csv flow {f} missing traffic_fields"
      let .bytes declTotal := tr.termination | throw s!"routing.csv flow {f} must be byte-terminated"
      unless tr.initialDelayNs == s.startNs && tr.packetSizeBytes == s.mtu &&
          declTotal == s.totalBytes do
        throw s!"routing.csv traffic fields disagree with groups.csv for flow {f}"
    else
      unless decl.key == .nonRouted do
        throw s!"routing.csv non-routed stage flow {f} must have non_routed key_kind"
    let some src := t.sources.get? f | throw s!"flow {f} missing from sources.csv"
    unless src.node == srcLp && src.target == dstLp && src.kind == s.carrier do
      throw s!"sources.csv endpoints or carrier disagree with derived stage for flow {f}"
    match s.carrier with
    | "compute" =>
      unless src.first == 0 && src.interval == s.lead && src.size == 0 && src.total == 0 do
        throw s!"sources.csv compute timing disagrees with lowering for flow {f}"
    | "notify" =>
      unless src.first == s.lane && src.interval == s.lead &&
          src.size == s.chunk && src.total == s.chunk do
        throw s!"sources.csv notify timing or size disagrees with lowering for flow {f}"
    | _ =>
      let expFirst := if s.localDeps.isEmpty && s.inboundDeps.isEmpty then s.startNs else 0
      unless src.size == s.mtu && src.total == s.chunk &&
          (s.carrier != "tcp" || src.first == expFirst) do
        throw s!"sources.csv transport mtu, chunk or start disagrees with lowering for flow {f}"
    let some b := initStages.get? f | throw s!"flow {f} missing from initial stages.csv"
    let resolveList := fun (ps : List StagePos) => do
      let mapped ← ps.mapM fun p =>
        match posToFlow.get? p with
        | some id => pure id
        | none => throw s!"missing dependency stage flow for flow {f}"
      return sortAsc mapped
    let expLocal ← resolveList s.localDeps
    let expInbound ← resolveList s.inboundDeps
    let expectedB : StageBoundary := match s.pos with
      | .collective gid ph ch r step =>
        ⟨srcLp, "collective", gid, r, some ph, ch, step, s.offset, s.chunk,
          expLocal, expInbound, s.inboundBytes, 0, 0, expLocal.isEmpty && expInbound.isEmpty⟩
      | .compute gid r =>
        ⟨srcLp, "compute", gid, r, none, 0, 0, 0, 0,
          expLocal, expInbound, s.inboundBytes, 0, 0, expLocal.isEmpty && expInbound.isEmpty⟩
    unless b == expectedB do
      throw s!"initial stages.csv disagrees with derived DAG for flow {f}"
  checkComputeAndNotifyRuntime t flowToStage hostToLp

/-- Check the runtime witnesses and replay transport in `dir` before checking the lowering
witnesses (`routing`, `groups`, `messages`, `rail`). -/
def checkDirectory (dir : String) : IO UInt32 := do
  let read := fun (stem : String) => IO.FS.readFile (System.FilePath.mk dir / (stem ++ ".csv"))
  match ← Transport.readAndCheck dir with
  | .error error => IO.eprintln s!"REJECT: {error}"; return 1
  | .ok t =>
    let routing ← read "routing"
    let flows ← read "flows"
    let links ← read "links"
    let groups ← read "groups"
    let messages ← read "messages"
    let rail ← read "rail"
    let channels ← read "channels"
    let stages ← read "stages"
    match check t routing flows links groups messages rail channels stages with
    | .ok _ => IO.println "ACCEPT"; return 0
    | .error error => IO.eprintln s!"REJECT: {error}"; return 1

end LeanGuard.Days.CollectiveWitness
