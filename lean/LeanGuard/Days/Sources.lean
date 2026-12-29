import LeanGuard.Days.EcmpEventLog
import LeanGuard.Days.Turn
import LeanGuard.Shared.Witness

/-! Replay ordinary data generators from the input grid. Closed-loop and stage
generators share the source inventory, but their own checkers own their steps. -/

namespace LeanGuard.Days.Sources

open LeanGuard.Shared LeanGuard.Shared.Witness
open LeanGuard.Days.MechanismEventLog.EcmpLog (Network)

def sourceHeader :=
  "node_id,flow_id,kind,first_ns,interval_ns,packet_size_bytes,termination,limit,rate_numerator_bps,rate_denominator,feedback_size_bytes,algorithm"

def senderHeader :=
  "at,node_id,flow_id,packets_emitted,bytes_emitted,status,next_time_ns,next_payload,feedback_arrivals,outstanding_bytes,unacknowledged_bytes,rate_numerator_bps"

structure Source where
  node : Nat
  first : Nat
  interval : Nat
  size : Nat
  duration : Bool
  limit : Nat

private def declarations (net : Network) (csv : String) :
    Except String (Std.HashMap Nat String × Std.HashMap Nat Source × Std.HashMap Nat (Nat × Nat)) := do
  let flows := net.manifest.flows.toArray
  let records ← rows csv sourceHeader
      fun _ get => do
    let n := fun name => do u64 (← get name)
    let id ← n "flow_id"
    let node ← n "node_id"
    let kind ← get "kind"
    let some f := net.flows.get? id | throw "unknown source flow"
    unless f.source == node do throw "source owner mismatch"
    let some decl := flows[id]? | throw "unknown source declaration"
    let feedback ← get "feedback_size_bytes"
    let expected := match decl.traffic.map (·.kind) with
      | none => if f.source == f.target then "compute" else "notify"
      | some .constant => "constant"
      | some .tcpReno | some .tcpCubic | some .tcpDctcp => "tcp"
      | some (.roceDcqcn ..) | some (.roceLineRate ..) => "roce"
      | some (.roceSwift ..) => "swift"
      | some (.roceHpcc ..) => "hpcc"
    unless kind == expected do throw "source kind disagrees with routing manifest"
    if kind == "tcp" then
      let some t := decl.traffic | throw "missing TCP traffic declaration"
      let .bytes limit := t.termination | throw "TCP source must be byte-terminated"
      let expAlg := match t.kind with
        | .tcpReno => "Reno"
        | .tcpCubic => "CUBIC"
        | .tcpDctcp => "DCTCP"
        | _ => ""
      let first ← n "first_ns"
      let size ← n "packet_size_bytes"
      let lim ← n "limit"
      let fb ← u64 feedback
      let isStage := match decl.key with | .collectiveStage .. => true | _ => false
      unless (← get "interval_ns").isEmpty && (← get "termination") == "bytes" &&
          size > 0 && size == t.packetSizeBytes && lim > 0 && fb > 0 &&
          (← get "algorithm") == expAlg && (← get "rate_numerator_bps").isEmpty &&
          (← get "rate_denominator").isEmpty &&
          (if isStage then first == 0 || first == t.initialDelayNs
           else lim == limit && first == t.initialDelayNs) do
        throw s!"TCP source {id} disagrees with routing manifest"
      return (id, kind, none, if isStage then none else some (node, first))
    if kind == "roce" then
      if let some t := decl.traffic then
        if let .roceLineRate .. := t.kind then
          let .bytes limit := t.termination | throw "NoCC RoCE source must be byte-terminated"
          let some hostLinkId := f.route.head? | throw s!"missing host link for NoCC RoCE flow {id}"
          let some hostLink := net.links.get? hostLinkId | throw s!"unknown host link {hostLinkId}"
          let size ← n "packet_size_bytes"
          let lim ← n "limit"
          let rate ← n "rate_numerator_bps"
          let den ← n "rate_denominator"
          let isStage := match decl.key with | .collectiveStage .. => true | _ => false
          unless hostLink.source == node && hostLink.rate ≥ 3 && rate == hostLink.rate &&
              den == 1 && size > 0 && size == t.packetSizeBytes &&
              (← get "termination") == "bytes" && lim > 0 && (isStage || lim == limit) &&
              (← get "algorithm") == "none" && feedback.isEmpty do
            throw s!"NoCC RoCE source {id} disagrees with host link rate or MTU"
      return (id, kind, none, none)
    unless kind == "constant" do return (id, kind, none, none)
    let some t := decl.traffic | throw "missing traffic declaration"
    let (mode, limit) := match t.termination with
      | .bytes b => ("bytes", b)
      | .durationNs d => ("duration_ns", d)
    let first ← n "first_ns"
    let interval ← n "interval_ns"
    let size ← n "packet_size_bytes"
    unless size > 0 && interval > 0 && first == t.initialDelayNs &&
        interval == t.intervalNs && size == t.packetSizeBytes && (← get "termination") == mode &&
        (← n "limit") == limit && (← get "algorithm").isEmpty && feedback.isEmpty do
      throw "source grid, size or termination mismatch"
    unless (← get "rate_numerator_bps").isEmpty && (← get "rate_denominator").isEmpty do
      throw "unexpected rate on constant source"
    return (id, kind, some (Source.mk node first interval size (mode == "duration_ns") limit), none)
  let mut kinds := ∅
  let mut inputs := ∅
  let mut tcpStarts := ∅
  for (id, kind, input, tcpStart) in records do
    if kinds.contains id then throw s!"duplicate source {id}"
    kinds := kinds.insert id kind
    if let some g := input then inputs := inputs.insert id g
    if let some ts := tcpStart then tcpStarts := tcpStarts.insert id ts
  unless kinds.size == net.flows.size do throw "missing source declaration"
  return (kinds, inputs, tcpStarts)

structure Sender where
  count : Nat
  bytes : Nat
  status : Turn.Status
  time : Nat
  payload : Nat
  deriving BEq

private def Sender.active (s : Sender) := s.status == .scheduled

private def parseStatus : String → Except String Turn.Status
  | "scheduled" => pure .scheduled
  | "finished" => pure .finished
  | "stopped" => pure .stopped
  | other => throw s!"invalid constant source status: '{other}'"

private def snapshots (csv : String) (inputs : Std.HashMap Nat Source) (last : Nat) :
    Except String (Std.HashMap (Nat × Nat) Sender) := do
  let records ← rows csv senderHeader
      fun _ get => do
    let n := fun name => do u64 (← get name)
    let id ← n "flow_id"
    let some g := inputs.get? id | return none
    let index ← match ← stamp (← get "at") with
      | .initial => pure 0
      | .final => pure (last + 1)
      | .step i => do
        if i > last then throw "source step past cut"
        pure i
    unless g.node == (← n "node_id") && (← get "rate_numerator_bps").isEmpty &&
        (← n "feedback_arrivals") + (← n "outstanding_bytes") + (← n "unacknowledged_bytes") == 0 do
      throw "source owner, rate or feedback mismatch"
    return some ((id, index), Sender.mk (← n "packets_emitted") (← n "bytes_emitted")
      (← parseStatus (← get "status")) (← n "next_time_ns") (← n "next_payload"))
  let records := records.filterMap id
  let table := Std.HashMap.ofList records
  unless table.size == records.length do throw "duplicate source state"
  return table

private def Source.start (g : Source) (payload : Nat) : Sender :=
  if g.limit == 0 then ⟨0, 0, .finished, 0, 0⟩ else ⟨0, 0, .scheduled, g.first, payload⟩

def Source.step (g : Source) (s : Sender) (stop nextPayload : Nat) : Sender :=
  let bytes := s.bytes + g.size
  let next := s.time + g.interval
  let done := if g.duration then next ≥ g.first + g.limit else bytes ≥ g.limit
  let status : Turn.Status := if done then .finished else if next > stop then .stopped else .scheduled
  ⟨s.count + 1, bytes, status, if done then s.time else next,
    if status == .scheduled then nextPayload else s.payload⟩

/-- Each active sender must have exactly one scheduled packet. The event
inventory then requires either its dispatch or its presence beyond the cut. -/
def check (net : Network) (run : Run) (fresh : Bool) (sources senders : String)
    (events : List EventRow) (packets : Std.HashMap Nat Witness.Packet) :
    Except String (Std.HashMap Nat String) := do
  let (kinds, inputs, tcpStarts) ← declarations net sources
  if fresh && !tcpStarts.isEmpty then
    let initRows ← rows senders senderHeader fun _ get => do
      if (← stamp (← get "at")) == .initial then
        let id ← u64 (← get "flow_id")
        if tcpStarts.contains id then
          return some (id, (← u64 (← get "node_id"), ← u64 (← get "next_time_ns"),
            ← u64 (← get "next_payload"), ← get "status"))
      return none
    let initTcp := Std.HashMap.ofList (initRows.filterMap id)
    let mut pendingStart : Std.HashMap Nat (Nat × Nat × Nat × Nat) := ∅
    for row in events do
      if row.stamp == .initial && row.action == "pending" && row.event.kind == "packet_arrival" then
        if let some p := packets.get? row.event.payload then
          if tcpStarts.contains p.flow then
            pendingStart := pendingStart.insert p.flow
              (row.event.target, row.event.key.origin, row.event.key.time, row.event.payload)
    for (id, (node, first)) in tcpStarts do
      let some (owner, nextTime, nextPayload, st) := initTcp.get? id
        | throw s!"missing initial TCP sender {id}"
      unless owner == node && st == "scheduled" && nextTime == first &&
          pendingStart.get? id == some (node, node, first, nextPayload) &&
          (packets.get? nextPayload).any (fun p => p.flow == id && p.kind == "tcp_data" && p.sentTime == some first) do
        throw s!"fresh TCP flow {id} at node {node} disagrees with declared initial_delay {first}"
  if inputs.isEmpty then return kinds
  let history ← snapshots senders inputs run.dispatches
  let mut current : Std.HashMap Nat Sender := ∅
  let mut due : Std.HashMap Nat Stamp := ∅
  for (id, g) in inputs do
    let some s := history.get? (id, 0) | throw s!"missing initial source state {id}"
    if fresh && s != g.start s.payload then throw s!"invalid fresh source state {id}"
    current := current.insert id s
    if s.active then due := due.insert id .initial
  let mut steps := 0
  let mut allocated := if fresh then due.size else 0
  for row in events do
    let e := row.event
    for id in row.enqueued do
      if (packets.get? id).any (fun p => inputs.contains p.flow) then
        require row.line (e.kind == "packet_arrival" && e.payload == id && row.action == "dispatch")
          "unexpected source injection"
    unless e.kind == "packet_arrival" || e.kind == "pacing_timer" do continue
    let p ← requireSome row.line "source descriptor" (packets.get? e.payload)
    let some g := inputs.get? p.flow | continue
    let s ← requireSome row.line "source state" (current.get? p.flow)
    require row.line (s.active && e.kind == "packet_arrival" && e.key.phase == 0 &&
      e.key.time == s.time && e.target == g.node && e.key.origin == g.node &&
      e.payload == s.payload && e.hop.isNone)
      "source event mismatch"
    require row.line (p.kind == "data" && !p.ce && p.bytes == g.size)
      "source packet kind, size or CE mismatch"
    match row.action, row.stamp with
    | "pending", .final => pure ()
    | "pending", .initial | "child", .step _ =>
      require row.line (due.get? p.flow == some row.stamp &&
        (row.stamp != .initial || p.stamp == .initial)) "unexpected source event"
      due := due.erase p.flow
    | "dispatch", .step n =>
      require row.line (run.includes s.time && !due.contains p.flow) "source event outside cut"
      let actual ← requireSome row.line "source step" (history.get? (p.flow, n))
      let next := g.step s run.stop actual.payload
      require row.line (row.enqueued == [p.payload]) "source injection mismatch"
      require row.line (actual == next) "source transition mismatch"
      if next.active then
        due := due.insert p.flow row.stamp
        allocated := allocated + 1
        require row.line ((packets.get? next.payload).any (fun q => q.stamp == row.stamp && q.flow == p.flow))
          "source successor allocation mismatch"
      current := current.insert p.flow next
      steps := steps + 1
    | _, _ => throw s!"line {row.line}: invalid source event"
  unless due.isEmpty && steps + 2 * inputs.size == history.size do throw "incomplete source history"
  let actual := packets.fold (fun n _ p =>
    if p.kind == "data" && (fresh || p.stamp != .initial) && inputs.contains p.flow then n + 1 else n) 0
  unless actual == allocated do throw "unexpected source descriptor"
  for (id, s) in current do
    unless history.get? (id, run.dispatches + 1) == some s && !(s.active && run.includes s.time) do
      throw s!"invalid final source state {id}"
  return kinds

end LeanGuard.Days.Sources
