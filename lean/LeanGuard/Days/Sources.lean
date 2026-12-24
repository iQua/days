import LeanGuard.Days.EcmpEventLog
import LeanGuard.Days.MechanismEventLog
import LeanGuard.Days.Roce.Semantics
import LeanGuard.Shared.Witness

/-! Replay ordinary data generators from the input grid. Closed-loop and stage
generators share the source inventory, but their own checkers own their steps. -/

namespace LeanGuard.Days.Sources

open LeanGuard.Shared LeanGuard.Shared.Witness LeanGuard.Days.Semantics
open LeanGuard.Days.MechanismEventLog (parseStatus)
open LeanGuard.Days.MechanismEventLog.EcmpLog (Network)

def sourceHeader :=
  "node_id,flow_id,kind,first_ns,interval_ns,packet_size_bytes,termination,limit,rate_numerator_bps,rate_denominator,feedback_size_bytes,algorithm"

def senderHeader :=
  "at,node_id,flow_id,packets_emitted,bytes_emitted,status,next_time_ns,next_payload,feedback_arrivals,outstanding_bytes,unacknowledged_bytes,credit_quanta,rate_numerator_bps"

structure Source where
  node : Nat
  first : Nat
  interval : Nat
  size : Nat
  duration : Bool
  limit : Nat
  rate : Option Rate.State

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
      | some (.dcqcn _) => if feedback.isEmpty then "rate" else "dcqcn"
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
          let interval ← n "interval_ns"
          let size ← n "packet_size_bytes"
          let lim ← n "limit"
          let rate ← n "rate_numerator_bps"
          let den ← n "rate_denominator"
          let isStage := match decl.key with | .collectiveStage .. => true | _ => false
          unless hostLink.source == node && hostLink.rate ≥ 3 && rate == hostLink.rate &&
              den == 1 && size > 0 && size == t.packetSizeBytes &&
              interval == (size * (8 * 10 ^ 9) + hostLink.rate - 1) / hostLink.rate &&
              (← get "termination") == "bytes" && lim > 0 && (isStage || lim == limit) &&
              (← get "algorithm") == "none" && feedback.isEmpty do
            throw s!"NoCC RoCE source {id} disagrees with host link rate or MTU"
      return (id, kind, none, none)
    unless kind == "constant" || kind == "rate" do return (id, kind, none, none)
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
    -- Standalone Rate uses the image API on a lowered DCQCN flow. The image
    -- supplies the denominator and the manifest fixes the original numerator.
    let mut rate := none
    if let .dcqcn d := t.kind then
      let num ← n "rate_numerator_bps"
      let den ← n "rate_denominator"
      let r : Rate.State := ⟨num, den, interval, size, limit, 0, 0⟩
      unless mode == "bytes" && limit > 0 && num > 0 && den > 0 && Nat.gcd num den == 1 &&
          num == d.initialRateBps && interval == d.pacingIntervalNs &&
          Rate.tickCredit r ≤ Rate.packetCost r size do throw "invalid rational source rate"
      rate := some r
    else
      unless (← get "rate_numerator_bps").isEmpty && (← get "rate_denominator").isEmpty do
        throw "unexpected rate on constant source"
    return (id, kind, some (Source.mk node first interval size (mode == "duration_ns") limit rate), none)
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
  status : Rate.Status
  time : Nat
  payload : Nat
  credit : Nat
  deriving BEq

private def Sender.active (s : Sender) := s.status == .scheduled || s.status == .blocked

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
    let credit ← parseOpt parseNat (← get "credit_quanta")
    unless g.node == (← n "node_id") && credit.isSome == g.rate.isSome &&
        (← parseOpt u64 (← get "rate_numerator_bps")) == g.rate.map (·.rateNumeratorBitsPerSecond) &&
        (← n "feedback_arrivals") + (← n "outstanding_bytes") + (← n "unacknowledged_bytes") == 0 do
      throw "source owner, rate or feedback mismatch"
    return some ((id, index), Sender.mk (← n "packets_emitted") (← n "bytes_emitted")
      (← parseStatus (← get "status")) (← n "next_time_ns") (← n "next_payload") (credit.getD 0))
  let records := records.filterMap id
  let table := Std.HashMap.ofList records
  unless table.size == records.length do throw "duplicate source state"
  return table

private def Source.packet (g : Source) (bytes : Nat) :=
  if g.rate.isSome then min g.size (g.limit - bytes) else g.size

private def Source.start (g : Source) (payload : Nat) : Sender :=
  if g.limit == 0 then ⟨0, 0, .finished, 0, 0, 0⟩ else
  let blocked := g.rate.any (fun r => Rate.tickCredit r < Rate.packetCost r (g.packet 0))
  ⟨0, 0, if blocked then .blocked else .scheduled, g.first, payload, 0⟩

def Source.step (g : Source) (s : Sender) (stop nextPayload : Nat) : Sender :=
  let (bytes, credit, status) := match g.rate with
    | some r =>
      let result := Rate.tick { r with emittedBytes := s.bytes, creditQuanta := s.credit }
        (g.packet s.bytes) s.time stop
      (result.state.emittedBytes, result.state.creditQuanta, result.nextStatus)
    | none =>
      let total := s.bytes + g.size
      let next := s.time + g.interval
      let done := if g.duration then next ≥ g.first + g.limit else total ≥ g.limit
      (total, 0, if done then .finished else if next > stop then .stopped else .scheduled)
  let emitted := bytes > s.bytes
  let time := if status == .finished then s.time else s.time + g.interval
  let allocate := emitted && (status == .scheduled || status == .blocked)
  ⟨s.count + (if emitted then 1 else 0), bytes, status, time,
    if allocate then nextPayload else s.payload, credit⟩

/-- Each active sender must have exactly one scheduled tick. The event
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
    let tick := e.kind == "packet_arrival" || e.kind == "pacing_timer"
    for id in row.enqueued do
      if (packets.get? id).any (fun p => inputs.contains p.flow) then
        require row.line (tick && e.payload == id && row.action == "dispatch") "unexpected source injection"
    unless tick do continue
    let p ← requireSome row.line "source descriptor" (packets.get? e.payload)
    let some g := inputs.get? p.flow | continue
    let s ← requireSome row.line "source state" (current.get? p.flow)
    let (kind, phase) := if g.rate.isSome then ("pacing_timer", 1) else ("packet_arrival", 0)
    require row.line (s.active && e.kind == kind && e.key.phase == phase && e.key.time == s.time &&
      e.target == g.node && e.key.origin == g.node && e.payload == s.payload && e.hop.isNone)
      "source tick mismatch"
    require row.line (p.kind == "data" && !p.ce && p.bytes == g.packet s.bytes)
      "source packet kind, size or CE mismatch"
    match row.action, row.stamp with
    | "pending", .final => pure ()
    | "pending", .initial | "child", .step _ =>
      require row.line (due.get? p.flow == some row.stamp &&
        (row.stamp != .initial || p.stamp == .initial)) "unexpected source timer"
      due := due.erase p.flow
    | "dispatch", .step n =>
      require row.line (run.includes s.time && !due.contains p.flow) "source tick outside cut"
      let actual ← requireSome row.line "source step" (history.get? (p.flow, n))
      let next := g.step s run.stop actual.payload
      let sent := s.bytes < next.bytes
      require row.line (row.enqueued == if sent then [p.payload] else []) "source injection mismatch"
      require row.line (actual == next) "source transition mismatch"
      if next.active then
        due := due.insert p.flow row.stamp
        if sent then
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
