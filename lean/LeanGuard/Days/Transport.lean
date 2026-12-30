import DaysExecutor.Image
import LeanGuard.Shared.Witness

namespace LeanGuard.Days.Transport
open LeanGuard.Shared.Witness

structure Source where
  node : Nat
  target : Nat
  flow : Nat
  kind : String
  first : Nat
  interval : Nat
  size : Nat
  total : Nat
  rate : Nat
  denominator : Nat
  feedback : Nat
  algorithm : String
  priority : Nat
  feedbackPriority : Nat
  route : List DaysExecutor.LinkDescriptor
  reverseRoute : List DaysExecutor.LinkDescriptor

def Source.delay (s : Source) (back : Bool) (bytes : Nat) : Nat :=
  let links := if back then s.reverseRoute else s.route
  links.foldl (fun time link => time + DaysExecutor.linkDelayNs link bytes) 0

structure Sender where
  packets : Nat
  bytes : Nat
  status : String
  nextTime : Nat
  nextPayload : Nat
  arrivals : Nat
  outstanding : Nat
  unacked : Nat
  rate : Nat
deriving BEq, Repr

structure Step where
  id : Nat
  row : EventRow
  packet : Option Packet
  enqueued : List Packet
  children : List Event
  cancelled : List Event

deriving instance BEq for Packet
deriving instance Hashable for Stamp
-- (stamp, flow)
abbrev Table (α : Type) := Std.HashMap (Stamp × Nat) α
structure Trace where
  run : Run
  sources : Std.HashMap Nat Source
  senders : Table Sender
  steps : Array Step
  packets : Std.HashMap Nat Packet
  resident : Std.HashSet Nat
  initial : List Event
  pending : List Event
  progress : Std.HashSet (Nat × Nat)
  activated : Std.HashSet (Nat × Nat) -- (step id, activated flow)
  staged : Std.HashSet Nat -- initially inactive flows only

open LeanGuard.Shared

/-- Post-dispatch observations and boundary snapshots share one owner and stamp. -/
def readTable (t : Trace) (kind : String) (receiver : Bool) (csv header : String)
    (read : (String → Except String String) → Except String α) : Except String (Table α) := do
  let entries ← rows csv header fun line get => do
    let flow ← u64 (← get "flow_id")
    let some src := t.sources.get? flow | throw s!"unknown flow {flow}"
    let owner := if receiver then src.target else src.node
    require line ((kind.isEmpty || kind == src.kind) && (← u64 (← get "node_id")) == owner)
      s!"wrong transport or owner for flow {flow}"
    return ((← stamp (← get "at"), flow), ← read get)
  let result := Std.HashMap.ofList entries
  unless result.size == entries.length do throw s!"duplicate {kind} observation"
  return result

private def readSources (flows links sources : String) : Except String (Std.HashMap Nat Source) := do
  let network ← rows links "link_id,source,target,rate_bps,propagation_ns" fun line get => do
    let n := fun name => do u64 (← get name)
    let id ← n "link_id"
    let rate ← n "rate_bps"
    require line (rate > 0) "zero link rate"
    return (id, DaysExecutor.LinkDescriptor.mk id (← n "source") (← n "target") rate (← n "propagation_ns"))
  let network := Std.HashMap.ofList network
  let route := fun s => do
    (← ids s).mapM fun id => requireSome 1 "route link" (network.get? id)
  let endpoints ← rows flows "flow_id,source,target,priority,feedback_priority,route,reverse_route"
    fun _ get => do
      return (← u64 (← get "flow_id"), (← u64 (← get "source"), ← u64 (← get "target"),
        ← u64 (← get "priority"), ← u64 (← get "feedback_priority"),
        ← route (← get "route"), ← route (← get "reverse_route")))
  let owners := Std.HashMap.ofList endpoints
  let entries ← rows sources "node_id,flow_id,kind,first_ns,interval_ns,packet_size_bytes,termination,limit,rate_numerator_bps,rate_denominator,feedback_size_bytes,algorithm"
    fun line get => do
      let flow ← u64 (← get "flow_id")
      let some (node, target, pri, fb, path, back) := owners.get? flow | throw s!"unknown flow {flow}"
      require line (node == (← u64 (← get "node_id"))) "generator at wrong endpoint"
      let kind ← get "kind"
      require line (["constant", "notify", "compute", "tcp", "roce", "swift", "hpcc"].contains kind)
        "unknown source kind"
      let size ← u64 (← get "packet_size_bytes")
      let total ← u64 (← get "limit")
      if ["tcp", "roce"].contains kind then
        require line (!path.isEmpty && !back.isEmpty && size > 0 && total > 0 && (← get "termination") == "bytes") "invalid transfer"
      let opt := fun name => do return (← parseOpt u64 (← get name)).getD 0
      let first ← if kind == "tcp" then u64 (← get "first_ns") else opt "first_ns"
      return (flow, Source.mk node target flow kind first (← opt "interval_ns")
        size total (← opt "rate_numerator_bps") (← opt "rate_denominator")
        (← opt "feedback_size_bytes") (← get "algorithm") pri fb path back)
  let result := Std.HashMap.ofList entries
  unless result.size == entries.length && result.size == endpoints.length do
    throw "expected one source per flow"
  return result

def readSenders (t : Trace) (csv : String) : Except String (Table Sender) :=
  readTable t "" false csv "at,node_id,flow_id,packets_emitted,bytes_emitted,status,next_time_ns,next_payload,feedback_arrivals,outstanding_bytes,unacknowledged_bytes,rate_numerator_bps"
    fun get => do
      let n := fun name => do u64 (← get name)
      return ⟨← n "packets_emitted", ← n "bytes_emitted", ← get "status", ← n "next_time_ns",
        ← n "next_payload", ← n "feedback_arrivals", ← n "outstanding_bytes",
        ← n "unacknowledged_bytes",
        (← parseOpt u64 (← get "rate_numerator_bps")).getD 0⟩

private def phase : String → Except String Nat
  | "remote_arrival" | "packet_arrival" => pure 0
  | "timeout" | "pacing_timer" | "tx_complete" => pure 1
  | "tx_ready" => pure 2
  | other => throw s!"unknown event kind {other}"

private def feedback (p : Packet) : Bool :=
  ["tcp_ack", "tcp_sack_ack", "roce_ack", "roce_nack", "roce_selective_ack", "roce_nscc_ack", "roce_selective_nack", "hpcc_ack",
    "hpcc_nack", "feedback"].contains p.kind

private def transportPacket (s : Source) (p : Packet) : Bool :=
  match s.kind with
  | "tcp" => p.kind == "tcp_data" || p.kind == "tcp_ack" || p.kind == "tcp_sack_ack"
  | "roce" =>
      ["roce_data", "roce_trimmed", "roce_ack", "roce_nack", "roce_selective_ack", "roce_nscc_ack", "roce_selective_nack",
        "roce_pacing_timer"].contains p.kind
  | "hpcc" => ["hpcc_data", "hpcc_ack", "hpcc_nack", "hpcc_pacing_timer"].contains p.kind
  | _ => ["data", "feedback", "stage_notify"].contains p.kind

private def keyLt (a b : Key) : Bool :=
  [a.time, a.phase, a.origin, a.seq] < [b.time, b.phase, b.origin, b.seq]

/-- The network may drop a packet or leave it in flight. A host delivery always consumes
a unique earlier injection, in the direction prescribed by the flow's transport. -/
private def dispatches (t : Trace) (events : List EventRow) : Except String (Array Step) := do
  let mut steps := #[]
  let mut injected : Std.HashMap Nat Nat := ∅
  let mut terminal : Std.HashSet Nat := ∅
  let mut previous : Option Key := none
  for r in events do
    let e := r.event
    let line := r.line
    require line (e.key.phase == (← phase e.kind)) "wrong event phase"
    let .step id := r.stamp | continue
    if r.action != "dispatch" then
      let some (s : Step) := steps.back? | throw "child without parent"
      if r.action == "child" then
        require line (e.key.origin == s.row.event.target && e.key.time >= s.row.event.key.time)
          "child has wrong origin or precedes parent"
        steps := steps.pop.push { s with children := e :: s.children }
      else
        require line (e.kind == "timeout" && e.target == s.row.event.target) "invalid cancellation"
        steps := steps.pop.push { s with cancelled := e :: s.cancelled }
      continue
    require line (previous.all (keyLt · e.key)) "dispatch keys out of order"
    previous := some e.key
    let p := t.packets.get? e.payload
    if e.kind == "tx_complete" then
      require line (r.disposition.isEmpty && r.enqueued.isEmpty) "unexpected transport action during service"
    else if e.kind == "tx_ready" then
      -- The card of a host can take a frame of one waiting sender, which is built only then.
      require line (r.disposition.isEmpty && r.enqueued.length ≤ 1) "unexpected transport action at the card"
    else
      let some pkt := p | throw s!"line {line}: missing packet {e.payload}"
      if pkt.kind != "pfc" && pkt.kind != "stage_notify" then
        let some src := t.sources.get? pkt.flow | throw "missing source"
        if e.kind == "remote_arrival" then
          let some sent := injected.get? pkt.payload | throw s!"line {line}: arrival without injection"
          require line (sent < e.key.time && !terminal.contains pkt.payload) "late or duplicate packet"
          let back := feedback pkt
          require line (!back || r.ce == some false) "ECN mark on transport feedback"
          if e.target == (if back then src.node else src.target) then
            require line (r.disposition == (if back then "feedback" else "delivered") && r.ce.isSome &&
              sent + src.delay back pkt.bytes ≤ e.key.time) "wrong endpoint disposition or early arrival"
          else
            require line (r.disposition == "admitted" || r.disposition == "dropped")
              "delivery at wrong endpoint"
          if r.disposition != "admitted" then terminal := terminal.insert pkt.payload
        else
          require line (e.target == src.node && e.key.origin == src.node && r.disposition.isEmpty)
            "nonlocal source event"
    let mut burst := #[]
    for payload in r.enqueued do
      let some pkt := t.packets.get? payload | throw s!"line {line}: unknown injection"
      let some src := t.sources.get? pkt.flow | throw "missing generator"
      require line (!injected.contains payload && !pkt.ce &&
        (pkt.stamp == r.stamp || payload == e.payload) &&
        e.target == (if feedback pkt then src.target else src.node)) "invalid packet injection"
      injected := injected.insert payload e.key.time
      burst := burst.push pkt
    steps := steps.push ⟨id, r, p, burst.toList, [], []⟩
  let future := Std.HashSet.ofList (t.pending.filterMap fun e =>
    if e.kind == "packet_arrival" || e.kind == "pacing_timer" then some e.payload else none)
  for (id, p) in t.packets do
    if p.kind == "pfc" then continue
    let some src := t.sources.get? p.flow | throw "unknown packet flow"
    unless transportPacket src p do throw s!"wrong packet type for flow {p.flow}"
    if future.contains id || p.kind == "roce_pacing_timer" || p.kind == "hpcc_pacing_timer" ||
        (injected.contains id && !terminal.contains id) then
      unless t.resident.contains id do throw s!"missing resident packet {id}"
    if src.kind == "tcp" || src.kind == "roce" || src.kind == "hpcc" then
      unless p.kind == "roce_pacing_timer" || p.kind == "hpcc_pacing_timer" ||
          injected.contains id || future.contains id do
        throw s!"unaccounted payload {id}"
  return steps.map fun s => { s with children := s.children.reverse, cancelled := s.cancelled.reverse }

def readTrace (run flows links sources events packets senders : String) : Except String Trace := do
  let run ← parseRun run
  let events ← parseEvents events
  checkInventory run events
  let mut descriptors : Std.HashMap Nat Packet := ∅
  let mut resident : Std.HashSet Nat := ∅
  for p in ← parsePackets packets do
    if p.stamp == .final then
      let some original := descriptors.get? p.payload | throw "unknown resident packet"
      -- CE on a wire copy can change at a switch. The sender's attempt is immutable.
      let ce := if feedback p then original.ce else p.ce
      unless !resident.contains p.payload && p == { original with stamp := .final, ce } do
        throw s!"changed or duplicate resident packet {p.payload}"
      resident := resident.insert p.payload
      continue
    unless !descriptors.contains p.payload do throw s!"reused payload {p.payload}"
    descriptors := descriptors.insert p.payload p
  let boundary := fun at_ => events.filterMap fun r =>
    if r.stamp == at_ then some r.event else none
  let t : Trace := ⟨run, ← readSources flows links sources, ∅, #[], descriptors, resident,
    boundary .initial, boundary .final, ∅, ∅, ∅⟩
  return { t with steps := ← dispatches t events, senders := ← readSenders t senders }

end LeanGuard.Days.Transport
