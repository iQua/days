import LeanGuard.Days.EcmpEventLog
import LeanGuard.Days.Scheduler

/-! Producer roles and per-port state at a replay cut. The compiler assigns one
LP to each egress port. Only these physical queues participate in service. -/
namespace LeanGuard.Days.LinkReplay

open LeanGuard.Shared LeanGuard.Shared.Witness
open LeanGuard.Days.MechanismEventLog.EcmpLog
open LeanGuard.Days.Semantics.Aqm (RampConfig)

structure Node where
  host : Bool
  origin : Nat
  payload : Nat
  sourced : Nat
  received : Nat
  arrived : Nat
  dropped : Nat
  departed : Nat
  deriving BEq

abbrev Position := Nat × Nat

structure Queue where
  link : Nat
  waiting : List Position
  busy : Option Position
  ready : Bool
  pfc : Bool
  capacity : Nat
  ramp : Option RampConfig
  scheduler : Scheduler.State
  deriving BEq

structure Monitor where
  channel : Nat
  capacity : Nat
  frame : Nat
  xoff : Nat
  xon : Nat
  occupancy : Nat
  asserted : Bool
  deriving BEq

/-- The controllers that pause a class, and the RoCE senders of the class that wait for the card of
their host. -/
structure Pause where
  controllers : List Nat := []
  waiting : List Nat := []
  deriving BEq, Inhabited

structure Channel where
  source : Nat
  target : Nat
  link : Nat
  delay : Nat

structure Channels where
  frames : Array Channel
  physical : Std.HashSet Nat
  delays : Std.HashMap (Nat × Nat) Nat
  lanes : Std.HashMap (Nat × Nat) Nat

abbrev Monitors := Std.HashMap (Nat × Nat × Nat) Monitor
abbrev Pauses := Std.HashMap (Nat × Nat) Pause

structure Boundary where
  nodes : Std.HashMap Nat Node
  queues : Std.HashMap Nat Queue
  monitors : Monitors
  pauses : Pauses

def lookup [BEq α] [Hashable α] [Repr α] (m : Std.HashMap α β) (key : α) (name : String) :
    Except String β := do
  let some v := m.get? key | throw s!"missing {name} {repr key}"
  return v

private def position (s : String) : Except String Position := do
  let [id, hop] := s.splitOn ":" | throw "invalid payload:hop"
  return (← u64 id, ← u64 hop)

abbrev Fields := String → Except String String

private def number (get : Fields) (name : String) : Except String Nat := do
  u64 (← get name)

def channels (net : Network) (csv : String) : Except String Channels := do
  let data ← rows csv "channel_id,source,target,link_id,kind,min_delay_ns" fun line get => do
    let n := number get
    require line ((← n "channel_id") == line - 2 && (← get "kind") == "remote_arrival")
      "unexpected channel"
    return Channel.mk (← n "source") (← n "target") (← n "link_id") (← n "min_delay_ns")
  let physical := Std.HashSet.ofList (net.manifest.links.map (·.linkId))
  let mut delays := ∅
  let mut lanes := ∅
  for c in data do
    let link ← lookup net.links c.link "channel link"
    unless c.delay > 0 do throw "nonpositive channel delay"
    if !physical.contains c.link then
      unless link.source == c.source && link.target == c.target do throw "wrong notify channel"
      lanes := lanes.insert (c.source, c.target) c.delay
    else if c.source == link.source then
      delays := delays.insert (c.link, c.target) c.delay
    else
      -- PFC travels on the opposite cable from the monitoring egress LP.
      unless link.target == c.target &&
          c.delay == DaysExecutor.serializationTimeNs 64 link.rate + link.delay do
        throw "invalid PFC reverse channel"
  return ⟨data.toArray, physical, delays, lanes⟩

/-- Each row has exactly two projections, one at each boundary. -/
private def pair [BEq α] [Hashable α] (csv header : String)
    (parse : Nat → Nat → Fields → Except String (α × β)) :
    Except String (Std.HashMap α β × Std.HashMap α β) := do
  let data ← rows csv header fun line get => do
    let id ← number get "node_id"
    let atCut ← stamp (← get "at")
    if hasQueue then
      require line ((← number get "queue_id") == 0) "producer LP must have one egress queue"
    return (atCut, ← parse line id get)
  let mut initial := ∅
  let mut final := ∅
  for (atCut, key, value) in data do
    match atCut with
    | .initial => initial := initial.insert key value
    | .final => final := final.insert key value
    | _ => throw "unexpected intermediate queue boundary"
  unless initial.size == final.size && data.length == 2 * initial.size do
    throw "duplicate or missing boundary row"
  return (initial, final)
where
  hasQueue := (header.splitOn ",").contains "queue_id"

def boundaries (net : Network) (cs : Channels) (fresh : Bool)
    (nodes queues monitors pauses : String) : Except String (Boundary × Boundary) := do
  let (ns, ns') ← pair nodes
      "at,node_id,role,physical_switch,next_origin_seq,next_payload_seq,sourced,received,arrived,dropped,departed"
      fun line id get => do
    let owner ← lookup net.owners id "node"
    let host := (← get "role") == "host"
    match owner with
    | .host _ => require line (host && (← get "physical_switch").isEmpty) "wrong host role"
    | .switch sw => require line ((← get "role") == "switch" &&
        (← number get "physical_switch") == sw % 2^32) "wrong physical switch"
    let count := fun name present => do
      let value ← parseOpt u64 (← get name)
      require line (value.isSome == present) s!"invalid node counter {name}"
      pure (value.getD 0)
    return (id, Node.mk host (← number get "next_origin_seq") (← count "next_payload_seq" host)
      (← count "sourced" host) (← count "received" host) (← count "arrived" (!host))
      (← count "dropped" (!host)) (← number get "departed"))
  let (qs, qs') ← pair queues
      "at,node_id,queue_id,link_id,waiting,in_service,ready,pfc,capacity_packets,policy,capacity_bytes,kmin,kmax,pmax_num,pmax_den,scheduler,weights,cursor,counters,virtual_time,last_updated_ns,finish_times,tags"
      fun line id get => do
    let n := number get
    let link ← n "link_id"
    let l ← lookup net.links link "egress link"
    let node ← lookup ns id "queue owner"
    let s ← Scheduler.parse get
    require line (l.source == id && cs.physical.contains link &&
      node.host == (s == .hostFifo)) "queue role or link mismatch"
    let policy ← get "policy"
    let mut ramp := none
    if policy == "ecn_ramp" && !node.host then
      let r := RampConfig.mk (← n "capacity_bytes") (← n "kmin") (← n "kmax")
        (← n "pmax_num") (← n "pmax_den")
      require line r.wellFormed "invalid ECN policy"
      ramp := some r
    else
      require line (policy == if node.host then "" else "taildrop") "wrong queue policy"
    let cells ← get "waiting"
    let waiting ← if cells.isEmpty then pure [] else (cells.splitOn ";").mapM position
    return (id, Queue.mk link waiting (← parseOpt position (← get "in_service"))
      (← bit (← get "ready")) (← bit (← get "pfc"))
      (← if node.host then pure 0 else n "capacity_packets") ramp s)
  unless ns.size == net.owners.size && qs.size == ns.size do throw "incomplete node inventory"
  let (ps, ps') ← pair pauses "at,node_id,queue_id,priority,controllers,waiting_flows"
      fun line id get => do
    let p ← number get "priority"
    let q ← lookup qs id "PFC queue"
    require line (p < 8 && q.pfc) "unexpected pause state"
    return ((id, p), Pause.mk (← ids (← get "controllers")) (← ids (← get "waiting_flows")))
  let (ms, ms') ← pair monitors
      "at,node_id,queue_id,controlled_link,control_channel,priority,capacity,max_frame,xoff,xon,occupancy,asserted"
      fun line id get => do
    let n := number get
    let link ← n "controlled_link"
    let p ← n "priority"
    let m := Monitor.mk (← n "control_channel") (← n "capacity") (← n "max_frame")
      (← n "xoff") (← n "xon") (← n "occupancy") (← bit (← get "asserted"))
    let some c := cs.frames[m.channel]? | throw "unknown PFC control channel"
    let upstream ← lookup qs c.target "upstream queue"
    let reverseLink ← lookup net.links c.link "control link"
    let controlled ← lookup net.links link "controlled link"
    require line (ps.contains (id, p) && upstream.pfc && upstream.link == link &&
      c.source == id && reverseLink.source == controlled.target && reverseLink.target == c.target)
      "PFC controller or controlled link mismatch"
    require line (if m.xoff == 0 then m.occupancy == 0 && !m.asserted else
      m.xon < m.xoff && m.xoff ≤ m.capacity && m.occupancy ≤ m.capacity &&
      (if m.asserted then m.xon < m.occupancy else m.occupancy < m.xoff))
      "invalid PFC monitor state"
    return ((id, link, p), m)
  for c in cs.frames, index in [:cs.frames.size] do
    let link ← lookup net.links c.link "channel link"
    if c.source == link.source then continue
    let q ← lookup qs c.target "controlled queue"
    for p in [:8] do
      let m ← lookup ms (c.source, q.link, p) "PFC monitor"
      unless m.channel == index do throw "wrong PFC monitor channel"
  for (id, q) in qs do
    if q.pfc then
      for p in [:8] do
        unless ps.contains (id, p) do throw "missing PFC pause state"
    if fresh then
      let n ← lookup ns id "node"
      unless q.waiting.isEmpty && q.busy.isNone && !q.ready && q.scheduler.fresh &&
          n.sourced + n.received + n.arrived + n.dropped + n.departed == 0 do
        throw "expected a fresh queue and node inventory"
  if fresh && (!ps.all (fun _ p => p == {}) || !ms.all (fun _ m => m.occupancy == 0)) then
    throw "expected fresh PFC state"
  return (⟨ns, qs, ms, ps⟩, ⟨ns', qs', ms', ps'⟩)

end LeanGuard.Days.LinkReplay
