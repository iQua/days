import LeanGuard.Days.Sources
import LeanGuard.Days.LinkState

namespace LeanGuard.Days.LinkReplay

open LeanGuard.Shared LeanGuard.Shared.Witness
open LeanGuard.Days.MechanismEventLog.EcmpLog

abbrev Packets := Std.HashMap Nat Packet

private def isControl (p : Packet) : Bool :=
  ["dcqcn_cnp", "roce_ack", "roce_nack", "roce_selective_ack", "roce_selective_nack",
   "swift_ack", "swift_nack", "swift_resource_nack", "hpcc_ack",
    "hpcc_nack"].contains p.kind

private def isData (p : Packet) : Bool := ["data", "tcp_data", "roce_data", "swift_data", "hpcc_data"].contains p.kind

private def physical (p : Packet) : Bool :=
  p.bytes > 0 && (isData p || isControl p || p.kind == "tcp_ack")

private def route (p : Packet) (f : RunFlow) := if isData p then f.route else f.reverse
private def priority (p : Packet) (f : RunFlow) := if isControl p then f.feedback else f.priority
private def candidate (p : Packet) : Semantics.Packet := ⟨p.payload, p.flow, p.bytes⟩

private def legalKind (source : String) (p : Packet) : Bool :=
  match p.kind with
  | "data" => if p.bytes == 0 then source == "compute"
              else ["constant", "rate", "dcqcn"].contains source
  | "tcp_data" | "tcp_ack" => source == "tcp"
  | "roce_data" | "roce_ack" | "roce_nack" | "roce_selective_ack" | "roce_selective_nack"
  | "roce_pacing_timer" => source == "roce"
  | "swift_data" | "swift_ack" | "swift_nack" | "swift_resource_nack"
  | "swift_pacing_timer" | "swift_drain_timer" => source == "swift"
  | "hpcc_data" | "hpcc_ack" | "hpcc_nack" | "hpcc_pacing_timer" => source == "hpcc"
  | "dcqcn_cnp" => source == "dcqcn"
  | "stage_notify" => source == "notify"
  | "pfc" => p.bytes == 64 && p.controlledLink.isSome && p.pause.isSome && p.priority.isSome
  | _ => false

private def earlier (a b : Key) : Bool :=
  let key := fun (k : Key) => DaysExecutor.EventKey.mk k.time k.phase k.origin k.seq
  decide (key a < key b)

private def phase : String → Except String Nat
  | "packet_arrival" | "remote_arrival" => pure 0
  | "tx_complete" | "timeout" | "pacing_timer" => pure 1
  | "tx_ready" => pure 2
  | s => throw s!"unexpected event kind {s}"

private def eligible (net : Network) (packets : Packets) (ps : Pauses) (id : Nat)
    (pos : Position) : Except String Bool := do
  let p ← lookup packets pos.1 "waiting packet"
  let f ← lookup net.flows p.flow "flow"
  return (ps.getD (id, priority p f) {}).controllers.isEmpty

private def candidates (packets : Packets) (xs : List Position) :=
  xs.mapM fun (i, _) => return candidate (← lookup packets i "candidate")

private def select (net : Network) (packets : Packets) (ps : Pauses)
    (id line : Nat) (q : Queue) : Except String (Queue × Option Position) := do
  match q.scheduler with
  | .drr .. | .wrr .. => pure ()
  | _ =>
    let pos ← q.waiting.findM? (eligible net packets ps id)
    let waiting := pos.elim q.waiting q.waiting.erase
    return ({q with ready := false, busy := pos, waiting}, pos)
  let allowed ← q.waiting.filterM (eligible net packets ps id)
  if allowed.isEmpty then return ({q with ready := false}, none)
  let (scheduler, chosen) ← q.scheduler.select line (← candidates packets q.waiting) (← candidates packets allowed)
  let some pos := allowed.find? (·.1 == chosen) | throw "selected an ineligible packet"
  return ({q with ready := false, scheduler, busy := some pos, waiting := q.waiting.erase pos}, some pos)

/-- Injections are ordered by control rank, arrival, flow and payload. Every packet
already waiting at a checkpoint precedes new injections of the same rank. -/
private def insertHost (packets : Packets) (times : Std.HashMap Nat Nat) (p : Packet)
    (q : Queue) : Except String Queue := do
  let key := fun (a : Packet) =>
    DaysExecutor.EventKey.mk (if isControl a then 0 else 1) (times.getD a.payload 0) a.flow a.payload
  let mut i := 0
  for (id, _) in q.waiting do
    if compare (key p) (key (← lookup packets id "host packet")) == .lt then break
    i := i + 1
  return {q with waiting := q.waiting.insertIdx i (p.payload, 0)}

private def admit (packets : Packets) (q : Queue) (p : Packet) (seed line id hop time rate depth : Nat)
    (m : Option Monitor) : Except String (Queue × Semantics.Aqm.Action) := do
  if m.any (fun x => x.xoff > 0 && x.occupancy + p.bytes > x.capacity) then return (q, .drop)
  let action := match q.ramp with
    | some ramp => Semantics.Aqm.rampDecision ramp (isData p) depth p.bytes
        (Semantics.Aqm.draw (Semantics.Aqm.queueKey seed id 0) p.payload)
    | none => if (q.capacity > 0 && q.waiting.length ≥ q.capacity) ||
        depth + p.bytes ≥ 2^64 then .drop else .enqueue
  if action == .drop then return (q, action)
  match q.scheduler with
  | .sp .. | .wfq .. =>
    let (scheduler, i) ← q.scheduler.enqueue line rate time (candidate p) (← candidates packets q.waiting)
    return ({q with scheduler, waiting := q.waiting.insertIdx i (p.payload, hop)}, action)
  | _ => return ({q with waiting := q.waiting ++ [(p.payload, hop)]}, action)

/-- Change occupancy at admission or service, and derive the only possible
out-of-band control descriptor and its delivery from the upstream link. -/
private def monitor (ms : Monitors) (cs : Channels) (id link prio seq count time line : Nat)
    (p : Packet) (adding : Bool) (created : List Packet) :
    Except String (Monitors × Option Event) := do
  let key := (id, link, prio)
  let some m := ms.get? key | return (ms, none)
  if m.xoff == 0 then return (ms, none)
  require line (p.bytes ≤ m.frame && (adding || p.bytes ≤ m.occupancy)) "invalid PFC frame or drain"
  let size := if adding then m.occupancy + p.bytes else m.occupancy - p.bytes
  let (after, edge) := Semantics.Pfc.occupancyTransition ⟨m.xon, m.xoff, m.asserted⟩ size
  let ms := ms.insert key {m with occupancy := size, asserted := after.asserted}
  if edge.isNone then return (ms, none)
  let [frame] := created | throw s!"line {line}: missing PFC frame"
  let some c := cs.frames[m.channel]? | throw "missing PFC channel"
  require line (frame.kind == "pfc" && frame.flow == p.flow && frame.payload == id + count * seq &&
    frame.controlledLink == some link && frame.priority == some prio && frame.pause == some adding)
    "wrong PFC control frame"
  return (ms, some ⟨⟨time + c.delay, 0, id, seq⟩, "remote_arrival", c.target, frame.payload, none⟩)

private def transmit (net : Network) (cs : Channels) (q : Queue) (l : RunLink) (p : Packet)
    (hop time seq line : Nat) : Except String (List Event) := do
  let f ← lookup net.flows p.flow "flow"
  let path := route p f
  require line (path[hop]? == some q.link && physical p) "wrong transmitting hop"
  let target ← match path[hop + 1]? with
    | some next => do pure (← lookup net.links next "next hop").source
    | none => pure (if isData p then f.target else f.source)
  let due := time + DaysExecutor.serializationTimeNs p.bytes l.rate
  let bound ← lookup cs.delays (q.link, target) "physical channel"
  require line (time + bound ≤ due + l.delay) "physical channel delay exceeds transmission"
  return [⟨⟨due, 1, l.source, seq⟩, "tx_complete", l.source, p.payload, some hop⟩,
          ⟨⟨due + l.delay, 0, l.source, seq + 1⟩, "remote_arrival", target, p.payload, some hop⟩]

private def checkOrigin (line : Nat) (node : Node) (e : Event) (children : List Event) :
    Except String Unit := do
  for c in children, i in [node.origin:node.origin + children.length] do
    require line (c.key.origin == e.target && c.key.seq == i && earlier e.key c.key &&
        c.key.phase == (← phase c.kind)) "noncausal child or wrong origin sequence"
    unless c.kind == "remote_arrival" || c.kind == "tx_complete" do
      require line (c.target == e.target && c.hop.isNone) "invalid local child"

private def injection (line : Nat) (e : Event) (packet : Option Packet) (node : Node) (count : Nat)
    (created : List Packet) (children : List Event) (observed : List Nat) : Except String (List Nat) := do
  let mut result := []
  if e.kind == "packet_arrival" then
    let some p := packet | throw "missing initial injection"
    require line (physical p && isData p) "unexpected initial injection"
    result := [p.payload]
  else if e.kind == "pacing_timer" && packet.any physical then
    -- The source checker owns the emission decision on a silent final tick.
    if observed.contains e.payload then result := [e.payload]
  for a in created, seq in [node.payload:node.payload + created.length] do
    require line (a.payload == e.target + count * seq && a.kind != "pfc") "host payload cursor mismatch"
    if physical a && !children.any (fun c => c.payload == a.payload &&
        (c.kind == "packet_arrival" || c.kind == "pacing_timer")) then
      result := a.payload :: result
  return result.reverse

private def same [BEq α] [Hashable α] [BEq β] (a b : Std.HashMap α β) : Bool :=
  a.size == b.size && a.all (fun k v => b.get? k == some v)

private def checkFresh (nodes : Std.HashMap Nat Node) (packets : Packets)
    (events : List EventRow) : Except String Unit := do
  let mut tokens : Std.HashSet Nat := ∅
  let mut origins : Std.HashSet (Nat × Nat) := ∅
  for row in events do
    unless row.stamp == .initial do break
    let e := row.event
    let n ← lookup nodes e.target "initial node"
    let p ← lookup packets e.payload "initial token"
    let key := (e.target, e.key.seq)
    require row.line (n.host && e.target == e.key.origin && e.key.seq < n.origin &&
      !origins.contains key && p.stamp == .initial && !tokens.contains e.payload &&
      (e.kind == "packet_arrival" || e.kind == "pacing_timer") && e.hop.isNone &&
      e.key.phase == (← phase e.kind)) "unexpected fresh event"
    tokens := tokens.insert e.payload
    origins := origins.insert key
  let mut descriptors := 0
  for (id, p) in packets do
    if p.stamp == .initial then
      let n ← lookup nodes (id % nodes.size) "initial allocator"
      unless n.host && id / nodes.size < n.payload && !p.ce &&
          (tokens.contains id || p.kind == "roce_pacing_timer" ||
            p.kind == "hpcc_pacing_timer") do
        throw "unexpected fresh packet descriptor"
      descriptors := descriptors + 1
  unless origins.size == nodes.fold (fun total _ n => total + n.origin) 0 &&
      descriptors == nodes.fold (fun total _ n => total + n.payload) 0 do
    throw "incomplete fresh inventory"

private def collect (run : Run) (events : List EventRow) :
    Except String (Std.HashMap Nat (List Event)) := do
  checkInventory run events
  let mut last := none
  let mut children : Std.HashMap Nat (List Event) := ∅
  for row in events do
    if row.action == "dispatch" then
      require row.line (last.all (earlier · row.event.key)) "dispatch out of order"
      last := some row.event.key
    else
      require row.line (row.ce.isNone && row.enqueued.isEmpty && row.disposition.isEmpty)
        "non-dispatch observation"
      if row.action == "cancel" then
        require row.line (row.event.kind == "timeout") "only a timeout can be cancelled"
      if let .step n := row.stamp then
        if row.action == "child" then
          children := children.insert n (row.event :: children.getD n [])
  return children

/-- Host-link PFC parks a queue pair at a paused tick. A final RESUME
restarts just those pairs on the first grid point strictly after the frame.
The transport projection supplies the current anchor and remaining work. -/
private structure Pacer where
  token : Nat
  anchor : Nat
  armed : Bool
  unfinished : Bool

private def pacers (sources senders roce : String) :
    Except String (Std.HashMap (Nat × Nat) (Pacer × Nat)) := do
  let grids ← rows sources Sources.sourceHeader
      fun _ get => do
    if (← get "kind") != "roce" then return none
    return some (← u64 (← get "flow_id"), ← u64 (← get "interval_ns"), ← u64 (← get "limit"))
  let byFlow := Std.HashMap.ofList (grids.filterMap id)
  if byFlow.isEmpty then return ∅
  let stopped ← rows senders Sources.senderHeader fun _ get => do
    if (← get "status") != "stopped" then return none
    let .step step ← stamp (← get "at") | return none
    return some (step, ← u64 (← get "flow_id"))
  let stopped := Std.HashSet.ofList (stopped.filterMap id)
  let records ← rows roce
      "at,node_id,flow_id,grid_anchor_ns,pacing_timer_payload,next_psn,snd_una,rto_deadline_ns,rto_ns,window_bytes,pacer_armed,variable_window,window_parked"
      fun _ get => do
    let .step step ← stamp (← get "at") | return none
    let flow ← u64 (← get "flow_id")
    let (interval, limit) ← lookup byFlow flow "RoCE grid"
    let remaining := !stopped.contains (step, flow) && (← u64 (← get "next_psn")) < limit &&
      (← u64 (← get "snd_una")) < limit
    let anchor ← u64 (← get "grid_anchor_ns")
    return some ((step, flow), (Pacer.mk (← u64 (← get "pacing_timer_payload")) anchor
      (← bit (← get "pacer_armed")) remaining, interval))
  return Std.HashMap.ofList (records.filterMap id)

private def park (ps : Pauses) (net : Network) (state : Std.HashMap (Nat × Nat) (Pacer × Nat))
    (step stop line : Nat) (e : Event) (p : Packet) (child : List Event) (sent : List Nat) :
    Except String Pauses := do
  let id := e.target
  if p.kind == "pfc" then
    let held := ps.getD (id, p.priority.getD 0) {}
    let mut due := []
    if p.pause == some false && held.controllers == [e.key.origin] then
      for flow in held.parked do
        let (s, interval) ← lookup state (step, flow) "resumed pacer"
        let now := e.key.time
        let tick := if now < s.anchor then s.anchor else
          s.anchor + ((now - s.anchor) / interval + 1) * interval
        require line (interval > 0 && s.armed == (tick ≤ stop)) "invalid PFC restart"
        if tick ≤ stop then due := (s.token, tick) :: due
    let timers := child.filter (·.kind == "pacing_timer")
    require line (timers.map (fun c => (c.payload, c.key.time)) == due.reverse)
      "PFC restart grid mismatch"
    return ps
  let f ← lookup net.flows p.flow "paced flow"
  let key := (id, f.priority)
  let held := ps.getD key {}
  if held.controllers.isEmpty || f.source != id then return ps
  let tick := e.kind == "pacing_timer" &&
    (p.kind == "roce_pacing_timer" || p.kind == "hpcc_pacing_timer")
  if !tick && !held.parked.contains p.flow then return ps
  let (s, _) ← lookup state (step, p.flow) "paused pacer"
  if tick then
    require line (!s.armed && sent.isEmpty && !child.any (·.kind == "pacing_timer"))
      "paused host pacer advanced"
  let mut parked := held.parked.erase p.flow
  if s.unfinished && !s.armed then parked := (p.flow :: parked).mergeSort
  return ps.insert key {held with parked}

private def applyFrame (ps : Pauses) (q : Queue) (e : Event) (p : Packet) (line : Nat) :
    Except String Pauses := do
  let some prio := p.priority | throw "missing PFC priority"
  let key := (e.target, prio)
  let held ← lookup ps key "PFC pause state"
  let add := p.pause == some true
  let owner := e.key.origin
  require line (p.controlledLink == some q.link && held.controllers.contains owner != add)
    "invalid PFC controller transition"
  let controllers := if add then (owner :: held.controllers).mergeSort else held.controllers.erase owner
  let parked := if controllers.isEmpty then [] else held.parked
  return ps.insert key ⟨controllers, parked⟩

deriving instance BEq for LeanGuard.Shared.Witness.Packet

/-- Only descriptors with outstanding work survive the cut. Timers are logical:
a TCP timeout can outlive the packet of the corresponding attempt. -/
private def checkResidents (packets final : Packets) (marked : Std.HashSet Nat)
    (qs : Std.HashMap Nat Queue) (events : List EventRow) (ledger : String) : Except String Unit := do
  let mut live : Std.HashSet Nat := ∅
  for (_, q) in qs do
    for pos in q.waiting ++ q.busy.toList do live := live.insert pos.1
  for row in events do
    if row.stamp == .final && row.event.kind != "timeout" then live := live.insert row.event.payload
  for (id, p) in packets do
    if p.kind == "roce_pacing_timer" || p.kind == "hpcc_pacing_timer" then
      live := live.insert id
  let mut residents := live
  let outstanding ← rows ledger "at,flow_id,sequence,payload,size_bytes,sent_time_ns,retransmission"
    fun _ get => do return (← get "at", ← u64 (← get "payload"))
  for (cut, id) in outstanding do
    if cut == "final" then residents := residents.insert id
  unless residents.size == final.size do throw "resident inventory size mismatch"
  for id in residents do
    let p ← lookup packets id "packet"
    let observed ← lookup final id "resident packet"
    unless observed == {p with stamp := .final, ce := live.contains id && marked.contains id} do
      throw s!"resident packet {id} changed across cut"

/-- Every service reserves a nonpreemptive interval and two unique events.
Inventory conservation then accounts for each delivery, including a drop,
a zero-delay handoff, or a child still pending at the cut. -/
def replay (net : Network) (cs : Channels) (run : Run) (fresh : Bool)
    (initial final : Boundary) (kinds : Std.HashMap Nat String)
    (packets resident : Packets) (events : List EventRow) (ledger sources senders roce : String) : Except String Unit := do
  let children ← collect run events
  if fresh then checkFresh initial.nodes packets events
  let mut allocated : Std.HashMap Nat (List Packet) := ∅
  let mut marked : Std.HashSet Nat := ∅
  for (pid, p) in packets do
    let k ← lookup kinds p.flow "source kind"
    unless legalKind k p do throw s!"packet {pid} has wrong kind for {k}"
    if let .step step := p.stamp then
      unless step ≤ run.dispatches && !p.ce do throw "invalid packet creation"
      allocated := allocated.insert step (p :: allocated.getD step [])
    else if p.ce then marked := marked.insert pid
  let mut times : Std.HashMap Nat Nat := ∅
  let mut ns := initial.nodes
  let mut qs := initial.queues
  let mut ps := initial.pauses
  let mut ms := initial.monitors
  let mut depths : Std.HashMap Nat Nat := ∅
  for (id, q) in qs do
    depths := depths.insert id (← q.waiting.foldlM (fun n (i, _) =>
      return n + (← lookup packets i "queue packet").bytes) 0)
  let state ← if qs.any (fun _ q => q.pfc && q.scheduler == .hostFifo) then
      pacers sources senders roce else pure ∅
  let count := ns.size
  for row in events do
    let .step step := row.stamp | continue
    unless row.action == "dispatch" do continue
    let e := row.event
    let id := e.target
    let now := e.key.time
    let line := row.line
    let mut n ← lookup ns id "target node"
    let mut q ← lookup qs id "queue"
    let link ← lookup net.links q.link "link"
    let child := (children.getD step []).reverse
    checkOrigin line n e child
    let created := (allocated.getD step []).mergeSort (fun a b => a.payload ≤ b.payload)
    let mut outgoing := []
    let mut frame := none
    let mut disposition := ""
    let mut ce := none
    let mut wake := false
    if n.host && q.pfc && e.kind != "tx_ready" && e.kind != "tx_complete" then
      if let some p := packets.get? e.payload then
        ps ← park ps net state step run.stop line e p child row.enqueued
    match e.kind with
    | "tx_complete" =>
      let some (pid, hop) := q.busy | throw s!"line {line}: completion without service"
      require line (e.payload == pid && e.hop == some hop) "wrong completion"
      let p ← lookup packets pid "departing packet"
      q := {q with busy := none, scheduler := ← q.scheduler.complete line link.rate now (candidate p)}
      n := {n with departed := n.departed + 1}
    | "tx_ready" =>
      require line (q.ready && q.busy.isNone) "unsolicited or preempting service"
      let (next, chosen) ← select net packets ps id line q
      q := next
      if let some (pid, hop) := chosen then
        let p ← lookup packets pid "selected packet"
        if !n.host then depths := depths.insert id (depths.getD id 0 - p.bytes)
        if q.pfc && !n.host then
          let f ← lookup net.flows p.flow "flow"
          let some ingress := (route p f)[hop - 1]? | throw "missing ingress"
          let (updated, control) ← monitor ms cs id ingress (priority p f) n.origin count now line p false created
          ms := updated
          frame := control
        outgoing ← transmit net cs q link p hop now (n.origin + frame.toList.length) line
    | "remote_arrival" =>
      let p ← lookup packets e.payload "arrival"
      let f ← lookup net.flows p.flow "flow"
      if p.kind == "pfc" then
        ps ← applyFrame ps q e p line
      else if p.kind != "stage_notify" then
        let some hop := e.hop | throw "missing physical hop"
        let path := route p f
        let some ingress := path[hop]? | throw "missing incoming link"
        let prio := priority p f
        if n.host then
          require line (hop + 1 == path.length && id == if isData p then f.target else f.source)
            "wrong terminal delivery"
          disposition := if isData p then "delivered" else "feedback"
          if isData p then n := {n with received := n.received + 1}
        else
          require line (path[hop + 1]? == some q.link) "arrival at wrong egress"
          let (next, action) ← admit packets q p run.seed line id (hop + 1) now link.rate
            (depths.getD id 0) (ms.get? (id, ingress, prio))
          q := next
          n := {n with arrived := n.arrived + 1}
          if action == .drop then
            disposition := "dropped"
            n := {n with dropped := n.dropped + 1}
          else
            depths := depths.insert id (depths.getD id 0 + p.bytes)
            disposition := "admitted"
            if action == .mark then marked := marked.insert p.payload
            let (updated, control) ← monitor ms cs id ingress prio n.origin count now line p true created
            ms := updated
            frame := control
        ce := some (marked.contains p.payload)
    | _ => require line n.host "unexpected switch event"
    require line (row.disposition == disposition && row.ce == ce) "admission or received CE mismatch"
    if n.host && e.kind != "tx_ready" && e.kind != "tx_complete" then
      let expected ← injection line e (packets.get? e.payload) n count created child row.enqueued
      require line (expected == row.enqueued) "host injection mismatch"
      for pid in expected do
        let p ← lookup packets pid "injection"
        let f ← lookup net.flows p.flow "flow"
        require line (!times.contains pid && (route p f).head? == some q.link) "invalid injection or egress"
        times := times.insert pid now
        q ← insertHost packets times p q
      n := {n with payload := n.payload + created.length, sourced := n.sourced + expected.length}
      wake := !expected.isEmpty
      if let some p := packets.get? e.payload then
        if e.kind == "pacing_timer" && p.kind == "stage_notify" then
          let f ← lookup net.flows p.flow "notify flow"
          let delay ← lookup cs.lanes (id, f.target) "notify channel"
          outgoing := [⟨⟨now + delay, 0, id, n.origin⟩, "remote_arrival", f.target, p.payload, none⟩]
    else
      require line (row.enqueued.isEmpty && created.length == frame.toList.length)
        "unexpected service allocation or injection"
    if let some control := frame then outgoing := control :: outgoing
    let service := child.filter (fun c => c.kind == "tx_complete" || c.kind == "remote_arrival")
    require line (service == outgoing) "service choice, link timing or PFC delivery mismatch"
    if q.busy.isNone && !q.ready then
      wake := wake || (← q.waiting.anyM (eligible net packets ps id))
    else wake := false
    let ready := child.filter (·.kind == "tx_ready")
    -- TCP can request a wakeup on feedback even when all host packets
    -- are paused. The ensuing TxReady still cannot select a paused packet.
    let probe := n.host && q.pfc && q.busy.isNone && !q.ready && !q.waiting.isEmpty &&
      (packets.get? e.payload).any (·.kind == "tcp_ack") && !ready.isEmpty
    wake := wake || probe
    require line (ready.length == (if wake then 1 else 0) && ready.all (·.key.time == now))
      "missing or unexpected service wakeup"
    if !n.host then
      require line (child == outgoing ++ ready && ready.all (fun r => q.waiting.any (·.1 == r.payload)))
        "unexpected switch child or wakeup payload"
    ns := ns.insert id {n with origin := n.origin + child.length}
    qs := qs.insert id {q with ready := q.ready || wake}
  unless same ns final.nodes do throw "node counters or allocation cursors disagree"
  unless same qs final.queues do throw "final queue, service or scheduler state mismatch"
  unless same ms final.monitors do throw "final PFC monitors disagree"
  unless same ps final.pauses do throw "final pause state mismatch"
  checkResidents packets resident marked qs events ledger

/-- Compare the producer's saved tables literally, including pending event keys,
resident descriptors and pause state. A suffix alone has no prior cut. -/
private structure Cut where
  run : Run
  net : Network
  cs : Channels
  fixed : List String
  saved : List (List String)

private def snapshot (label : String) (tables : List String) :=
  tables.map fun csv => (csv.splitOn "\n").filterMap fun s => (s.dropPrefix? label).map (·.toString)

private def window (routing : String) (prior : Option Cut) (runCsv flows links channelsCsv
    nodes queues monitors pauses sources senders eventsCsv packetsCsv ledger roce : String) :
    Except String Cut := do
  let run ← parseRun runCsv
  let tables := [nodes, queues, monitors, pauses, senders, eventsCsv, packetsCsv, ledger, roce]
  -- A RoCE pacer's anchor can change on a window restart.
  let stable := (sources.splitOn "\n").map fun s =>
    let cells := s.splitOn ","
    if cells[2]? == some "roce" then String.intercalate "," (cells.set 3 "") else s
  let fixed := flows :: links :: channelsCsv :: stable
  let (net, cs) ← if let some last := prior then do
    let some start := last.run.horizon | throw "cannot resume without an exclusive cut"
    unless run.stop == last.run.stop && run.seed == last.run.seed && run.horizon.all (start ≤ ·) &&
        last.fixed == fixed && last.saved == snapshot "initial," tables do
      throw "checkpoint boundary mismatch"
    pure (last.net, last.cs)
  else do
    let net ← checkRoutes routing flows links run.seed
    pure (net, ← channels net channelsCsv)
  let (initial, final) ← boundaries net cs prior.isNone nodes queues monitors pauses
  let events ← parseEvents eventsCsv
  let mut packets : Packets := ∅
  let mut resident : Packets := ∅
  for p in ← parsePackets packetsCsv do
    if p.stamp == .final then
      if resident.contains p.payload then throw "duplicate resident packet"
      resident := resident.insert p.payload p
    else
      if packets.contains p.payload then throw "reused packet identity"
      packets := packets.insert p.payload p
  let kinds ← Sources.check net run prior.isNone sources senders events packets
  replay net cs run prior.isNone initial final kinds packets resident events ledger sources senders roce
  return ⟨run, net, cs, fixed, snapshot "final," tables⟩

def checkWindows (routing : String) (dirs : List String) : IO (Except String Nat) := do
  let mut previous := none
  let mut count := 0
  for dir in dirs do
    let read := fun (stem : String) => IO.FS.readFile (System.FilePath.mk dir / s!"{stem}.csv")
    let result := window routing previous (← read "run") (← read "flows") (← read "links")
      (← read "channels") (← read "nodes") (← read "queues") (← read "monitors") (← read "pauses")
      (← read "sources") (← read "senders") (← read "events") (← read "packets") (← read "ledger") (← read "roce")
    match result with
    | .error s => return .error s!"{dir}: {s}"
    | .ok cut =>
      previous := some cut
      count := count + cut.run.dispatches
  return .ok count

end LeanGuard.Days.LinkReplay
