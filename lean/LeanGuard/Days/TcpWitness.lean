import LeanGuard.Days.Transport
import LeanGuard.Days.TcpEventLog

namespace LeanGuard.Days.TcpWitness

open LeanGuard.Shared Witness LeanGuard.Days.Transport TcpEventLog

/-! Transport replay from a fresh image. The controller checks its own transition.
Here its inputs must be the bytes, flight and sample of the actual arriving ACK or
the expiry of the one live timer. All sequence numbers denote byte offsets. -/

private structure Timer where
  attempt : Nat
  sequence : Nat
  deadline : Nat
  generation : Nat
  rto : Nat
deriving BEq

private structure State where
  control : Snapshot
  next : Nat := 0
  ack : Nat := 0
  last : Nat := 0
  generation : Nat := 0
  srtt : Nat := 0
  variation : Nat := 0
  rto : Nat := 1000000000
  timer : Option Timer := none
deriving BEq

private def readTcp (t : Trace) (csv : String) : Except String (Table State) :=
  readTable t "tcp" false csv
    "at,node_id,flow_id,next_sequence,highest_ack,bytes_in_flight,duplicate_acks,recovery_high_sequence,last_attempt,timer_generation,srtt_ns,rtt_var_ns,rto_ns,timer_attempt,timer_sequence,timer_deadline_ns,active_generation,timer_rto_ns,phase,cwnd_bytes,ssthresh_bytes,dupacks,recovery_high,ca_credit,cwnd_scaled,ssthresh_scaled,w_max_scaled,w_last_max_scaled,epoch_ns,control_srtt_ns,k_ns"
    fun get => do
      let n := fun name => do u64 (← get name)
      let control ← readSnapshot fun name => get (if name == "srtt_ns" then "control_srtt_ns" else name)
      let next ← n "next_sequence"
      let ack ← n "highest_ack"
      unless (← n "bytes_in_flight") == next - ack && (← n "duplicate_acks") == control.duplicateAcks
          && (← n "recovery_high_sequence") == control.recoveryHigh do throw "TCP sender mirrors disagree"
      let timer ← ["timer_attempt", "timer_sequence", "timer_deadline_ns", "active_generation",
        "timer_rto_ns"].mapM fun k => do parseOpt u64 (← get k)
      let timer ← match timer with
        | [some id, some seq, some stop, some gen, some rto] => pure (some (Timer.mk id seq stop gen rto))
        | [none, none, none, none, none] => pure none
        | _ => throw "incomplete TCP timer"
      return ⟨control, next, ack, ← n "last_attempt", ← n "timer_generation",
        ← n "srtt_ns", ← n "rtt_var_ns", ← n "rto_ns", timer⟩

private structure Receiver where
  frontier : Nat := 0
  ranges : Std.TreeMap Nat Nat := ∅

/-- Sent segments partition the stream. A retransmission repeats one of them. Thus
only the immediately adjacent ranges can join a newly received segment. -/
private def insert (r : Receiver) (start stop : Nat) : Receiver := Id.run do
  if stop ≤ r.frontier then return r
  let mut lo := start
  let mut hi := stop
  let mut ranges := r.ranges
  if let some (a, b) := ranges.getEntryLE? start then
    if b ≥ start then
      lo := a
      hi := max b hi
      ranges := ranges.erase a
  if let some (a, b) := ranges.getEntryGE? start then
    if a == hi then
      hi := b
      ranges := ranges.erase a
  if lo == r.frontier then return ⟨hi, ranges⟩
  return ⟨r.frontier, ranges.insert lo hi⟩

private abbrev RxRow := Nat × Nat × Nat × String

private def observeRx (src : Source) (r : Receiver) (boundary : Bool) : RxRow :=
  let ranges := if boundary then String.intercalate ";"
    (r.ranges.toList.map fun (lo, hi) => s!"{lo}:{hi}") else ""
  (src.feedback, r.frontier, r.ranges.size, ranges)

private def receive (src : Source) (s : Step) (p : Packet) (r : Receiver) : Except String Receiver := do
  let some start := p.sequence | throw "missing TCP sequence"
  let next := insert r start (start + p.bytes)
  let some ack := s.enqueued.head? | throw "missing TCP ACK"
  require s.row.line (ack.kind == "tcp_ack" && ack.flow == src.flow && ack.bytes == src.feedback &&
    ack.ack == some next.frontier && ack.ackedBytes == some p.bytes && ack.echoTime == p.sentTime)
    "wrong TCP ACK, segment size or echo"
  return next

private abbrev Ledger := Std.TreeMap Nat Packet

private structure Flow where
  state : State
  sent : Sender
  ledger : Ledger := ∅

private def initial (src : Source) (start : Option (Event × Packet)) : Except String Flow := do
  let ctrl := initialSnapshot (← parseAlgorithm src.algorithm) src.size
  let some (e, p) := start
    | if src.first != 0 then throw s!"gated TCP flow {src.flow} must declare first_ns = 0"
      return ⟨{ control := ctrl }, ⟨0, 0, "blocked", 0, 0, 0, 0, 0, 0, 0⟩, ∅⟩
  unless e.kind == "packet_arrival" && e.key.origin == src.node && e.target == src.node &&
      e.key.time == src.first &&
      p.stamp == .initial && p.kind == "tcp_data" && p.bytes == min src.size src.total &&
      p.sequence == some 0 && p.sentTime == some e.key.time && p.retransmission == some false do
    throw s!"invalid first segment for flow {src.flow}"
  return ⟨{ control := ctrl }, ⟨0, 0, "scheduled", e.key.time, p.payload, 0, 0, 0, 0, 0⟩,
    (∅ : Ledger).insert 0 p⟩

private def sample (s : State) (rtt : Nat) : State :=
  -- RFC 6298 §2. Update variation with the previous smoothed sample.
  let diff := max s.srtt rtt - min s.srtt rtt
  let variation := if s.srtt == 0 then rtt / 2 else (3 * s.variation + diff) / 4
  let srtt := updatedSrtt s.srtt rtt
  let rto := min 60000000000 (max 1000000000 (srtt + max 1000000 (4 * variation)))
  { s with srtt, variation, rto }

private def retire (ledger : Ledger) (ack : Nat) : Except String Ledger := do
  let mut live := ledger
  for _ in [0:ledger.size] do
    let some (seq, p) := live.minEntry? | break
    if seq >= ack then break
    unless seq + p.bytes ≤ ack do throw "ACK inside a transmitted segment"
    live := live.erase seq
  return live

private def allowance (src : Source) (s : State) : Nat :=
  let room := s.control.cwndBytes - (s.next - s.ack)
  let segment := min src.size (src.total - s.next)
  if src.algorithm == "CUBIC" && room < segment then 0 else min segment room

/-- A partial ACK or a fast retransmit repeats the oldest unacknowledged
segment. Only new bytes consume the congestion window. -/
private def send (src : Source) (now : Nat) (f : Flow) (burst : List Packet)
    (retry fill : Bool) : Except String Flow := do
  let mut s := f.state
  let mut ledger := f.ledger
  let mut packets := f.sent.packets
  let mut retransmit := retry
  let mut fresh := fill
  for p in burst do
    let seq := if retransmit then s.ack else s.next
    let bytes := if retransmit then ((ledger.get? seq).map (·.bytes)).getD 0 else allowance src s
    unless (retransmit || fresh) && bytes > 0 && p.bytes == bytes && p.sentTime == some now &&
        p.sequence == some seq && p.retransmission == some retransmit do
      throw s!"TCP flow {src.flow}: incorrect attempt at byte {seq}"
    if !retransmit then
      packets := packets + 1
      s := { s with next := s.next + bytes }
      if s.control.phase == .fastRecovery then fresh := false
    retransmit := false
    s := { s with last := p.payload }
    ledger := ledger.insert seq p
  if retransmit || (fresh && allowance src s > 0) then throw s!"TCP flow {src.flow}: missing attempt"
  let flight := s.next - s.ack
  let status := if s.ack == src.total then "finished" else "blocked"
  return ⟨s, { f.sent with packets, bytes := s.next, outstanding := flight, unacked := flight, status }, ledger⟩

private def matchesTimer (src : Source) (timer : Timer) (e : Event) : Bool :=
  e.kind == "timeout" && e.key.time == timer.deadline && e.payload == timer.attempt &&
    e.key.origin == src.node && e.target == src.node

/-- Validate the input to a controller row. A stale ACK still counts at the host,
but it generates no controller observation. -/
private def feedback (src : Source) (f : Flow) (step : Step) (rows : List Row) :
    Except String (Flow × List Row × Bool × Bool) := do
  let e := step.row.event
  let some p := step.packet | throw "missing TCP trigger"
  let timeout := e.kind == "timeout"
  let s := f.state
  let ack := p.ack.getD 0
  let sent := { f.sent with arrivals := f.sent.arrivals + (if timeout then 0 else 1) }
  if !timeout && (ack < s.ack || s.next == s.ack) then
    return ({ f with sent }, rows, false, false)
  let r :: rest := rows | throw "missing TCP transition"
  let at_ := require r.srcLine
  at_ (r.nodeId == src.node && r.flowId == src.flow && r.mssBytes == src.size &&
    r.algorithm == (← parseAlgorithm src.algorithm) && r.before == s.control &&
    e.key == ⟨r.timeNs, r.eventPhase, r.eventOriginNode, r.eventOriginSequence⟩ &&
    r.flightBytes == s.next - s.ack) "TCP event, flight or control mismatch"
  let next := { s with control := r.after }
  if timeout then
    at_ (r.kind == .timeout && r.recoveryHighInput == some s.next &&
      s.timer.any (matchesTimer src · e)) "timeout does not match live TCP timer"
    let next := { next with timer := none, rto := min 60000000000 (2 * s.rto) }
    return (⟨next, sent, f.ledger⟩, rest, true, false)
  if ack == s.ack then
    at_ (r.kind == .duplicateAck && r.recoveryHighInput == some s.next) "wrong duplicate ACK"
    let enter := s.control.phase != .fastRecovery && r.after.phase == .fastRecovery
    return (⟨next, sent, f.ledger⟩, rest, enter, s.control.phase == .fastRecovery)
  let some echo := p.echoTime | throw "missing echoed send time"
  let rtt := e.key.time - echo
  at_ (r.kind == .newAck && r.acknowledgment == some ack && r.ackedBytes == some (ack - s.ack) &&
    ack ≤ s.next && r.rttNs == some rtt) "wrong TCP cumulative ACK or RTT"
  let next := sample { next with ack } rtt
  -- Below the recovery point every advancing ACK sends the segment at the new cumulative ACK again:
  -- the partial ACK of RFC 6582 §3.2, and the same after a timeout.
  return (⟨next, sent, ← retire f.ledger ack⟩, rest, ack < r.after.recoveryHigh, true)

private def observe (t : Trace) (tcp : Table State) (label : Stamp) (id : Nat) (f : Flow) :
    Except String Unit := do
  unless tcp.get? (label, id) == some f.state && t.senders.get? (label, id) == some f.sent do
    throw s!"TCP sender mismatch for flow {id} at {repr label}"

private def checkLedger (csv : String) (first last : Std.HashMap Nat Flow) : Except String Unit := do
  let entries ← rows csv "at,flow_id,sequence,payload,size_bytes,sent_time_ns,retransmission"
    fun line get => do
      let label ← stamp (← get "at")
      let n := fun name => do u64 (← get name)
      let flow ← n "flow_id"
      let seq ← n "sequence"
      let states ← match label with
        | .initial => pure first
        | .final => pure last
        | _ => throw "ledger row must be at a boundary"
      let some p := (states.get? flow).bind (·.ledger.get? seq) | throw "unexpected TCP ledger entry"
      require line (p.payload == (← n "payload") && p.bytes == (← n "size_bytes") &&
        p.sentTime == some (← n "sent_time_ns") && p.retransmission == some (← bit (← get "retransmission")))
        "wrong attempt in TCP ledger"
      return (label, flow, seq)
  let size := fun (m : Std.HashMap Nat Flow) => m.fold (fun n _ f => n + f.ledger.size) 0
  unless entries.length == size first + size last && (Std.HashSet.ofList entries).size == entries.length do
    throw "missing or duplicate TCP ledger entry"

private def starts (t : Trace) : Except String (Std.HashMap Nat Flow) := do
  let mut scheduled : Std.HashMap Nat (Event × Packet) := ∅
  for e in t.initial do
    let some p := t.packets.get? e.payload | throw "missing source descriptor"
    if p.kind != "tcp_data" && p.kind != "tcp_ack" then continue
    if Std.HashMap.contains scheduled p.flow then throw "duplicate TCP start"
    scheduled := scheduled.insert p.flow (e, p)
  let mut state : Std.HashMap Nat Flow := ∅
  for (id, src) in t.sources do
    if src.kind != "tcp" then continue
    let start := scheduled.get? id
    unless start.isNone == t.staged.contains id && src.feedback > 0 do throw "missing or early TCP start"
    state := Std.HashMap.insert state id (← initial src start)
  return state

private def isTimer (t : Trace) (e : Event) : Bool :=
  e.kind == "timeout" && (t.packets.get? e.payload).any (·.kind == "tcp_data")

def check (t : Trace) (events tcpCsv rxCsv ledger : String) : Except String Unit := do
  let transitions ← TcpEventLog.parseCsv events true
  TcpEventLog.checkRows transitions
  let tcp ← readTcp t tcpCsv
  let receivers ← readTable t "tcp" true rxCsv
    "at,node_id,flow_id,ack_size_bytes,next_expected_sequence,range_count,ranges" fun get => do
      return (← u64 (← get "ack_size_bytes"), ← u64 (← get "next_expected_sequence"),
        ← u64 (← get "range_count"), ← get "ranges")
  let first ← starts t
  if first.isEmpty && transitions.isEmpty then return ← checkLedger ledger first first
  let mut state := first
  let mut rx : Std.HashMap Nat Receiver := ∅
  for (id, f) in first do
    let some src := t.sources.get? id | throw "missing TCP source"
    observe t tcp .initial id f
    unless receivers.get? (.initial, id) == some (observeRx src {} true) do throw "invalid TCP receiver"
  let mut stages : Std.HashMap Nat (List Nat) := ∅
  for (id, f) in t.progress do
    if first.contains f then stages := stages.insert id (f :: stages.getD id [])
  let mut remaining := transitions
  let mut txCount := 2 * first.size
  let mut rxCount := txCount
  for step in t.steps do
    let e := step.row.event
    let line := step.row.line
    let label := Stamp.step step.id
    let mut flows := stages.getD step.id []
    let mut acks := 0
    if let some p := step.packet then
      if first.contains p.flow && p.kind != "pfc" then
        let some src := t.sources.get? p.flow | throw "missing TCP source"
        if step.row.disposition == "delivered" then
          let next ← receive src step p (rx.getD p.flow {})
          require line (receivers.get? (label, p.flow) == some (observeRx src next false))
            "wrong TCP receiver frontier or hole count"
          rx := rx.insert p.flow next
          rxCount := rxCount + 1
          acks := 1
        else if step.row.disposition == "feedback" || e.kind == "timeout" || e.kind == "packet_arrival" then
          flows := p.flow :: flows
    let mut attempts : Std.HashMap Nat (List Packet) := ∅
    for p in step.enqueued do
      if p.kind == "tcp_ack" then
        require line (acks == 1) "unsolicited TCP ACK"
        acks := 0
      if p.kind == "tcp_data" then attempts := attempts.insert p.flow (p :: attempts.getD p.flow [])
    let mut installs := 0
    let mut cancels := 0
    for id in flows do
      let some f := state.get? id | throw "unknown TCP sender"
      let some src := t.sources.get? id | throw "missing TCP source"
      let start := e.kind == "packet_arrival" || t.activated.contains (step.id, id)
      let progress := t.progress.contains (step.id, id)
      let (next, rest, retry, fill) ← if start || progress then pure (f, remaining, false, start)
        else feedback src f step remaining
      remaining := rest
      let burst := (attempts.getD id []).reverse
      attempts := attempts.erase id
      let mut next ← send src e.key.time next burst retry fill
      -- RFC 6298 §5. Progress restarts the timer. A retransmission replaces its
      -- attempt. Other duplicates may open the window but keep the old timer.
      if retry || next.state.ack > f.state.ack then
        let some old := f.state.timer | throw "missing live TCP timer"
        if e.kind != "timeout" then
          require line (step.cancelled.any (matchesTimer src old)) "missing TCP timer cancellation"
          cancels := cancels + 1
        next := { next with state.timer := none }
      let s := next.state
      if s.timer.isNone && s.next > s.ack then
        let timer := Timer.mk s.last s.ack (e.key.time + s.rto) (s.generation + 1) s.rto
        require line (step.children.any (matchesTimer src timer)) "missing TCP timer installation"
        installs := installs + 1
        next := { next with state := { s with generation := timer.generation, timer := some timer } }
      observe t tcp label id next
      state := state.insert id next
      txCount := txCount + 1
    require line (attempts.isEmpty && installs == step.children.countP (isTimer t) &&
      cancels == step.cancelled.countP (isTimer t)) "unexpected TCP attempt or timer"
  for (id, f) in state do
    let some src := t.sources.get? id | throw "missing TCP source"
    observe t tcp .final id f
    for (_, p) in f.ledger do
      unless t.resident.contains p.payload do throw "TCP ledger missing resident segment"
    unless receivers.get? (.final, id) == some (observeRx src (rx.getD id {}) true) do
      throw s!"wrong TCP receive ranges at cut for flow {id}"
  unless remaining.isEmpty && txCount == tcp.size && rxCount == receivers.size &&
      t.senders.fold (fun n k _ => if first.contains k.2 then n+1 else n) 0 == txCount do
    throw "extra TCP transition or state"
  checkLedger ledger first state

end LeanGuard.Days.TcpWitness
