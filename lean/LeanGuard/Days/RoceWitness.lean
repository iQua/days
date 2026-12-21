import LeanGuard.Days.RoceEventLog
import LeanGuard.Days.Transport

namespace LeanGuard.Days.RoceWitness

open LeanGuard.Shared LeanGuard.Shared.Witness LeanGuard.Days.Transport RoceEventLog

/-! RoceEventLog replays the two protocol machines. Here the dispatch key binds each
transition to its cause, emitted packets, timer changes and post-dispatch snapshots. -/

structure Qp where
  anchor : Nat
  token : Nat
  psn : Nat
  una : Nat
  deadline : Nat
  rto : Nat
  window : Nat
  armed : Bool
  variableWindow : Bool
  parked : Bool
deriving BEq

private def readQps (t : Trace) (csv : String) : Except String (Table Qp) :=
  readTable t "roce" false csv
    "at,node_id,flow_id,grid_anchor_ns,pacing_timer_payload,next_psn,snd_una,rto_deadline_ns,rto_ns,window_bytes,pacer_armed,variable_window,window_parked" fun get => do
    let n := fun name => do u64 (← get name)
    return ⟨← n "grid_anchor_ns", ← n "pacing_timer_payload", ← n "next_psn", ← n "snd_una",
      ← n "rto_deadline_ns", ← n "rto_ns", ← n "window_bytes", ← bit (← get "pacer_armed"),
      ← bit (← get "variable_window"), ← bit (← get "window_parked")⟩

private abbrev Receiver := Roce.ReceiverConfig × Roce.ReceiverState

private def readReceivers (t : Trace) (csv : String) : Except String (Table Receiver) :=
  readTable t "roce" true csv
    "at,node_id,flow_id,total_bytes,expected_psn,ack_every_packets,packets_since_ack,ack_size_bytes,nack_interval_ns,last_nack_psn,last_nack_ns,duplicate_ack" fun get => do
    let n := fun name => do u64 (← get name)
    let last ← match ← parseOpt u64 (← get "last_nack_psn"), ← parseOpt u64 (← get "last_nack_ns") with
      | some psn, some time => pure (some (Roce.NackMark.mk psn time))
      | none, none => pure none
      | _, _ => throw "incomplete RoCE NACK mark"
    return (⟨← n "total_bytes", ← n "ack_every_packets", ← n "nack_interval_ns",
      ← bit (← get "duplicate_ack"), ← n "ack_size_bytes"⟩,
      ⟨← n "expected_psn", ← n "packets_since_ack", last⟩)

structure Pair where
  source : Source
  config : Roce.SenderConfig
  token : Nat
  state : Roce.SenderState
  rate : Nat
  departure : Nat
  arrivals : Nat := 0
  parked : Bool := false

/-- The two transport tables observed at each sender transition. -/
def snapshot (p : Pair) : Qp × Sender :=
  let s := p.state
  let qp : Qp := ⟨s.gridAnchorNs, p.token, s.nextPsn, s.sndUna, s.rtoDeadlineNs.getD 0,
    p.config.rtoNs, p.config.windowBytes, s.pacer == .armed, p.config.variableWindow, p.parked⟩
  let status := match s.status with
    | .blocked => "blocked" | .scheduled => "scheduled"
    | .stopped => "stopped" | .finished => "finished"
  let outstanding := s.bytesEmitted - s.sndUna
  let sender : Sender := ⟨s.packetsEmitted, s.bytesEmitted, status, p.departure, p.token,
    p.arrivals, outstanding, outstanding, s.creditQuanta, p.rate⟩
  (qp, sender)

private def observe (t : Trace) (qps : Table Qp) (stamp : Stamp) (p : Pair) : Except String Unit := do
  let key := (stamp, p.source.flow)
  let (qp, sender) := snapshot p
  unless qps.get? key == some qp && t.senders.get? key == some sender do
    throw s!"RoCE sender snapshot mismatch for flow {p.source.flow} at {repr stamp}"

/-- The sender view hides the last departure while parked. A closing send retains the
next grid point as its floor. A window-blocked tick retains its own time. -/
def advance (p : Pair) (r : SenderRow) (rate : Nat) : Pair :=
  let parked := r.after.pacer == .parked && r.after.nextPsn < r.config.totalBytes &&
    (r.windowBlocked || r.emitted || p.parked)
  let floor := if parked && r.emitted then r.key.timeNs + r.config.pacingIntervalNs else p.departure
  { p with
    state := r.after, rate, departure := r.after.nextTickNs.getD floor, parked,
    arrivals := p.arrivals + (if r.inputAcknowledgment.isSome then 1 else 0) }

private def key (k : DaysExecutor.EventKey) : Key :=
  ⟨k.timeNs, k.phase, k.originNode, k.originSeq⟩

/-- Dispatch 0 is the initial inventory. Cancellation names the old deadline, even when
the same dispatch also installs a replacement. Inventory conservation checks the final cut. -/
abbrev Timers := Std.HashSet (Nat × Bool × Nat × String × Nat)

def changeTimers (timers : Timers) (id token : Nat) (r : SenderRow) : Timers := Id.run do
  let mut result := timers
  if r.after.pacer == .armed && (r.kind == .tick || r.before.pacer != .armed) then
    result := result.insert (id, false, token, "pacing_timer", r.after.nextTickNs.getD 0)
  let reset := r.after.sndUna > r.before.sndUna ||
    (r.kind == .nack && r.inputAcknowledgment == some r.before.sndUna)
  if reset then
    if let some old := r.before.rtoDeadlineNs then
      result := result.insert (id, true, token, "timeout", old)
  if reset || r.kind == .timeout || r.before.rtoDeadlineNs.isNone then
    if let some next := r.after.rtoDeadlineNs then
      result := result.insert (id, false, token, "timeout", next)
  return result

private def checkTimer (t : Trace) (timers : Timers) (id : Nat) (cancel : Bool) (e : Event) :
    Except String Timers := do
  if e.kind != "timeout" && e.kind != "pacing_timer" then return timers
  let some packet := t.packets.get? e.payload | throw "timer without descriptor"
  if packet.kind != "roce_pacing_timer" then return timers
  let k := (id, cancel, e.payload, e.kind, e.key.time)
  unless timers.contains k && e.key.origin == e.target &&
      (t.sources.get? packet.flow).any (·.node == e.target) do
    throw s!"unexpected RoCE {e.kind} for flow {packet.flow} at dispatch {id}"
  return timers.erase k

def checkSender (step : Step) (p : Pair) (r : SenderRow) : Except String Unit := do
  let e := step.row.event
  let some input := step.packet | throw "missing RoCE sender input"
  let at_ := requireAt "sender" r.srcLine
  at_ (e.target == r.nodeId && p.source.node == r.nodeId && r.dataClass == p.source.priority &&
    p.config == r.config && p.state == r.before) "RoCE sender does not continue its source"
  match r.kind with
  | .tick | .timeout =>
    at_ (e.payload == p.token && e.kind == (if r.kind == .tick then "pacing_timer" else "timeout"))
      "wrong RoCE timer trigger"
  | .ack | .nack =>
    at_ (step.row.disposition == "feedback" && step.row.ce == some false && input.flow == r.flowId &&
      input.kind == (if r.kind == .ack then "roce_ack" else "roce_nack") &&
      input.ack == r.inputAcknowledgment && input.ceEcho == r.inputCeEcho)
      "wrong RoCE ACK/NACK payload"
  | .resume =>
    at_ (input.kind == "pfc" && input.pause == some false) "wrong RoCE RESUME trigger"
  if let some data := r.emission then
    let some packet := step.enqueued.head? | throw "missing RoCE emission"
    at_ (some packet.payload == r.emittedPayload && packet.flow == r.flowId &&
      packet.kind == "roce_data" && packet.sequence == some data.psn && packet.bytes == data.bytes &&
      packet.retransmission == some data.retransmission && packet.sentTime == some e.key.time)
      "wrong RoCE data payload"

def checkReceiver (step : Step) (r : ReceiverRow) : Except String Unit := do
  let some p := step.packet | throw "missing RoCE data"
  let at_ := requireAt "receiver" r.srcLine
  at_ (step.row.disposition == "delivered" && step.row.event.target == r.nodeId &&
    p.kind == "roce_data" && p.flow == r.flowId && p.sequence == some r.packet.psn &&
    p.sentTime == some r.packetSentTimeNs && p.retransmission == some r.packetRetransmission &&
    p.bytes == r.packet.bytes && step.row.ce == some r.packet.ce) "wrong RoCE arrival"
  if let some id := r.feedbackPayload then
    let some ack := step.enqueued.find? (·.payload == id) | throw "missing RoCE ACK/NACK"
    at_ (ack.kind == (if r.action == .nack then "roce_nack" else "roce_ack") &&
      ack.flow == r.flowId && ack.bytes == r.config.ackSizeBytes && ack.ack == r.feedbackAcknowledgment &&
      ack.ceEcho == r.feedbackCeEcho && ack.echoTime == p.sentTime && ack.ackedBytes == some p.bytes)
      "RoCE ACK/NACK does not echo its trigger"

/-- Each host input requires exactly one transition. The PFC control itself counts once
even when it restarts several senders. A stage trigger may also enqueue TCP packets. -/
private def inputIndex (t : Trace) : Std.HashMap Key Step × Nat := Id.run do
  let mut inputs : Std.HashMap Key Step := ∅
  let mut emitted := 0
  for step in t.steps do
    for p in step.enqueued do
      if p.kind.startsWith "roce_" then emitted := emitted + 1
    let some p := step.packet | continue
    let e := step.row.event
    let arrival := step.row.disposition == "delivered" || step.row.disposition == "feedback"
    if (p.kind == "roce_pacing_timer" && (e.kind == "pacing_timer" || e.kind == "timeout")) ||
        (p.kind.startsWith "roce_" && arrival) ||
        (p.kind == "pfc" && e.kind == "remote_arrival") then
      inputs := inputs.insert e.key step
  return (inputs, emitted)

private def initialPairs (t : Trace) (qps : Table Qp) (rx : Table Receiver)
    (maxRates : Std.HashMap Nat Nat) :
    Except String (Std.HashMap Nat Pair × Std.HashMap Nat Receiver × Timers) := do
  let mut pairs : Std.HashMap Nat Pair := ∅
  let mut lastRx : Std.HashMap Nat Receiver := ∅
  let mut timers : Timers := ∅
  for (f, src) in t.sources do
    if src.kind != "roce" then continue
    let some qp := qps.get? (.initial, f) | throw "missing initial RoCE sender"
    let some (cfg, state) := rx.get? (.initial, f) | throw "missing initial RoCE receiver"
    let some token := t.packets.get? qp.token | throw "missing RoCE pacing token"
    let config : Roce.SenderConfig := ⟨src.size, src.total, src.interval, qp.rto, qp.window,
      qp.variableWindow, maxRates.getD f 0, src.rate, ← parseCongestionControl src.algorithm⟩
    if config.congestionControl == .none then
      let some hostLink := src.route.head? | throw s!"missing host egress link for RoCE flow {f}"
      unless hostLink.source == src.node && src.rate == hostLink.rateBps do
        throw s!"NoCC RoCE flow {f} rate {src.rate} disagrees with host link rate {hostLink.rateBps}"
    unless Roce.validSenderConfig config && Roce.validNoccInterval config && src.denominator == 1 && Roce.validReceiverConfig cfg &&
        cfg.totalBytes == src.total && (cfg.duplicateAck || qp.rto == 0) && state == Roce.initialReceiver &&
        token.stamp == .initial && token.flow == f && token.kind == "roce_pacing_timer" && token.bytes == 0 do
      throw s!"invalid initial RoCE pair {f}"
    let mut initial := Roce.initialSender config src.first src.rate
    if t.staged.contains f then
      initial := { initial with pacer := .parked, status := .blocked, nextTickNs := none }
    else
      timers := timers.insert (0, false, qp.token, "pacing_timer", src.first)
    let p : Pair := ⟨src, config, qp.token, initial, src.rate, src.first, 0, false⟩
    observe t qps .initial p
    pairs := pairs.insert f p
    lastRx := lastRx.insert f (cfg, state)
  return (pairs, lastRx, timers)

def check (t : Trace) (senderCsv receiverCsv pfcCsv roceCsv roceReceiversCsv : String)
    (dcqcn : List DcqcnEventLog.Row) (maxRates : Std.HashMap Nat Nat) : Except String Unit := do
  let senders ← parseSenderCsv senderCsv true
  let receivers ← parseReceiverCsv receiverCsv true
  let pfc ← MechanismEventLog.PfcLog.parseCsv pfcCsv true
  let qps ← readQps t roceCsv
  let rx ← readReceivers t roceReceiversCsv
  let mut (pairs, lastRx, timers) ← initialPairs t qps rx maxRates
  if pairs.isEmpty && senders.isEmpty && receivers.isEmpty then return
  let controllers := dcqcn.filter (fun r => pairs.contains r.flowId)
  checkTrace (some t.run.stop) t.run.horizon senders receivers controllers (some pfc)
  let mut rates := Std.HashMap.ofList (controllers.map fun d => ((key d.key, d.flowId), d.after.currentRateBps))
  let mut observations := 2 * pairs.size
  for (id, f) in t.progress do
    let some p := pairs.get? f | continue
    let some step := t.steps[id - 1]? | throw "missing progress dispatch"
    if t.activated.contains (id, f) then
      let now := step.row.event.key.time
      let active := { p with state := Roce.initialSender p.config now p.rate, departure := now }
      timers := timers.insert (id, false, p.token, "pacing_timer", now)
      pairs := pairs.insert f active
      observe t qps (.step id) active
    else
      unless qps.get? (.step id, f) == qps.get? (.initial, f) &&
          t.senders.get? (.step id, f) == t.senders.get? (.initial, f) do
        throw "unreleased RoCE sender changed"
    observations := observations + 1
  let (inputs, emitted) := inputIndex t
  let mut used := 0
  let mut generated := 0
  for r in senders do
    let some p := pairs.get? r.flowId | throw "unknown RoCE sender"
    let some step := inputs.get? (key r.key) | throw "RoCE sender without dispatch"
    checkSender step p r
    if r.kind != .resume then used := used + 1
    if r.emitted then generated := generated + 1
    let after := advance p r (rates.getD (key r.key, r.flowId) p.rate)
    rates := rates.erase (key r.key, r.flowId)
    pairs := pairs.insert r.flowId after
    observe t qps (.step step.id) after
    timers := changeTimers timers step.id p.token r
  unless rates.isEmpty do throw "RoCE controller without sender dispatch"
  for r in receivers do
    let some step := inputs.get? (key r.key) | throw "RoCE receiver without dispatch"
    checkReceiver step r
    used := used + 1
    if r.feedbackPayload.isSome then generated := generated + 1
    let after := (r.config, r.after)
    unless lastRx.get? r.flowId == some (r.config, r.before) &&
        rx.get? (.step step.id, r.flowId) == some after do throw "RoCE receiver snapshot mismatch"
    lastRx := lastRx.insert r.flowId after
  for r in pfc do
    if r.kind != .control then continue
    let some step := inputs.get? (key r.key) | throw "PFC control without dispatch"
    let some p := step.packet | throw "missing PFC frame"
    require r.srcLine (p.kind == "pfc" && r.nodeId == step.row.event.target &&
      r.controller == some step.row.event.key.origin &&
      p.controlledLink == some r.controlledLink && p.priority == some r.priority &&
      p.pause == some (r.controlAction == some .pause)) "PFC frame differs from control"
    used := used + 1
  unless used == inputs.size && generated == emitted do throw "missing RoCE transition or extra packet"
  for e in t.initial do timers ← checkTimer t timers 0 false e
  for step in t.steps do
    for e in step.children do timers ← checkTimer t timers step.id false e
    for e in step.cancelled do timers ← checkTimer t timers step.id true e
  unless timers.isEmpty do throw "missing RoCE timer installation or cancellation"
  for (f, p) in pairs do
    observe t qps .final p
    unless lastRx.get? f == rx.get? (.final, f) do throw s!"wrong final RoCE receiver {f}"
  unless qps.size == observations + senders.length && rx.size == 2 * pairs.size + receivers.length &&
      t.senders.fold (fun n k _ => if pairs.contains k.2 then n + 1 else n) 0 == qps.size do
    throw "unexpected RoCE snapshot"

end LeanGuard.Days.RoceWitness
