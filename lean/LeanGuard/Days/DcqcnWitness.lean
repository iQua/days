import LeanGuard.Days.DcqcnEventLog
import LeanGuard.Days.Semantics
import LeanGuard.Days.Transport

namespace LeanGuard.Days.DcqcnWitness

open LeanGuard.Shared LeanGuard.Shared.Witness LeanGuard.Days.Transport LeanGuard.Days.Semantics

/-! The controller log proves the rate at each event. The notification point and pacer
below derive which events must be present, including silent ticks and ignored late CNPs. -/

private structure Receiver where
  size : Nat
  interval : Nat
  last : Option Nat
deriving BEq

private def receive (step : Step) (p : Witness.Packet) (r : Receiver) : Except String Receiver := do
  let now := step.row.event.key.time
  let some ce := step.row.ce | throw "DCQCN data arrival missing CE bit"
  require step.row.line (p.kind == "data") "expected DCQCN data"
  if ce && r.last.all (· + r.interval ≤ now) then
    let [cnp] := step.enqueued | throw "missing CNP for eligible CE arrival"
    require step.row.line (cnp.kind == "dcqcn_cnp" && cnp.stamp == .step step.id &&
      cnp.flow == p.flow && cnp.trigger == some p.payload && cnp.bytes == r.size && !cnp.ce)
      "wrong CNP for CE arrival"
    return { r with last := some now }
  require step.row.line step.enqueued.isEmpty "unexpected CNP"
  return r

private def pacer (src : Source) (sent : Sender) : Rate.State :=
  ⟨sent.rate, src.denominator, src.interval, src.size, src.total, sent.bytes, sent.credit⟩

private def prediction (s : Rate.State) : String :=
  if s.creditQuanta + Rate.tickCredit s ≥ Rate.packetCost s (min s.packetSizeBytes
      (s.totalBytes - s.emittedBytes)) then "scheduled" else "blocked"

private def armed (s : Sender) : Bool := s.status == "scheduled" || s.status == "blocked"

/-- A blocked tick keeps its descriptor. A successful tick schedules a fresh one only
when another tick will run. The event inventory binds this child to dispatch or the cut. -/
private def checkTimer (t : Trace) (src : Source) (s : Sender) (e : Event)
    (created : Option Stamp) : Except String Unit := do
  unless e.kind == "pacing_timer" && e.key.time == s.nextTime && e.key.phase == 1 &&
      e.target == src.node && e.key.origin == src.node && e.payload == s.nextPayload do
    throw s!"wrong DCQCN timer for flow {src.flow}"
  let some p := t.packets.get? e.payload | throw "missing DCQCN pacing descriptor"
  unless p.flow == src.flow && p.kind == "data" && !p.ce && created.all (· == p.stamp) &&
      p.bytes == min src.size (src.total - s.bytes) do
    throw s!"wrong DCQCN pacing descriptor for flow {src.flow}"

private def tick (t : Trace) (src : Source) (s : Sender) (step : Step)
    (row : DcqcnEventLog.Row) : Except String Sender := do
  let now := step.row.event.key.time
  let result := Rate.tick (pacer src s) (min src.size (src.total - s.bytes)) now t.run.stop
  let emits := result.emittedBytes > 0
  let status := match result.nextStatus with
    | .scheduled => "scheduled" | .blocked => "blocked"
    | .finished => "finished" | .stopped => "stopped"
  let next := { s with
    status, nextTime := result.nextTimeNs.getD now
    bytes := result.state.emittedBytes, credit := result.state.creditQuanta
    packets := s.packets + (if emits then 1 else 0) }
  require step.row.line (step.row.enqueued == (if emits then [s.nextPayload] else []))
    "DCQCN emission differs from earned credit"
  require row.srcLine (row.kind == .tick && row.frozen == !armed next)
    "DCQCN freeze must coincide with finishing or stopping tick"
  let children := step.children.filter (·.kind == "pacing_timer")
  if !armed next then
    require step.row.line children.isEmpty "DCQCN tick scheduled after freeze"
    return next
  let [child] := children | throw "missing or duplicate DCQCN timer"
  let next := if emits then { next with nextPayload := child.payload } else next
  checkTimer t src next child (if emits then some (.step step.id) else none)
  return next

private def count [BEq α] [Hashable α] (m : Std.HashMap α β) (p : α → β → Bool) : Nat :=
  m.fold (fun n k v => if p k v then n + 1 else n) 0

private def replay (t : Trace) (flows : Nat) (receivers : Table Receiver)
    (rows : List DcqcnEventLog.Row) :
    Except String Unit := do
  if flows == 0 then
    unless receivers.isEmpty do throw "unexpected DCQCN receiver"
    return
  let mut senders : Std.HashMap Nat Sender := ∅
  let mut recv : Std.HashMap Nat Receiver := ∅
  for e in t.initial do
    let some packet := t.packets.get? e.payload | continue
    let some src := t.sources.get? packet.flow | continue
    if src.kind != "dcqcn" then continue
    let f := src.flow
    let s : Sender := ⟨0, 0, "", src.first, e.payload, 0, 0, 0, 0, src.rate⟩
    let s := { s with status := prediction (pacer src s) }
    checkTimer t src s e (some .initial)
    let some r := receivers.get? (.initial, f) | throw "missing DCQCN receiver"
    unless !senders.contains f && t.senders.get? (.initial, f) == some s && src.interval > 0 &&
        src.denominator == 1 && r.size == src.feedback && r.size == 64 && r.last.isNone do
      throw s!"invalid initial DCQCN state for flow {f}"
    senders := senders.insert f s
    recv := recv.insert f r
  unless senders.size == flows do throw "missing initial DCQCN tick"
  let mut remaining := rows
  let mut senderRows := 2 * flows
  let mut receiverRows := 2 * flows
  let mut descriptors := flows
  for step in t.steps do
    let some p := step.packet | continue
    if p.kind == "pfc" then continue
    let f := p.flow
    let some s := senders.get? f | continue
    let some src := t.sources.get? f | throw "missing DCQCN source"
    let atStep := (Stamp.step step.id, f)
    let e := step.row.event
    let line := step.row.line
    if step.row.disposition == "delivered" then
      let some r := recv.get? f | throw "missing DCQCN receiver"
      let next ← receive step p r
      require line (receivers.get? atStep == some next) "DCQCN receiver mismatch"
      recv := recv.insert f next
      receiverRows := receiverRows + 1
      descriptors := descriptors + step.enqueued.length
      continue
    let pacing := e.kind == "pacing_timer"
    require line (e.kind != "timeout" && e.kind != "packet_arrival") "invalid DCQCN trigger"
    if !pacing && step.row.disposition != "feedback" then continue
    let mut next := s
    if pacing then
      require line (armed s) "DCQCN tick after freeze"
      checkTimer t src s e none
    else
      require line (p.kind == "dcqcn_cnp" && step.row.ce == some false && step.enqueued.isEmpty)
        "invalid CNP arrival"
      next := { s with arrivals := s.arrivals + 1 }
    if armed s then
      let row :: rest := remaining | throw "missing DCQCN transition"
      remaining := rest
      require line (row.flowId == f && row.key == ⟨e.key.time, e.key.phase, e.key.origin, e.key.seq⟩)
        "DCQCN transition is not at its dispatch"
      next := { next with rate := row.after.currentRateBps }
      if pacing then
        next ← tick t src next step row
        if armed next && next.packets > s.packets then descriptors := descriptors + 1
      else
        require line (row.kind == .feedback) "expected DCQCN feedback"
        next := { next with status := prediction (pacer src next) }
    require line (t.senders.get? atStep == some next) "DCQCN sender mismatch"
    senders := senders.insert f next
    senderRows := senderRows + 1
  let mut pending : Std.HashSet Nat := ∅
  for e in t.pending do
    if e.kind != "pacing_timer" then continue
    let some p := t.packets.get? e.payload | continue
    let some s := senders.get? p.flow | continue
    let some src := t.sources.get? p.flow | throw "missing DCQCN source"
    checkTimer t src s e none
    if pending.contains p.flow then throw "duplicate pending DCQCN tick"
    pending := pending.insert p.flow
  for (f, s) in senders do
    unless t.senders.get? (.final, f) == some s && receivers.get? (.final, f) == recv.get? f &&
        pending.contains f == armed s do
      throw s!"DCQCN state or pending timer mismatch at cut for flow {f}"
  unless remaining.isEmpty && receiverRows == receivers.size &&
      senderRows == count t.senders (fun k _ => senders.contains k.2) &&
      descriptors == count t.packets (fun _ p => p.kind != "pfc" && senders.contains p.flow) do
    throw "extra DCQCN transition, observation or packet"

/-- Join both transports' controller boundaries to their independently checked transition
chains, including pristine controllers with no rows. Return maximum rates for RoCE windows. -/
def check (t : Trace) (controllerCsv receiverCsv : String) (dcqcn : List DcqcnEventLog.Row) :
    Except String (Std.HashMap Nat Nat) := do
  let controllers ← readTable t "" false controllerCsv
    "at,node_id,flow_id,initial_rate_bps,minimum_rate_bps,maximum_rate_bps,additive_rate_bps,hyper_rate_bps,g_q63,alpha_interval_ns,decrease_interval_ns,increase_interval_ns,fast_recovery_steps,clamp_target_rate,alpha_q63,current_rate_bps,target_rate_bps,next_alpha_ns,next_decrease_ns,next_increase_ns,stage,armed,alpha_pending,decrease_pending,increase_armed"
    fun get => do return (← DcqcnEventLog.parseConfig get, ← DcqcnEventLog.parseState get)
  let receivers ← readTable t "dcqcn" true receiverCsv
    "at,node_id,flow_id,cnp_size_bytes,cnp_interval_ns,last_cnp_time_ns" fun get => do
      return Receiver.mk (← u64 (← get "cnp_size_bytes")) (← u64 (← get "cnp_interval_ns"))
        (← parseOpt u64 (← get "last_cnp_time_ns"))
  let mut last : Std.HashMap Nat Dcqcn.State := ∅
  let mut unreliable := []
  for row in dcqcn do
    let some src := t.sources.get? row.flowId | throw "unknown DCQCN flow"
    require row.srcLine (src.node == row.nodeId && src.algorithm != "none" &&
      (controllers.get? (.initial, row.flowId)).any (·.1 == row.config))
      "controller owner or configuration mismatch"
    last := last.insert row.flowId row.after
    if src.kind == "dcqcn" then unreliable := row :: unreliable
  let mut rates : Std.HashMap Nat Nat := ∅
  let mut flows := 0
  for (f, src) in t.sources do
    if src.kind != "roce" && src.kind != "dcqcn" then continue
    if src.kind == "dcqcn" then flows := flows + 1
    let some (cfg, init) := controllers.get? (.initial, f) | throw "missing controller"
    let valid := if src.algorithm == "none" then
        src.kind == "roce" && cfg.minimumRateBps == src.rate && cfg.maximumRateBps == src.rate
      else Dcqcn.validConfig cfg
    unless valid && cfg.initialRateBps == src.rate && init == Dcqcn.pristine cfg &&
        controllers.get? (.final, f) == some (cfg, last.getD f init) do
      throw s!"invalid controller boundaries for flow {f}"
    rates := rates.insert f cfg.maximumRateBps
  unless controllers.size == 2 * rates.size do throw "unexpected controller row"
  replay t flows receivers unreliable.reverse
  return rates

end LeanGuard.Days.DcqcnWitness
