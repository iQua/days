import LeanGuard.Days.Transport

namespace LeanGuard.Days.Transport
open LeanGuard.Shared Witness

/-! Stage declarations fix the dependencies. For each actual transport event derive every
credit owed, including zero-byte observations while a gate is pending. TCP's ACK number is
independently checked against the receiver ranges, RoCE never buffers a hole. -/

private structure Gate where
  predecessors : List Nat
  inbound : List Nat
  chunk : Nat
  required : Nat
  completed : Nat
  received : Nat
  active : Bool
deriving BEq

private structure Progress where
  line : Nat
  beforeCount : Nat
  beforeBytes : Nat
  count : Nat
  bytes : Nat
  delta : Nat
  activated : Bool
  localDone : Bool
  inboundDone : Bool

private def readProgress (t : Trace) (csv : String) : Except String (List (Nat × Nat × Nat × Progress)) :=
  rows csv "at,ordinal,node_id,flow_id,cause,cause_flow_id,cause_kind,segment_sequence,segment_bytes,arrival_bytes,ack_number,cause_origin_ns,cause_delay_ns,before_local_completed,after_local_completed,before_inbound_bytes,after_inbound_bytes,activated,after_packets_emitted,after_bytes_emitted,after_status,after_next_time_ns,after_local_complete,after_inbound_complete"
    fun line get => do
      let n := fun name => do u64 (← get name)
      let id ← n "at"
      let f ← n "flow_id"
      let some step := t.steps[id - 1]? | throw "no such dispatch"
      let some p := step.packet | throw "missing stage cause"
      let some src := t.sources.get? p.flow | throw "unknown predecessor"
      let some sender := t.senders.get? (.step id, f) | throw "missing stage sender"
      let e := step.row.event
      let inbound := e.kind == "remote_arrival" && !p.ack.isSome
      require line (id > 0 && (← n "node_id") == e.target && (← n "cause_flow_id") == p.flow &&
        (← get "cause_kind") == src.kind &&
        (← get "cause") == (if inbound then "inbound_arrival" else "local_completion"))
        "wrong stage cause or carrier"
      require line ((← n "segment_sequence") == (p.sequence.getD 0) &&
        (← n "segment_bytes") == (if inbound then p.bytes else 0) &&
        (← n "ack_number") == p.ack.getD 0) "wrong stage segment or ACK"
      let origin ← n "cause_origin_ns"
      let delay ← n "cause_delay_ns"
      if inbound then
        require line (origin == 0 && delay == 0) "unexpected completion timing on inbound credit"
      else if let some echo := p.echoTime then
        let some bytes := p.ackedBytes | throw "missing ACK size echo"
        require line (origin == echo && delay == src.delay false bytes + src.delay true p.bytes &&
          origin + delay ≤ e.key.time) "invalid stage ACK timing"
      else
        require line (delay == src.interval && origin + delay == e.key.time) "invalid stage timer"
      require line (sender.packets == (← n "after_packets_emitted") &&
        sender.bytes == (← n "after_bytes_emitted") && sender.status == (← get "after_status") &&
        sender.nextTime == (← n "after_next_time_ns")) "stage sender mismatch"
      return (id, ← n "ordinal", f, ⟨line, ← n "before_local_completed", ← n "before_inbound_bytes",
        ← n "after_local_completed", ← n "after_inbound_bytes", ← n "arrival_bytes",
        ← bit (← get "activated"), ← bit (← get "after_local_complete"),
        ← bit (← get "after_inbound_complete")⟩)

/-- One predecessor observation, after checking its direction and frontier. -/
@[inline] private def advanceStage (completed received localRequired required : Nat)
    (inbound : Bool) (delta : Nat) : Nat × Nat × Bool :=
  let count := completed + (if inbound then 0 else 1)
  let bytes := received + delta
  (count, bytes, count == localRequired && bytes == required)

def checkStages (t : Trace) (stages progress : String) : Except String Trace := do
  let gates ← readTable t "" false stages
    "at,node_id,flow_id,group_kind,group_id,rank,phase,channel,step,offset_bytes,chunk_bytes,local,inbound,inbound_required,local_completed,inbound_bytes,activated"
    fun get => do
      return Gate.mk (← ids (← get "local")) (← ids (← get "inbound"))
        (← u64 (← get "chunk_bytes")) (← u64 (← get "inbound_required")) (← u64 (← get "local_completed"))
        (← u64 (← get "inbound_bytes")) (← bit (← get "activated"))
  let records ← readProgress t progress
  if gates.isEmpty && records.isEmpty then return t
  let mut state : Std.HashMap Nat Gate := ∅
  let mut edges : Std.HashMap (Nat × Bool) (List Nat) := ∅
  let mut staged := t.staged
  for ((label, f), g) in gates do
    if label != .initial then continue
    let some dest := t.sources.get? f | throw "unknown stage"
    let mut required := 0
    for (inbound, inputs) in [(false, g.predecessors), (true, g.inbound)] do
      for id in inputs do
        let some src := t.sources.get? id | throw "unknown dependency"
        unless dest.node == (if inbound then src.target else src.node) do throw "wrong dependency host"
        if inbound then required := required + src.total
        edges := edges.insert (id, inbound) (f :: edges.getD (id, inbound) [])
    unless g.chunk == dest.total && g.required == required && g.received == 0 && g.completed == 0 &&
        g.active == (g.predecessors.isEmpty && g.inbound.isEmpty) do throw "invalid initial stage"
    if !g.active then staged := staged.insert f
    state := state.insert f g
  let mut credits : Std.HashMap (Nat × Nat) Progress := ∅
  let mut last := 0
  let mut ordinal := 0
  for (id, order, f, r) in records do
    if id != last then ordinal := 0
    require r.line (id >= last && ordinal == order && !credits.contains (id, f))
      "misordered or duplicate progress"
    credits := credits.insert (id, f) r
    last := id
    ordinal := ordinal + 1
  let mut frontiers : Std.HashMap Nat Nat := ∅
  let mut completed : Std.HashSet Nat := ∅
  let mut seen := t.progress
  let mut activated := t.activated
  for s in t.steps do
    let some p := s.packet | continue
    let some src := t.sources.get? p.flow | continue
    let e := s.row.event
    let inbound := s.row.disposition == "delivered" ||
      (p.kind == "stage_notify" && e.kind == "remote_arrival")
    let some successors := edges.get? (p.flow, inbound) | continue
    let mut delta := 0
    if inbound then
      let before := frontiers.getD p.flow 0
      let after := if src.kind == "tcp" then
          ((s.enqueued.find? (fun a => a.flow == p.flow &&
            (a.kind == "tcp_ack" || a.kind == "tcp_sack_ack"))).bind (·.ack)).getD 0
        else if p.sequence.getD 0 == before then before + p.bytes else before
      delta := after - before
      frontiers := frontiers.insert p.flow after
    else
      let ack := s.row.disposition == "feedback" && p.ack == some src.total &&
        (p.kind == "tcp_ack" || p.kind == "tcp_sack_ack" || p.kind == "roce_ack" ||
          p.kind == "roce_selective_ack" || p.kind == "roce_nscc_ack" || p.kind == "hpcc_ack")
      let timer := e.kind == "pacing_timer" && (src.kind == "compute" || src.kind == "notify")
      if !(ack || timer) || completed.contains p.flow then continue
      completed := completed.insert p.flow
    for f in successors do
      let some g := state.get? f | throw "unknown gate"
      if inbound && g.received == g.required then continue
      let k := (s.id, f)
      let some r := credits.get? k | throw s!"missing progress at dispatch {s.id} for flow {f}"
      let (count, bytes, ready) := advanceStage g.completed g.received g.predecessors.length
        g.required inbound delta
      require r.line (!g.active && r.beforeCount == g.completed && r.beforeBytes == g.received &&
        r.delta == delta && r.count == count && r.bytes == bytes && r.activated == ready &&
        r.localDone == (count == g.predecessors.length) && r.inboundDone == (bytes == g.required))
        "stage progress or activation disagrees with predecessor"
      state := state.insert f { g with completed := count, received := bytes, active := ready }
      seen := seen.insert k
      if ready then activated := activated.insert k
  unless seen.size == credits.size && gates.size == state.size * 2 do throw "extra stage evidence"
  for (f, g) in state do
    unless gates.get? (.final, f) == some g do throw s!"stage {f} disagrees at cut"
  return { t with progress := seen, activated, staged }

end LeanGuard.Days.Transport
