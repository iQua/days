import DaysExecutor.Image
import LeanGuard.Days.Semantics
import LeanGuard.Shared.Coverage
import LeanGuard.Shared.Csv
import LeanGuard.Shared.TraceSpec

namespace LeanGuard.Days.MechanismEventLog

open LeanGuard.Shared
open LeanGuard.Days.Semantics

def parseBit (value : String) : Except String Bool :=
  match value with
  | "0" => pure false
  | "1" => pure true
  | other => throw s!"invalid bit: '{other}'"

def parseStatus : String → Except String Rate.Status
  | "scheduled" => pure .scheduled
  | "blocked" => pure .blocked
  | "finished" => pure .finished
  | "stopped" => pure .stopped
  | other => throw s!"invalid rate status: '{other}'"

def parseNatList (value : String) : Except String (List Nat) := do
  if value = "" then
    pure []
  else
    value.splitOn ";" |>.mapM parseNat

abbrev Packet := Semantics.Packet

def parsePacket (value : String) : Except String Packet := do
  match value.splitOn ":" with
  | [id, flow, sizeBytes] =>
      pure { id := ← parseNat id, flow := ← parseNat flow, sizeBytes := ← parseNat sizeBytes }
  | _ => throw s!"invalid scheduler packet: '{value}'"

def parsePackets (value : String) : Except String (List Packet) := do
  if value = "" then
    pure []
  else
    value.splitOn ";" |>.mapM parsePacket

namespace RateLog

structure Row where
  key : DaysExecutor.EventKey
  nodeId : Nat
  flowId : Nat
  payloadId : Nat
  stopTimeNs : Nat
  currentPacketSizeBytes : Nat
  pacingIntervalNs : Nat
  packetSizeBytes : Nat
  totalBytes : Nat
  rateNumeratorBitsPerSecond : Nat
  rateDenominator : Nat
  beforePacketsEmitted : Nat
  beforeBytesEmitted : Nat
  beforeCreditQuanta : Nat
  beforeStatus : Rate.Status
  beforeNextTimeNs : Nat
  afterPacketsEmitted : Nat
  afterBytesEmitted : Nat
  afterCreditQuanta : Nat
  afterStatus : Rate.Status
  afterNextTimeNs : Nat
  srcLine : Nat
deriving DecidableEq, Repr

def parseRow (lineNo : Nat) (idx : Std.HashMap String Nat) (fields : Array String) :
    Except String Row := do
  let result : Except String Row := do
    pure
      { key :=
          { timeNs := ← parseNat (← getField idx fields "time_ns")
            phase := ← parseNat (← getField idx fields "event_phase")
            originNode := ← parseNat (← getField idx fields "event_origin_node")
            originSeq := ← parseNat (← getField idx fields "event_origin_sequence") }
        nodeId := ← parseNat (← getField idx fields "node_id")
        flowId := ← parseNat (← getField idx fields "flow_id")
        payloadId := ← parseNat (← getField idx fields "payload_id")
        stopTimeNs := ← parseNat (← getField idx fields "stop_time_ns")
        currentPacketSizeBytes := ← parseNat (← getField idx fields "current_packet_size_bytes")
        pacingIntervalNs := ← parseNat (← getField idx fields "pacing_interval_ns")
        packetSizeBytes := ← parseNat (← getField idx fields "packet_size_bytes")
        totalBytes := ← parseNat (← getField idx fields "total_bytes")
        rateNumeratorBitsPerSecond :=
          ← parseNat (← getField idx fields "rate_numerator_bits_per_second")
        rateDenominator := ← parseNat (← getField idx fields "rate_denominator")
        beforePacketsEmitted := ← parseNat (← getField idx fields "before_packets_emitted")
        beforeBytesEmitted := ← parseNat (← getField idx fields "before_bytes_emitted")
        beforeCreditQuanta := ← parseNat (← getField idx fields "before_credit_quanta")
        beforeStatus := ← parseStatus (← getField idx fields "before_status")
        beforeNextTimeNs := ← parseNat (← getField idx fields "before_next_time_ns")
        afterPacketsEmitted := ← parseNat (← getField idx fields "after_packets_emitted")
        afterBytesEmitted := ← parseNat (← getField idx fields "after_bytes_emitted")
        afterCreditQuanta := ← parseNat (← getField idx fields "after_credit_quanta")
        afterStatus := ← parseStatus (← getField idx fields "after_status")
        afterNextTimeNs := ← parseNat (← getField idx fields "after_next_time_ns")
        srcLine := lineNo }
  match result with
  | .ok row => pure row
  | .error error => throw s!"line {lineNo}: {error}"

def sameSource (first second : Row) : Bool :=
  first.nodeId = second.nodeId && first.flowId = second.flowId

def sameConfig (first second : Row) : Bool :=
  first.stopTimeNs = second.stopTimeNs &&
    first.pacingIntervalNs = second.pacingIntervalNs &&
    first.packetSizeBytes = second.packetSizeBytes &&
    first.totalBytes = second.totalBytes &&
    first.rateNumeratorBitsPerSecond = second.rateNumeratorBitsPerSecond &&
    first.rateDenominator = second.rateDenominator

def continuous (first second : Row) : Bool :=
  first.afterPacketsEmitted = second.beforePacketsEmitted &&
    first.afterBytesEmitted = second.beforeBytesEmitted &&
    first.afterCreditQuanta = second.beforeCreditQuanta &&
    first.afterStatus = second.beforeStatus &&
    first.afterNextTimeNs = second.beforeNextTimeNs

def checkRow (row : Row) : Except String Unit := do
  require row.srcLine (row.key.phase = 1) "rate pacing certificate must have phase 1"
  require row.srcLine (row.pacingIntervalNs > 0) "pacing interval must be positive"
  require row.srcLine (row.packetSizeBytes > 0) "packet size must be positive"
  require row.srcLine (row.key.timeNs ≤ row.stopTimeNs) "rate tick after stop"
  require row.srcLine (row.rateNumeratorBitsPerSecond > 0 && row.rateDenominator > 0 &&
    Nat.gcd row.rateNumeratorBitsPerSecond row.rateDenominator == 1) "invalid rational rate"
  require row.srcLine (row.totalBytes > row.beforeBytesEmitted) "rate tick is already finished"
  require row.srcLine
    (row.beforeStatus = .scheduled || row.beforeStatus = .blocked)
    "rate tick must begin scheduled or blocked"
  require row.srcLine (row.beforeNextTimeNs = row.key.timeNs)
    "rate event time does not match before-state deadline"
  let expectedPacket := min row.packetSizeBytes (row.totalBytes - row.beforeBytesEmitted)
  require row.srcLine (row.currentPacketSizeBytes = expectedPacket)
    "rate current packet size mismatch"
  let before : Rate.State :=
    { rateNumeratorBitsPerSecond := row.rateNumeratorBitsPerSecond
      rateDenominator := row.rateDenominator
      pacingIntervalNs := row.pacingIntervalNs
      packetSizeBytes := row.packetSizeBytes
      totalBytes := row.totalBytes
      emittedBytes := row.beforeBytesEmitted
      creditQuanta := row.beforeCreditQuanta }
  let expected := Rate.tick before row.currentPacketSizeBytes row.key.timeNs row.stopTimeNs
  require row.srcLine ((row.beforeStatus == .scheduled) == (expected.emittedBytes > 0))
    "rate status disagrees with available credit"
  let emittedPacket := if expected.emittedBytes = 0 then 0 else 1
  require row.srcLine
    (row.afterPacketsEmitted = row.beforePacketsEmitted + emittedPacket)
    "rate packet counter mismatch"
  require row.srcLine
    (row.afterBytesEmitted = expected.state.emittedBytes &&
      row.afterCreditQuanta = expected.state.creditQuanta && row.afterStatus = expected.nextStatus)
    "rate after-state mismatch"
  let expectedTime := expected.nextTimeNs.getD row.beforeNextTimeNs
  require row.srcLine (row.afterNextTimeNs = expectedTime) "rate next deadline mismatch"

def canonicalize (rows : List Row) : Except String (List Row) := do
  let sorted := rows.toArray.qsort (fun a b => decide (a.key < b.key)) |>.toList
  let rec check : List Row → Except String Unit
    | [] | [_] => pure ()
    | first :: second :: rest => do
        require second.srcLine (first.key < second.key) "duplicate canonical event key"
        check (second :: rest)
  check sorted
  pure sorted

def checkRows (rows : List Row) : Except String Unit := do
  let rows ← canonicalize rows
  let rec continuity (previous : List Row) : List Row → Except String Unit
    | [] => pure ()
    | row :: rest => do
        match previous.find? (sameSource · row) with
        | none => pure ()
        | some prior =>
            require row.srcLine (sameConfig prior row)
              s!"rate config discontinuity for source (node_id={row.nodeId}, flow_id={row.flowId})"
            require row.srcLine (continuous prior row)
              s!"rate state discontinuity for source (node_id={row.nodeId}, flow_id={row.flowId})"
        continuity (row :: previous.filter (fun prior => !sameSource prior row)) rest
  continuity [] rows
  for row in rows do checkRow row

def parseCsv (content : String) : Except String (List Row) :=
  parseCsvRows content
    ["time_ns", "event_phase", "event_origin_node", "event_origin_sequence", "node_id",
     "flow_id", "payload_id", "stop_time_ns", "current_packet_size_bytes",
     "pacing_interval_ns", "packet_size_bytes", "total_bytes",
     "rate_numerator_bits_per_second", "rate_denominator", "before_packets_emitted",
     "before_bytes_emitted", "before_credit_quanta", "before_status", "before_next_time_ns",
     "after_packets_emitted", "after_bytes_emitted", "after_credit_quanta", "after_status",
     "after_next_time_ns"]
    parseRow

end RateLog

namespace PfcLog

inductive Kind
  | threshold
  | control
deriving DecidableEq, Repr

inductive OccupancyAction
  | admit
  | drain
deriving DecidableEq, Repr

def parseKind : String → Except String Kind
  | "threshold" => pure .threshold
  | "control" => pure .control
  | other => throw s!"invalid PFC row kind: '{other}'"

def parseOccupancyAction : String → Except String OccupancyAction
  | "admit" => pure .admit
  | "drain" => pure .drain
  | other => throw s!"invalid PFC occupancy action: '{other}'"

def parseControl : String → Except String Pfc.Control
  | "pause" => pure .pause
  | "resume" => pure .resume
  | other => throw s!"invalid PFC control action: '{other}'"

structure Row where
  key : DaysExecutor.EventKey
  nodeId : Nat
  queueId : Nat
  kind : Kind
  controlledLink : Nat
  controller : Option Nat
  priority : Nat
  xonBytes : Option Nat
  xoffBytes : Option Nat
  bufferCapacityBytes : Option Nat
  amountBytes : Option Nat
  occupancyAction : Option OccupancyAction
  beforeOccupancyBytes : Option Nat
  beforeAsserted : Option Bool
  afterOccupancyBytes : Option Nat
  afterAsserted : Option Bool
  controlAction : Option Pfc.Control
  beforeControllers : List Nat
  afterControllers : List Nat
  srcLine : Nat
deriving DecidableEq, Repr

def parseOptBit (value : String) : Except String (Option Bool) :=
  parseOpt parseBit value

def parseOptOccupancyAction (value : String) : Except String (Option OccupancyAction) :=
  parseOpt parseOccupancyAction value

def parseOptControl (value : String) : Except String (Option Pfc.Control) :=
  parseOpt parseControl value

def parseRow (lineNo : Nat) (idx : Std.HashMap String Nat) (fields : Array String) :
    Except String Row := do
  let result : Except String Row := do
    pure
      { key :=
          { timeNs := ← parseNat (← getField idx fields "time_ns")
            phase := ← parseNat (← getField idx fields "event_phase")
            originNode := ← parseNat (← getField idx fields "event_origin_node")
            originSeq := ← parseNat (← getField idx fields "event_origin_sequence") }
        nodeId := ← parseNat (← getField idx fields "node_id")
        queueId := ← parseNat (← getField idx fields "queue_id")
        kind := ← parseKind (← getField idx fields "kind")
        controlledLink := ← parseNat (← getField idx fields "controlled_link")
        controller := ← parseOpt parseNat (← getField idx fields "controller")
        priority := ← parseNat (← getField idx fields "priority")
        xonBytes := ← parseOpt parseNat (← getField idx fields "xon_bytes")
        xoffBytes := ← parseOpt parseNat (← getField idx fields "xoff_bytes")
        bufferCapacityBytes :=
          ← parseOpt parseNat (← getField idx fields "buffer_capacity_bytes")
        amountBytes := ← parseOpt parseNat (← getField idx fields "amount_bytes")
        occupancyAction :=
          ← parseOptOccupancyAction (← getField idx fields "occupancy_action")
        beforeOccupancyBytes :=
          ← parseOpt parseNat (← getField idx fields "before_occupancy_bytes")
        beforeAsserted := ← parseOptBit (← getField idx fields "before_asserted")
        afterOccupancyBytes :=
          ← parseOpt parseNat (← getField idx fields "after_occupancy_bytes")
        afterAsserted := ← parseOptBit (← getField idx fields "after_asserted")
        controlAction := ← parseOptControl (← getField idx fields "control_action")
        beforeControllers := ← parseNatList (← getField idx fields "before_controllers")
        afterControllers := ← parseNatList (← getField idx fields "after_controllers")
        srcLine := lineNo }
  match result with
  | .ok row => pure row
  | .error error => throw s!"line {lineNo}: {error}"

def requireSome (line : Nat) (name : String) : Option α → Except String α
  | some value => pure value
  | none => throw s!"line {line}: missing required field: {name}"

def strictlyIncreasing : List Nat → Bool
  | [] | [_] => true
  | first :: second :: rest => first < second && strictlyIncreasing (second :: rest)

def checkThreshold (row : Row) : Except String Unit := do
  let xon ← requireSome row.srcLine "xon_bytes" row.xonBytes
  let xoff ← requireSome row.srcLine "xoff_bytes" row.xoffBytes
  let capacity ← requireSome row.srcLine "buffer_capacity_bytes" row.bufferCapacityBytes
  let amount ← requireSome row.srcLine "amount_bytes" row.amountBytes
  let occupancyAction ←
    requireSome row.srcLine "occupancy_action" row.occupancyAction
  let beforeOccupancy ←
    requireSome row.srcLine "before_occupancy_bytes" row.beforeOccupancyBytes
  let beforeAsserted ← requireSome row.srcLine "before_asserted" row.beforeAsserted
  let afterOccupancy ←
    requireSome row.srcLine "after_occupancy_bytes" row.afterOccupancyBytes
  let afterAsserted ← requireSome row.srcLine "after_asserted" row.afterAsserted
  require row.srcLine
    (row.controller.isNone && row.beforeControllers.isEmpty && row.afterControllers.isEmpty)
    "PFC threshold row contains control-arrival state"
  require row.srcLine (xon < xoff && xoff ≤ capacity) "invalid PFC threshold configuration"
  require row.srcLine (amount > 0 && beforeOccupancy ≤ capacity &&
    (if beforeAsserted then xon < beforeOccupancy else beforeOccupancy < xoff))
    "invalid PFC occupancy or assertion before transition"
  let occupancy ←
    match occupancyAction with
    | .admit => pure (beforeOccupancy + amount)
    | .drain => do
        require row.srcLine (amount ≤ beforeOccupancy) "PFC drain exceeds occupancy"
        pure (beforeOccupancy - amount)
  require row.srcLine (occupancy ≤ capacity) "PFC occupancy exceeds capacity"
  let before : Pfc.ThresholdState :=
    { xonBytes := xon, xoffBytes := xoff, asserted := beforeAsserted }
  let (after, emitted) := Pfc.occupancyTransition before occupancy
  require row.srcLine
    (afterOccupancy = occupancy && afterAsserted = after.asserted && row.controlAction = emitted)
    "PFC threshold after-state mismatch"
  require row.srcLine
    (row.key.phase = if occupancyAction = .admit then 0 else 2)
    "PFC occupancy transition has the wrong event phase"

def checkControl (row : Row) : Except String Unit := do
  let controller ← requireSome row.srcLine "controller" row.controller
  let action ← requireSome row.srcLine "control_action" row.controlAction
  require row.srcLine (row.key.phase = 0) "PFC control arrival must have phase 0"
  require row.srcLine (controller = row.key.originNode)
    "PFC controller does not match event origin"
  require row.srcLine
    (row.xonBytes.isNone && row.xoffBytes.isNone && row.bufferCapacityBytes.isNone &&
      row.amountBytes.isNone && row.occupancyAction.isNone &&
      row.beforeOccupancyBytes.isNone && row.beforeAsserted.isNone &&
      row.afterOccupancyBytes.isNone && row.afterAsserted.isNone)
    "PFC control row contains threshold-monitor state"
  require row.srcLine
    (strictlyIncreasing row.beforeControllers && strictlyIncreasing row.afterControllers)
    "PFC controller sets must be sorted and duplicate-free"
  let mask : Pfc.PauseMask := ({} : Pfc.PauseMask).insert row.priority row.beforeControllers
  let after := Pfc.applyControl mask row.priority controller action
  require row.srcLine (after.getD row.priority [] = row.afterControllers)
    "PFC controller-set after-state mismatch"

def checkRow (row : Row) : Except String Unit := do
  require row.srcLine (row.priority < 8) "PFC priority must be below 8"
  match row.kind with
  | .threshold => checkThreshold row
  | .control => checkControl row

def canonicalize (rows : List Row) : Except String (List Row) := do
  let sorted := rows.toArray.qsort (fun a b => decide (a.key < b.key)) |>.toList
  let rec check : List Row → Except String Unit
    | [] | [_] => pure ()
    | first :: second :: rest => do
        require second.srcLine (first.key < second.key) "duplicate canonical event key"
        check (second :: rest)
  check sorted
  pure sorted

structure MonitorState where
  xonBytes : Option Nat
  xoffBytes : Option Nat
  bufferCapacityBytes : Option Nat
  afterOccupancyBytes : Option Nat
  afterAsserted : Option Bool
deriving DecidableEq, Repr

structure ReplayState where
  monitors : Std.HashMap (Nat × Nat × Nat × Nat) MonitorState := {}
  queues : Std.HashMap (Nat × Nat × Nat × Nat) (List Nat) := {}
  pending : Std.HashMap (Nat × Nat × Nat × Bool) Nat := {}
  lastKey : Option DaysExecutor.EventKey := none
deriving Repr

def stepRow (state : ReplayState) (row : Row) : Except String ReplayState := do
  match state.lastKey with
  | none => pure ()
  | some previous =>
      require row.srcLine (decide (previous < row.key)) "global key went backwards"
  let id := (row.nodeId, row.queueId, row.controlledLink, row.priority)
  match row.kind with
  | .threshold =>
      if let some prior := state.monitors.get? id then
        require row.srcLine
          (prior.xonBytes = row.xonBytes && prior.xoffBytes = row.xoffBytes &&
            prior.bufferCapacityBytes = row.bufferCapacityBytes)
          s!"PFC threshold config discontinuity for monitor (node_id={row.nodeId}, queue_id={row.queueId}, controlled_link={row.controlledLink}, priority={row.priority})"
        require row.srcLine
          (prior.afterOccupancyBytes = row.beforeOccupancyBytes &&
            prior.afterAsserted = row.beforeAsserted)
          s!"PFC threshold state discontinuity for monitor (node_id={row.nodeId}, queue_id={row.queueId}, controlled_link={row.controlledLink}, priority={row.priority})"
  | .control =>
      if let some priorControllers := state.queues.get? id then
        require row.srcLine (priorControllers = row.beforeControllers)
          s!"PFC controller-set discontinuity for queue (node_id={row.nodeId}, queue_id={row.queueId}, controlled_link={row.controlledLink}, priority={row.priority})"
  checkRow row
  let pending :=
    match row.controlAction with
    | none => state.pending
    | some action =>
        let key := (row.controller.getD row.nodeId, row.controlledLink, row.priority, action == .pause)
        let count := state.pending.getD key 0
        if row.kind == .threshold then state.pending.insert key (count + 1)
        else if count > 0 then state.pending.insert key (count - 1)
        else state.pending
  match row.kind with
  | .threshold =>
      let monitor : MonitorState :=
        { xonBytes := row.xonBytes
          xoffBytes := row.xoffBytes
          bufferCapacityBytes := row.bufferCapacityBytes
          afterOccupancyBytes := row.afterOccupancyBytes
          afterAsserted := row.afterAsserted }
      pure { state with monitors := state.monitors.insert id monitor, pending, lastKey := some row.key }
  | .control =>
      pure { state with queues := state.queues.insert id row.afterControllers, pending, lastKey := some row.key }

def recordCover (coverage : CoverageState) (row : Row) : CoverageState :=
  let coverage := covSeen (covTick coverage) row.priority
  let coverage := if coverage.seen.size ≥ 2 then covHit coverage "multi_priority_seen" else coverage
  match row.kind with
  | .threshold =>
      match row.occupancyAction, row.beforeAsserted, row.afterOccupancyBytes, row.xonBytes, row.xoffBytes with
      | some .admit, some false, some occ, _, some xoff =>
          if xoff ≤ occ then
            let coverage := covHit coverage "pause_assert"
            if occ = xoff then covHit coverage "occ_eq_xoff"
            else covHit coverage "occ_gt_xoff"
          else
            covHit coverage "admit_below_xoff"
      | some .admit, some true, _, _, _ =>
          covHit coverage "admit_while_asserted"
      | some .drain, some false, _, _, _ =>
          covHit coverage "drain_while_unasserted"
      | some .drain, some true, some occ, some xon, _ =>
          if occ ≤ xon then
            let coverage := covHit coverage "resume_assert"
            if occ = xon then covHit coverage "occ_eq_xon"
            else covHit coverage "occ_lt_xon"
          else
            covHit coverage "drain_above_xon"
      | _, _, _, _, _ => coverage
  | .control =>
      match row.controlAction with
      | some .pause =>
          let coverage := covHit coverage "control_pause"
          if row.afterControllers.length ≥ 2 then
            covHit coverage "multi_controller_pause"
          else
            coverage
      | some .resume =>
          let coverage := covHit coverage "control_resume"
          if !row.afterControllers.isEmpty then
            covHit coverage "control_resume_still_paused"
          else
            coverage
      | none => coverage

def traceSpec : TraceSpec :=
  { Row := Row
    State := ReplayState
    init := {}
    step := stepRow }

def observeCoverage (coverage : CoverageState) (_ : ReplayState) (row : Row) : CoverageState :=
  recordCover coverage row

def replayCanonicalRowsWithCoverage (rows : List Row) (coverage : CoverageState) :
    Except (String × CoverageState) (ReplayState × CoverageState) :=
  TraceSpec.replayWithObserverM traceSpec observeCoverage traceSpec.init rows coverage

theorem replayCanonicalRowsWithCoverage_sound {rows : List Row} {coverage : CoverageState}
    {state : ReplayState} {coverage' : CoverageState} :
    replayCanonicalRowsWithCoverage rows coverage = .ok (state, coverage') →
      TraceSpec.Replay traceSpec traceSpec.init rows state := by
  intro h
  exact TraceSpec.replayWithObserverM_sound traceSpec observeCoverage h

theorem replayCanonicalRowsWithCoverage_agrees (rows : List Row) (coverage : CoverageState) :
    Except.mapError Prod.fst ((replayCanonicalRowsWithCoverage rows coverage).map Prod.fst) =
      TraceSpec.replayM traceSpec traceSpec.init rows :=
  TraceSpec.replayWithObserverM_agrees traceSpec observeCoverage traceSpec.init rows coverage

def checkPending (state : ReplayState) : Except String Unit := do
  unless state.pending.toList.all (·.2 == 0) do throw "missing PFC control delivery"

def checkRowsWithCoverage (rows : List Row) (complete : Bool := false) : CheckOutcome :=
  match canonicalize rows with
  | .error error => .error (error, {})
  | .ok sorted =>
      match replayCanonicalRowsWithCoverage sorted {} with
      | .error error => .error error
      | .ok (state, coverage) =>
          if complete then
            match checkPending state with
            | .error error => .error (error, coverage)
            | .ok _ => .ok coverage
          else
            .ok coverage

theorem checkRowsWithCoverage_sound {rows : List Row} {complete : Bool} {coverage : CoverageState} :
    checkRowsWithCoverage rows complete = .ok coverage →
      ∃ sorted state,
        canonicalize rows = .ok sorted ∧
        TraceSpec.Replay traceSpec traceSpec.init sorted state ∧
        (complete = false ∨ checkPending state = .ok ()) := by
  intro h
  unfold checkRowsWithCoverage at h
  cases hcanon : canonicalize rows with
  | error error => simp [hcanon] at h
  | ok sorted =>
      simp [hcanon] at h
      cases hrun : replayCanonicalRowsWithCoverage sorted {} with
      | error error => simp [hrun] at h
      | ok pair =>
          rcases pair with ⟨state, coverage'⟩
          simp [hrun] at h
          cases complete with
          | false =>
              exact ⟨sorted, state, rfl, replayCanonicalRowsWithCoverage_sound hrun, Or.inl rfl⟩
          | true =>
              simp at h
              cases hpend : checkPending state with
              | error error => simp [hpend] at h
              | ok _ =>
                  exact ⟨sorted, state, rfl, replayCanonicalRowsWithCoverage_sound hrun, Or.inr hpend⟩

def checkRows (rows : List Row) (complete : Bool := false) : Except String Unit :=
  match checkRowsWithCoverage rows complete with
  | .ok _ => pure ()
  | .error (error, _) => throw error

def parseCsv (content : String) (allowEmpty : Bool := false) : Except String (List Row) :=
  parseCsvRows content
    ["time_ns", "event_phase", "event_origin_node", "event_origin_sequence", "node_id",
     "queue_id", "kind", "controlled_link", "controller", "priority", "xon_bytes",
     "xoff_bytes", "buffer_capacity_bytes", "amount_bytes", "occupancy_action",
     "before_occupancy_bytes", "before_asserted", "after_occupancy_bytes", "after_asserted",
     "control_action", "before_controllers", "after_controllers"]
    parseRow (allowEmpty := allowEmpty)

/-- The standalone file claims a complete run. Partial companions need the
event inventory to distinguish an omitted delivery from an in-flight frame. -/
def checkCompleteWithCoverage (rows : List Row) : CheckOutcome := checkRowsWithCoverage rows true

def checkComplete (rows : List Row) : Except String Unit := checkRows rows true

end PfcLog

/-- A service-only CSV cannot establish eligibility. It can still rule out
duplicate candidates and a retired packet reappearing at this switch. -/
private def checkRowCandidates (retired : Std.HashSet (Nat × Nat))
    (line node : Nat) (packets : List Packet) (selected : Nat) :
    Except String (Std.HashSet (Nat × Nat)) := do
  let mut seen : Std.HashSet Nat := ∅
  for p in packets do
    require line (0 < p.sizeBytes && p.sizeBytes < 2^64) "invalid scheduler packet size"
    require line (!seen.contains p.id) s!"duplicate scheduler candidate {p.id}"
    require line (!retired.contains (node, p.id)) s!"retired scheduler payload {p.id}"
    seen := seen.insert p.id
  pure (retired.insert (node, selected))

namespace DrrLog

structure Row where
  key : DaysExecutor.EventKey
  nodeId : Nat
  queueId : Nat
  classCount : Nat
  quantaBytes : List Nat
  beforeDeficitsBytes : List Nat
  beforeCurrentClass : Nat
  scanSteps : Nat
  eligiblePackets : List Packet
  selectedPayload : Nat
  afterDeficitsBytes : List Nat
  afterCurrentClass : Nat
  srcLine : Nat
deriving DecidableEq, Repr

def parseRow (lineNo : Nat) (idx : Std.HashMap String Nat) (fields : Array String) :
    Except String Row := do
  let result : Except String Row := do
    pure
      { key :=
          { timeNs := ← parseNat (← getField idx fields "time_ns")
            phase := ← parseNat (← getField idx fields "event_phase")
            originNode := ← parseNat (← getField idx fields "event_origin_node")
            originSeq := ← parseNat (← getField idx fields "event_origin_sequence") }
        nodeId := ← parseNat (← getField idx fields "node_id")
        queueId := ← parseNat (← getField idx fields "queue_id")
        classCount := ← parseNat (← getField idx fields "class_count")
        quantaBytes := ← parseNatList (← getField idx fields "quanta_bytes")
        beforeDeficitsBytes :=
          ← parseNatList (← getField idx fields "before_deficits_bytes")
        beforeCurrentClass := ← parseNat (← getField idx fields "before_current_class")
        scanSteps := ← parseNat (← getField idx fields "scan_steps")
        eligiblePackets := ← parsePackets (← getField idx fields "eligible_packets")
        selectedPayload := ← parseNat (← getField idx fields "selected_payload")
        afterDeficitsBytes := ← parseNatList (← getField idx fields "after_deficits_bytes")
        afterCurrentClass := ← parseNat (← getField idx fields "after_current_class")
        srcLine := lineNo }
  match result with
  | .ok row => pure row
  | .error error => throw s!"line {lineNo}: {error}"

def checkRow (row : Row) : Except String Unit := do
  require row.srcLine (row.key.phase = 2) "DRR service certificate must have phase 2"
  require row.srcLine (row.classCount > 0) "DRR class count must be positive"
  require row.srcLine
    (row.quantaBytes.length = row.classCount &&
      row.beforeDeficitsBytes.length = row.classCount &&
      row.afterDeficitsBytes.length = row.classCount)
    "DRR state vector length mismatch"
  require row.srcLine (row.quantaBytes.all (· > 0)) "DRR quanta must be positive"
  require row.srcLine (row.beforeDeficitsBytes.all (· < 2^64) && row.quantaBytes.all (· < 2^64))
    "DRR input exceeds u64"
  -- Service-only traces assume no hidden paused backlog. The witness checker
  -- passes both physical and eligible lists, including any paused waiters.
  let (packet, cursor, deficits, scans) ← Drr.schedule row.srcLine row.quantaBytes
    row.beforeDeficitsBytes row.beforeCurrentClass row.eligiblePackets row.eligiblePackets
  require row.srcLine (packet.id = row.selectedPayload) "DRR selected payload mismatch"
  require row.srcLine (scans = row.scanSteps) "DRR scan count mismatch"
  require row.srcLine (deficits = row.afterDeficitsBytes && cursor = row.afterCurrentClass)
    "DRR after-state mismatch"

def canonicalize (rows : List Row) : Except String (List Row) := do
  let sorted := rows.toArray.qsort (fun a b => decide (a.key < b.key)) |>.toList
  let rec check : List Row → Except String Unit
    | [] | [_] => pure ()
    | first :: second :: rest => do
        require second.srcLine (first.key < second.key) "duplicate canonical event key"
        check (second :: rest)
  check sorted
  pure sorted

structure QueueState where
  classCount : Nat
  quantaBytes : List Nat
  afterDeficitsBytes : List Nat
  afterCurrentClass : Nat
deriving DecidableEq, Repr

structure ReplayState where
  queues : Std.HashMap (Nat × Nat) QueueState := {}
  retired : Std.HashSet (Nat × Nat) := ∅
  lastKey : Option DaysExecutor.EventKey := none
deriving Repr

def stepRow (state : ReplayState) (row : Row) : Except String ReplayState := do
  match state.lastKey with
  | none => pure ()
  | some previous =>
      require row.srcLine (decide (previous < row.key)) "global key went backwards"
  let id := (row.nodeId, row.queueId)
  if let some prior := state.queues.get? id then
    require row.srcLine
      (prior.classCount = row.classCount && prior.quantaBytes = row.quantaBytes)
      s!"DRR config discontinuity for queue (node_id={row.nodeId}, queue_id={row.queueId})"
    require row.srcLine
      (prior.afterDeficitsBytes = row.beforeDeficitsBytes &&
        prior.afterCurrentClass = row.beforeCurrentClass)
      s!"DRR state discontinuity for queue (node_id={row.nodeId}, queue_id={row.queueId})"
  let retired ← checkRowCandidates state.retired row.srcLine row.nodeId row.eligiblePackets
    row.selectedPayload
  checkRow row
  let next : QueueState :=
    { classCount := row.classCount
      quantaBytes := row.quantaBytes
      afterDeficitsBytes := row.afterDeficitsBytes
      afterCurrentClass := row.afterCurrentClass }
  pure { queues := state.queues.insert id next, retired, lastKey := some row.key }

def recordCover (coverage : CoverageState) (row : Row) : CoverageState :=
  let coverage := covTick coverage
  let coverage := if row.classCount ≥ 2 then covHit coverage "class_count_ge_2" else coverage
  if row.classCount = 0 then coverage
  else
    let eligClasses := row.eligiblePackets.foldl
      (fun (seen : Std.HashSet Nat) p => seen.insert (packetClass p row.classCount)) ∅
    let coverage :=
      if eligClasses.size ≥ 2 then covHit coverage "multi_class_eligible" else coverage
    let wraps := (row.beforeCurrentClass + row.scanSteps) / row.classCount
    let coverage :=
      if row.scanSteps = 0 then covHit coverage "scan_steps_zero"
      else if wraps = 0 then covHit coverage "scan_advance_no_wrap"
      else if wraps = 1 then covHit coverage "single_wrap_grant"
      else covHit coverage "multi_wrap_grant"
    let selected := row.afterCurrentClass
    let nonempty := row.eligiblePackets.any fun q =>
      q.id != row.selectedPayload && packetClass q row.classCount == selected
    let selectedAfter := row.afterDeficitsBytes.getD selected 0
    let coverage :=
      if !nonempty then covHit coverage "deficit_reset_on_drain"
      else if selectedAfter = 0 then covHit coverage "deficit_exact_zero_nonempty"
      else covHit coverage "deficit_positive_remaining"
    let otherAccumulated :=
      (List.range row.classCount).any fun i =>
        i != selected &&
          row.beforeDeficitsBytes.getD i 0 < row.afterDeficitsBytes.getD i 0
    if otherAccumulated then covHit coverage "other_class_accumulates_deficit" else coverage

def traceSpec : TraceSpec :=
  { Row := Row
    State := ReplayState
    init := {}
    step := stepRow }

def observeCoverage (coverage : CoverageState) (_ : ReplayState) (row : Row) : CoverageState :=
  recordCover coverage row

def replayCanonicalRowsWithCoverage (rows : List Row) (coverage : CoverageState) :
    Except (String × CoverageState) (ReplayState × CoverageState) :=
  TraceSpec.replayWithObserverM traceSpec observeCoverage traceSpec.init rows coverage

theorem replayCanonicalRowsWithCoverage_sound {rows : List Row} {coverage : CoverageState}
    {state : ReplayState} {coverage' : CoverageState} :
    replayCanonicalRowsWithCoverage rows coverage = .ok (state, coverage') →
      TraceSpec.Replay traceSpec traceSpec.init rows state := by
  intro h
  exact TraceSpec.replayWithObserverM_sound traceSpec observeCoverage h

theorem replayCanonicalRowsWithCoverage_agrees (rows : List Row) (coverage : CoverageState) :
    Except.mapError Prod.fst ((replayCanonicalRowsWithCoverage rows coverage).map Prod.fst) =
      TraceSpec.replayM traceSpec traceSpec.init rows :=
  TraceSpec.replayWithObserverM_agrees traceSpec observeCoverage traceSpec.init rows coverage

def checkRowsWithCoverage (rows : List Row) : CheckOutcome :=
  match canonicalize rows with
  | .error error => .error (error, {})
  | .ok sorted =>
      match replayCanonicalRowsWithCoverage sorted {} with
      | .error error => .error error
      | .ok (_, coverage) => .ok coverage

theorem checkRowsWithCoverage_sound {rows : List Row} {coverage : CoverageState} :
    checkRowsWithCoverage rows = .ok coverage →
      ∃ sorted state,
        canonicalize rows = .ok sorted ∧
        TraceSpec.Replay traceSpec traceSpec.init sorted state := by
  intro h
  unfold checkRowsWithCoverage at h
  cases hcanon : canonicalize rows with
  | error error => simp [hcanon] at h
  | ok sorted =>
      simp [hcanon] at h
      cases hrun : replayCanonicalRowsWithCoverage sorted {} with
      | error error => simp [hrun] at h
      | ok pair =>
          rcases pair with ⟨state, coverage'⟩
          simp [hrun] at h
          exact ⟨sorted, state, rfl, replayCanonicalRowsWithCoverage_sound hrun⟩

def checkRows (rows : List Row) : Except String Unit :=
  match checkRowsWithCoverage rows with
  | .ok _ => pure ()
  | .error (error, _) => throw error

def parseCsv (content : String) : Except String (List Row) :=
  parseCsvRows content
    ["time_ns", "event_phase", "event_origin_node", "event_origin_sequence", "node_id",
     "queue_id", "class_count", "quanta_bytes", "before_deficits_bytes",
     "before_current_class", "scan_steps", "eligible_packets", "selected_payload",
     "after_deficits_bytes", "after_current_class"]
    parseRow

end DrrLog

namespace WrrLog

structure Row where
  key : DaysExecutor.EventKey
  nodeId : Nat
  queueId : Nat
  classCount : Nat
  weights : List Nat
  beforePacketsSent : List Nat
  beforeCurrentClass : Nat
  eligiblePackets : List Packet
  selectedPayload : Nat
  afterPacketsSent : List Nat
  afterCurrentClass : Nat
  srcLine : Nat
deriving DecidableEq, Repr

def parseRow (lineNo : Nat) (idx : Std.HashMap String Nat) (fields : Array String) :
    Except String Row := do
  let result : Except String Row := do
    pure
      { key :=
          { timeNs := ← parseNat (← getField idx fields "time_ns")
            phase := ← parseNat (← getField idx fields "event_phase")
            originNode := ← parseNat (← getField idx fields "event_origin_node")
            originSeq := ← parseNat (← getField idx fields "event_origin_sequence") }
        nodeId := ← parseNat (← getField idx fields "node_id")
        queueId := ← parseNat (← getField idx fields "queue_id")
        classCount := ← parseNat (← getField idx fields "class_count")
        weights := ← parseNatList (← getField idx fields "weights")
        beforePacketsSent := ← parseNatList (← getField idx fields "before_packets_sent")
        beforeCurrentClass := ← parseNat (← getField idx fields "before_current_class")
        eligiblePackets := ← parsePackets (← getField idx fields "eligible_packets")
        selectedPayload := ← parseNat (← getField idx fields "selected_payload")
        afterPacketsSent := ← parseNatList (← getField idx fields "after_packets_sent")
        afterCurrentClass := ← parseNat (← getField idx fields "after_current_class")
        srcLine := lineNo }
  match result with
  | .ok row => pure row
  | .error error => throw s!"line {lineNo}: {error}"

def checkRow (row : Row) : Except String Unit := do
  require row.srcLine (row.key.phase = 2) "WRR service certificate must have phase 2"
  require row.srcLine (row.classCount > 0) "WRR class count must be positive"
  require row.srcLine
    (row.weights.length = row.classCount &&
      row.beforePacketsSent.length = row.classCount &&
      row.afterPacketsSent.length = row.classCount)
    "WRR state vector length mismatch"
  require row.srcLine (row.weights.all (· > 0)) "WRR weights must be positive"
  let (packet, cursor, sent) ← Wrr.schedule row.srcLine row.weights row.beforePacketsSent
    row.beforeCurrentClass row.eligiblePackets
  require row.srcLine (packet.id = row.selectedPayload) "WRR selected payload mismatch"
  require row.srcLine (sent = row.afterPacketsSent && cursor = row.afterCurrentClass)
    "WRR after-state mismatch"

def canonicalize (rows : List Row) : Except String (List Row) := do
  let sorted := rows.toArray.qsort (fun a b => decide (a.key < b.key)) |>.toList
  let rec check : List Row → Except String Unit
    | [] | [_] => pure ()
    | first :: second :: rest => do
        require second.srcLine (first.key < second.key) "duplicate canonical event key"
        check (second :: rest)
  check sorted
  pure sorted

structure QueueState where
  classCount : Nat
  weights : List Nat
  afterPacketsSent : List Nat
  afterCurrentClass : Nat
deriving DecidableEq, Repr

structure ReplayState where
  queues : Std.HashMap (Nat × Nat) QueueState := {}
  retired : Std.HashSet (Nat × Nat) := ∅
  lastKey : Option DaysExecutor.EventKey := none
deriving Repr

def stepRow (state : ReplayState) (row : Row) : Except String ReplayState := do
  match state.lastKey with
  | none => pure ()
  | some previous =>
      require row.srcLine (decide (previous < row.key)) "global key went backwards"
  let id := (row.nodeId, row.queueId)
  if let some prior := state.queues.get? id then
    require row.srcLine
      (prior.classCount = row.classCount && prior.weights = row.weights)
      s!"WRR config discontinuity for queue (node_id={row.nodeId}, queue_id={row.queueId})"
    require row.srcLine
      (prior.afterPacketsSent = row.beforePacketsSent &&
        prior.afterCurrentClass = row.beforeCurrentClass)
      s!"WRR state discontinuity for queue (node_id={row.nodeId}, queue_id={row.queueId})"
  let retired ← checkRowCandidates state.retired row.srcLine row.nodeId row.eligiblePackets
    row.selectedPayload
  checkRow row
  let next : QueueState :=
    { classCount := row.classCount
      weights := row.weights
      afterPacketsSent := row.afterPacketsSent
      afterCurrentClass := row.afterCurrentClass }
  pure { queues := state.queues.insert id next, retired, lastKey := some row.key }

def recordCover (coverage : CoverageState) (row : Row) : CoverageState :=
  let coverage := covTick coverage
  let coverage := if row.classCount ≥ 2 then covHit coverage "class_count_ge_2" else coverage
  if row.classCount = 0 then coverage
  else
    let eligClasses := row.eligiblePackets.foldl
      (fun (seen : Std.HashSet Nat) p => seen.insert (packetClass p row.classCount)) ∅
    let coverage :=
      if eligClasses.size ≥ 2 then covHit coverage "multi_class_eligible" else coverage
    let bc := row.beforeCurrentClass
    let ac := row.afterCurrentClass
    let bSentBc := row.beforePacketsSent.getD bc 0
    let wBc := row.weights.getD bc 0
    let bSentAc := row.beforePacketsSent.getD ac 0
    let wAc := row.weights.getD ac 0
    let aSentAc := row.afterPacketsSent.getD ac 0
    let coverage :=
      if bc = ac && bSentBc < wBc then covHit coverage "stay_on_cursor" else coverage
    let coverage :=
      if wAc > 0 && aSentAc = wAc then covHit coverage "quota_exhausted_on_serve" else coverage
    let wrapped := wAc > 0 && bSentAc ≥ wAc
    let coverage := if wrapped then covHit coverage "full_cycle_wrap_reset" else coverage
    let coverage :=
      if bc != ac && wBc > 0 && bSentBc ≥ wBc then
        covHit coverage "advance_after_quota_exhausted"
      else coverage
    let baseOffset := (ac + row.classCount - bc % row.classCount) % row.classCount
    let offset := if wrapped then baseOffset + row.classCount else baseOffset
    let skippedEmpty := (List.range offset).any fun k =>
      !eligClasses.contains ((bc + k) % row.classCount)
    if skippedEmpty then covHit coverage "skip_empty_class" else coverage

def traceSpec : TraceSpec :=
  { Row := Row
    State := ReplayState
    init := {}
    step := stepRow }

def observeCoverage (coverage : CoverageState) (_ : ReplayState) (row : Row) : CoverageState :=
  recordCover coverage row

def replayCanonicalRowsWithCoverage (rows : List Row) (coverage : CoverageState) :
    Except (String × CoverageState) (ReplayState × CoverageState) :=
  TraceSpec.replayWithObserverM traceSpec observeCoverage traceSpec.init rows coverage

theorem replayCanonicalRowsWithCoverage_sound {rows : List Row} {coverage : CoverageState}
    {state : ReplayState} {coverage' : CoverageState} :
    replayCanonicalRowsWithCoverage rows coverage = .ok (state, coverage') →
      TraceSpec.Replay traceSpec traceSpec.init rows state := by
  intro h
  exact TraceSpec.replayWithObserverM_sound traceSpec observeCoverage h

theorem replayCanonicalRowsWithCoverage_agrees (rows : List Row) (coverage : CoverageState) :
    Except.mapError Prod.fst ((replayCanonicalRowsWithCoverage rows coverage).map Prod.fst) =
      TraceSpec.replayM traceSpec traceSpec.init rows :=
  TraceSpec.replayWithObserverM_agrees traceSpec observeCoverage traceSpec.init rows coverage

def checkRowsWithCoverage (rows : List Row) : CheckOutcome :=
  match canonicalize rows with
  | .error error => .error (error, {})
  | .ok sorted =>
      match replayCanonicalRowsWithCoverage sorted {} with
      | .error error => .error error
      | .ok (_, coverage) => .ok coverage

theorem checkRowsWithCoverage_sound {rows : List Row} {coverage : CoverageState} :
    checkRowsWithCoverage rows = .ok coverage →
      ∃ sorted state,
        canonicalize rows = .ok sorted ∧
        TraceSpec.Replay traceSpec traceSpec.init sorted state := by
  intro h
  unfold checkRowsWithCoverage at h
  cases hcanon : canonicalize rows with
  | error error => simp [hcanon] at h
  | ok sorted =>
      simp [hcanon] at h
      cases hrun : replayCanonicalRowsWithCoverage sorted {} with
      | error error => simp [hrun] at h
      | ok pair =>
          rcases pair with ⟨state, coverage'⟩
          simp [hrun] at h
          exact ⟨sorted, state, rfl, replayCanonicalRowsWithCoverage_sound hrun⟩

def checkRows (rows : List Row) : Except String Unit :=
  match checkRowsWithCoverage rows with
  | .ok _ => pure ()
  | .error (error, _) => throw error

def parseCsv (content : String) : Except String (List Row) :=
  parseCsvRows content
    ["time_ns", "event_phase", "event_origin_node", "event_origin_sequence", "node_id",
     "queue_id", "class_count", "weights", "before_packets_sent", "before_current_class",
     "eligible_packets", "selected_payload", "after_packets_sent", "after_current_class"]
    parseRow

end WrrLog

/-!
The Days AGO WFQ certificate (`wfq_transitions_csv`): one row per enqueue (phase 0), service start
(`select`, phase 2) and service completion (`complete`, phase 1) at a WFQ egress queue, and an
`initial` row (event-key columns empty) for a queue that does not start empty and idle.

The checker replays each queue from its `initial` row, or from the empty initial state; every
row's `before` state must equal the replayed state, and its `after` state, virtual start and
finish tag must equal the reference update. It tracks the waiting packets, their tags and their
PFC classes itself:
- a packet's PFC class is fixed for its lifetime: its `enqueue` row (or the `initial` row) gives
  it, and every listing must repeat it; on a queue without a PFC monitor (`pfc_monitor = 0`) every
  class is zero and nothing is ever paused;
- a `select` row must list exactly the waiting packets, with their tags and classes, and serve the
  least finish tag (the earliest enqueue among equal tags) among those whose class is not paused;
- on a queue with a PFC monitor the paused set must be the queue's pause state in the run's PFC
  certificate (`days_mechanisms_check pfc`, checked first) at the select's event key: the
  controller sets of its `control` rows before that key, from the starting paused set of the
  `initial` row (a priority it lists as paused has a non-empty controller set before its first
  `control` row, every other an empty one).
-/
namespace WfqLog

inductive Kind
  | initial
  | enqueue
  | select
  | complete
  deriving DecidableEq, Repr

def parseKind : String → Except String Kind
  | "initial" => pure .initial
  | "enqueue" => pure .enqueue
  | "select" => pure .select
  | "complete" => pure .complete
  | other => throw s!"invalid WFQ kind: '{other}'"

def phase : Kind → Nat
  | .enqueue => 0
  | .complete => 1
  | .select => 2
  | .initial => 0

def kindName : Kind → String
  | .initial => "initial"
  | .enqueue => "enqueue"
  | .select => "select"
  | .complete => "complete"

/-- An exact rational `numerator/denominator`, in lowest terms with a positive denominator. -/
def parseRat (value : String) : Except String Rat := do
  match value.splitOn "/" with
  | [numerator, denominator] =>
      let numerator ← parseNat numerator
      let denominator ← parseNat denominator
      if denominator = 0 then throw s!"zero denominator: '{value}'"
      if Nat.gcd numerator denominator ≠ 1 then throw s!"rational not in lowest terms: '{value}'"
      pure ((numerator : Rat) / (denominator : Rat))
  | _ => throw s!"invalid rational: '{value}'"

def parseRatList (value : String) : Except String (List Rat) := do
  if value = "" then pure [] else value.splitOn ";" |>.mapM parseRat

structure QueuedPacket where
  payload : Nat
  flow : Nat
  sizeBytes : Nat
  pfcPriority : Nat
  finish : Rat
  deriving DecidableEq, Repr

def parseQueuedPacket (value : String) : Except String QueuedPacket := do
  match value.splitOn ":" with
  | [payload, flow, sizeBytes, pfcPriority, finish] =>
      pure
        { payload := ← parseNat payload
          flow := ← parseNat flow
          sizeBytes := ← parseNat sizeBytes
          pfcPriority := ← parseNat pfcPriority
          finish := ← parseRat finish }
  | _ => throw s!"invalid WFQ queued packet: '{value}'"

def parseQueuedPackets (value : String) : Except String (List QueuedPacket) := do
  if value = "" then pure [] else value.splitOn ";" |>.mapM parseQueuedPacket

def parseState (idx : Std.HashMap String Nat) (fields : Array String) (side : String) :
    Except String Wfq.State := do
  pure
    { virtualTime := ← parseRat (← getField idx fields s!"{side}_virtual_time")
      lastUpdatedNs := ← parseNat (← getField idx fields s!"{side}_last_updated_ns")
      finishTimes := ← parseRatList (← getField idx fields s!"{side}_finish_tags")
      activePackets := ← parseNatList (← getField idx fields s!"{side}_active_packets") }

structure Row where
  key : DaysExecutor.EventKey
  kind : Kind
  nodeId : Nat
  queueId : Nat
  rateBps : Nat
  weights : List Nat
  pfcMonitor : Bool
  payload : Option Nat
  flow : Option Nat
  sizeBytes : Option Nat
  pfcPriority : Option Nat
  virtualStart : Option Rat
  finish : Option Rat
  before : Wfq.State
  queuedPackets : List QueuedPacket
  pausedPriorities : List Nat
  after : Wfq.State
  srcLine : Nat

def parseKey (kind : Kind) (idx : Std.HashMap String Nat) (fields : Array String) :
    Except String DaysExecutor.EventKey := do
  let columns := ["time_ns", "event_phase", "event_origin_node", "event_origin_sequence"]
  let values ← columns.mapM (getField idx fields)
  match kind, values with
  | .initial, values => do
      unless values.all (· = "") do throw "an initial row has no event key"
      pure { timeNs := 0, phase := 0, originNode := 0, originSeq := 0 }
  | _, [timeNs, phase, originNode, originSeq] =>
      pure
        { timeNs := ← parseNat timeNs
          phase := ← parseNat phase
          originNode := ← parseNat originNode
          originSeq := ← parseNat originSeq }
  | _, _ => throw "invalid event key"

def parseRow (lineNo : Nat) (idx : Std.HashMap String Nat) (fields : Array String) :
    Except String Row := do
  let result : Except String Row := do
    let kind ← parseKind (← getField idx fields "kind")
    pure
      { key := ← parseKey kind idx fields
        kind
        nodeId := ← parseNat (← getField idx fields "node_id")
        queueId := ← parseNat (← getField idx fields "queue_id")
        rateBps := ← parseNat (← getField idx fields "rate_bps")
        weights := ← parseNatList (← getField idx fields "weights")
        pfcMonitor := ← parseBit (← getField idx fields "pfc_monitor")
        payload := ← parseOpt parseNat (← getField idx fields "payload")
        flow := ← parseOpt parseNat (← getField idx fields "flow_id")
        sizeBytes := ← parseOpt parseNat (← getField idx fields "size_bytes")
        pfcPriority := ← parseOpt parseNat (← getField idx fields "pfc_priority")
        virtualStart := ← parseOpt parseRat (← getField idx fields "virtual_start")
        finish := ← parseOpt parseRat (← getField idx fields "finish_tag")
        before := ← parseState idx fields "before"
        queuedPackets := ← parseQueuedPackets (← getField idx fields "queued_packets")
        pausedPriorities := ← parseNatList (← getField idx fields "paused_priorities")
        after := ← parseState idx fields "after"
        srcLine := lineNo }
  match result with
  | .ok row => pure row
  | .error error => throw s!"line {lineNo}: {error}"

/-- A packet the queue holds: waiting, or in service. -/
structure Tagged where
  flow : Nat
  sizeBytes : Nat
  pfcPriority : Nat
  finish : Rat
  order : Nat
  deriving Repr

/-- One egress queue's replay: its configuration, its scheduler state and its packets. -/
structure QueueReplay where
  rateBps : Nat
  weights : List Nat
  pfcMonitor : Bool
  state : Wfq.State
  waiting : Std.HashMap Nat Tagged := {}
  inService : Option (Nat × Tagged) := none
  enqueued : Nat := 0
  retired : Std.HashSet Nat := ∅
  -- The standalone initial row can name a busy packet without its start.
  deadline : Option Nat := none

/-- One PFC priority's pause state at a queue: its controller set, or paused by a set the run
starts with and the PFC certificate has not yet named. -/
inductive PauseState
  | controllers (set : List Nat)
  | pausedAtStart
  deriving DecidableEq, Repr

def PauseState.paused : PauseState → Bool
  | .controllers set => !set.isEmpty
  | .pausedAtStart => true

/-- The replay of every WFQ queue and of the pause state of its PFC priorities. -/
structure Replay where
  queues : Std.HashMap (Nat × Nat) QueueReplay := {}
  pauses : Std.HashMap (Nat × Nat × Nat) PauseState := {}

def strictlyIncreasing : List Nat → Bool
  | first :: second :: rest => first < second && strictlyIncreasing (second :: rest)
  | _ => true

def queueLabel (row : Row) : String :=
  s!"queue (node_id={row.nodeId}, queue_id={row.queueId})"

def requireField (row : Row) (name : String) : Option α → Except String α
  | some value => pure value
  | none => throw s!"line {row.srcLine}: WFQ {kindName row.kind} row has no {name}"

/-- A packet's PFC class on a queue: any class with a monitor, zero without one. -/
def checkClass (row : Row) (monitor : Bool) (pfcPriority : Nat) : Except String Unit :=
  require row.srcLine (pfcPriority < 8 && (monitor || pfcPriority = 0))
    s!"WFQ PFC class {pfcPriority} on {queueLabel row}, which {if monitor then "has" else "has no"} PFC monitor"

/-- The listed packets are exactly the waiting packets, with their flows, sizes, tags and classes;
returns those whose class is not paused. -/
def checkListing (row : Row) (queue : QueueReplay) : Except String (List Wfq.Waiting) := do
  require row.srcLine (row.queuedPackets.length = queue.waiting.size)
    s!"WFQ select lists {row.queuedPackets.length} packets; {queueLabel row} has {queue.waiting.size} waiting"
  let (_, listed) ← row.queuedPackets.foldlM
    (fun (seen, listed) (packet : QueuedPacket) => do
      require row.srcLine (!seen.contains packet.payload)
        s!"WFQ select lists payload {packet.payload} twice"
      let tagged ←
        match queue.waiting.get? packet.payload with
        | none => throw s!"line {row.srcLine}: WFQ select lists payload {packet.payload}, which is not waiting"
        | some tagged => pure tagged
      require row.srcLine
        (tagged.flow = packet.flow && tagged.sizeBytes = packet.sizeBytes &&
          tagged.finish = packet.finish)
        s!"WFQ select lists payload {packet.payload} with a flow, size or finish tag other than its enqueue's"
      require row.srcLine (tagged.pfcPriority = packet.pfcPriority)
        s!"WFQ select lists payload {packet.payload} with PFC class {packet.pfcPriority}, but it was enqueued with class {tagged.pfcPriority}"
      let listed :=
        if row.pausedPriorities.contains packet.pfcPriority then listed
        else { payload := packet.payload, finish := packet.finish, order := tagged.order } :: listed
      pure (seen.insert packet.payload, listed))
    ((∅ : Std.HashSet Nat), ([] : List Wfq.Waiting))
  pure listed.reverse

/-- The paused priorities of a queue in the replayed pause state, ascending. -/
def pausedAt (pauses : Std.HashMap (Nat × Nat × Nat) PauseState) (node queue : Nat) : List Nat :=
  (List.range 8).filter fun priority =>
    (pauses.getD (node, queue, priority) (.controllers [])).paused

def step (pauses : Std.HashMap (Nat × Nat × Nat) PauseState) (queue : QueueReplay) (row : Row) :
    Except String QueueReplay := do
  let classId := (← requireField row "flow_id" row.flow) % row.weights.length
  let payload ← requireField row "payload" row.payload
  let flow ← requireField row "flow_id" row.flow
  let sizeBytes ← requireField row "size_bytes" row.sizeBytes
  require row.srcLine (0 < sizeBytes && sizeBytes < 2^64) "invalid WFQ packet size"
  match row.kind with
  | .initial => throw s!"line {row.srcLine}: a second initial row for {queueLabel row}"
  | .enqueue => do
      require row.srcLine (row.queuedPackets.isEmpty && row.pausedPriorities.isEmpty)
        "WFQ enqueue row lists queued packets or paused priorities"
      let pfcPriority ← requireField row "pfc_priority" row.pfcPriority
      checkClass row queue.pfcMonitor pfcPriority
      require row.srcLine (!queue.retired.contains payload) s!"retired WFQ payload {payload}"
      require row.srcLine
        (!queue.waiting.contains payload && (queue.inService.map (·.1) != some payload))
        s!"WFQ payload {payload} is enqueued twice"
      let (after, start, finish) ←
        Wfq.enqueue row.srcLine row.rateBps row.weights queue.state classId sizeBytes
          row.key.timeNs
      require row.srcLine (row.virtualStart = some start) "WFQ virtual start mismatch"
      require row.srcLine (row.finish = some finish) "WFQ finish tag mismatch"
      require row.srcLine (row.after = after) "WFQ enqueue after-state mismatch"
      pure
        { queue with
          state := after
          waiting :=
            queue.waiting.insert payload
              { flow, sizeBytes, pfcPriority, finish, order := queue.enqueued }
          enqueued := queue.enqueued + 1 }
  | .select => do
      require row.srcLine (row.virtualStart.isNone && row.pfcPriority.isNone)
        "WFQ select row has a virtual start or a PFC class column"
      require row.srcLine (strictlyIncreasing row.pausedPriorities)
        "WFQ paused priorities must be strictly increasing"
      let paused := pausedAt pauses row.nodeId row.queueId
      require row.srcLine (queue.pfcMonitor || row.pausedPriorities.isEmpty)
        s!"WFQ select on {queueLabel row}, which has no PFC monitor, claims paused priorities"
      require row.srcLine (row.pausedPriorities = paused)
        s!"WFQ select claims paused priorities {row.pausedPriorities}; the PFC certificate pauses {paused} on {queueLabel row}"
      require row.srcLine (queue.inService.isNone)
        s!"WFQ select while {queueLabel row} is transmitting"
      require row.srcLine (row.after = queue.state) "WFQ select changes the scheduler state"
      let eligible ← checkListing row queue
      let served ←
        match Wfq.least eligible with
        | none => throw s!"line {row.srcLine}: WFQ select with no eligible packet"
        | some served => pure served
      require row.srcLine (served.payload = payload)
        s!"WFQ served payload {payload}, but the least finish tag among the eligible packets is payload {served.payload}"
      let tagged ←
        match queue.waiting.get? payload with
        | none => throw s!"line {row.srcLine}: WFQ served payload {payload} is not waiting"
        | some tagged => pure tagged
      require row.srcLine
        (tagged.flow = flow && tagged.sizeBytes = sizeBytes && some tagged.finish = row.finish)
        "WFQ served packet differs from its enqueue"
      pure
        { queue with
          waiting := queue.waiting.erase payload
          inService := some (payload, tagged)
          deadline := some (row.key.timeNs + DaysExecutor.serializationTimeNs sizeBytes row.rateBps) }
  | .complete => do
      require row.srcLine
        (row.virtualStart.isNone && row.pfcPriority.isNone && row.queuedPackets.isEmpty &&
          row.pausedPriorities.isEmpty)
        "WFQ complete row has a virtual start, a PFC class, queued packets or paused priorities"
      let tagged ←
        match queue.inService with
        | some (inService, tagged) =>
            if inService = payload then pure tagged
            else throw s!"line {row.srcLine}: WFQ completes payload {payload}, but payload {inService} is in service"
        | none => throw s!"line {row.srcLine}: WFQ completes payload {payload} with nothing in service"
      require row.srcLine
        (tagged.flow = flow && tagged.sizeBytes = sizeBytes && some tagged.finish = row.finish)
        "WFQ completed packet differs from its enqueue"
      require row.srcLine (queue.deadline.all (· == row.key.timeNs)) "WFQ serialization deadline mismatch"
      let after ←
        Wfq.complete row.srcLine row.rateBps row.weights queue.state classId row.key.timeNs
      require row.srcLine (row.after = after) "WFQ complete after-state mismatch"
      pure { queue with state := after, inService := none, deadline := none,
                         retired := queue.retired.insert payload }

def checkShape (row : Row) : Except String Unit := do
  require row.srcLine (row.key.phase = phase row.kind || row.kind = .initial)
    s!"WFQ {kindName row.kind} row must have phase {phase row.kind}"
  let classCount := row.weights.length
  require row.srcLine (classCount > 0 && row.weights.all (· > 0))
    "WFQ weights must be nonempty and positive"
  require row.srcLine (row.rateBps > 0) "WFQ rate must be positive"
  require row.srcLine
    (row.before.finishTimes.length = classCount && row.before.activePackets.length = classCount &&
      row.after.finishTimes.length = classCount && row.after.activePackets.length = classCount)
    "WFQ state vector length mismatch"

/-- A queue's starting state: its waiting packets in queue order and its in-service packet, whose
counts by class must be the active counts, and its starting paused priorities. -/
def checkInitial (replay : Replay) (row : Row) : Except String Replay := do
  checkShape row
  let id := (row.nodeId, row.queueId)
  require row.srcLine (!replay.queues.contains id) s!"two initial rows for {queueLabel row}"
  require row.srcLine (row.before = row.after) "WFQ initial row changes its state"
  require row.srcLine (row.virtualStart.isNone) "WFQ initial row has a virtual start"
  require row.srcLine (strictlyIncreasing row.pausedPriorities && row.pausedPriorities.all (· < 8))
    "WFQ paused priorities must be strictly increasing PFC priorities"
  require row.srcLine (row.pfcMonitor || row.pausedPriorities.isEmpty)
    s!"WFQ initial row of {queueLabel row}, which has no PFC monitor, claims paused priorities"
  let inService ← match row.payload with
    | none => do
        require row.srcLine
          (row.flow.isNone && row.sizeBytes.isNone && row.pfcPriority.isNone && row.finish.isNone)
          "WFQ initial row describes an in-service packet without its payload"
        pure none
    | some payload => do
        let tagged : Tagged :=
          { flow := ← requireField row "flow_id" row.flow
            sizeBytes := ← requireField row "size_bytes" row.sizeBytes
            pfcPriority := ← requireField row "pfc_priority" row.pfcPriority
            finish := ← requireField row "finish_tag" row.finish
            order := 0 }
        checkClass row row.pfcMonitor tagged.pfcPriority
        pure (some (payload, tagged))
  let (waiting, enqueued) ← row.queuedPackets.foldlM
    (fun (waiting, order) (packet : QueuedPacket) => do
      require row.srcLine
        (!waiting.contains packet.payload && (inService.map (·.1) != some packet.payload))
        s!"WFQ initial row lists payload {packet.payload} twice"
      checkClass row row.pfcMonitor packet.pfcPriority
      pure
        (waiting.insert packet.payload
          { flow := packet.flow
            sizeBytes := packet.sizeBytes
            pfcPriority := packet.pfcPriority
            finish := packet.finish
            order : Tagged },
          order + 1))
    ((∅ : Std.HashMap Nat Tagged), 0)
  let classCount := row.weights.length
  let held := (inService.map (·.2.flow)).toList ++ row.queuedPackets.map (·.flow)
  let counts := (List.range classCount).map fun classId =>
    (held.filter (· % classCount = classId)).length
  require row.srcLine (counts = row.after.activePackets)
    s!"WFQ initial row of {queueLabel row}: its packets by class {counts} are not its active counts"
  let pauses := row.pausedPriorities.foldl
    (fun pauses priority => pauses.insert (row.nodeId, row.queueId, priority) .pausedAtStart)
    replay.pauses
  pure
    { queues :=
        replay.queues.insert id
          { rateBps := row.rateBps
            weights := row.weights
            pfcMonitor := row.pfcMonitor
            state := row.after
            waiting
            inService
            enqueued }
      pauses }

/-- Applies one `control` row of the PFC certificate to a WFQ queue's pause state. -/
def applyControl (monitors : Std.HashMap (Nat × Nat) Bool) (replay : Replay) (control : PfcLog.Row) :
    Except String Replay := do
  match monitors.get? (control.nodeId, control.queueId) with
  | none => pure replay
  | some false =>
      throw s!"pfc line {control.srcLine}: a PFC control row for WFQ queue (node_id={control.nodeId}, queue_id={control.queueId}), which has no PFC monitor"
  | some true =>
      let id := (control.nodeId, control.queueId, control.priority)
      match replay.pauses.getD id (.controllers []) with
      | .controllers set =>
          require control.srcLine (set = control.beforeControllers)
            s!"pfc: controllers {control.beforeControllers} before this row, but the WFQ queue's pause state holds {set}"
      | .pausedAtStart =>
          require control.srcLine (!control.beforeControllers.isEmpty)
            "pfc: the WFQ initial row starts this priority paused, but no controller pauses it"
      pure { replay with pauses := replay.pauses.insert id (.controllers control.afterControllers) }

def checkRow (monitors : Std.HashMap (Nat × Nat) Bool) (replay : Replay) (row : Row) :
    Except String Replay := do
  checkShape row
  let id := (row.nodeId, row.queueId)
  let queue := replay.queues.getD id
    { rateBps := row.rateBps
      weights := row.weights
      pfcMonitor := monitors.getD id false
      state := Wfq.initial row.weights.length }
  require row.srcLine
    (queue.rateBps = row.rateBps && queue.weights = row.weights && queue.pfcMonitor = row.pfcMonitor)
    s!"WFQ config discontinuity for {queueLabel row}"
  require row.srcLine (row.before = queue.state)
    s!"WFQ state discontinuity for {queueLabel row}"
  let queue ← step replay.pauses queue row
  pure { replay with queues := replay.queues.insert id queue }

def canonicalize (rows : List Row) : Except String (List Row) := do
  let sorted := rows.toArray.qsort (fun a b => decide (a.key < b.key)) |>.toList
  let rec check : List Row → Except String Unit
    | [] | [_] => pure ()
    | first :: second :: rest => do
        require second.srcLine (first.key < second.key) "duplicate canonical event key"
        check (second :: rest)
  check sorted
  pure sorted

structure ReplayState where
  monitors : Std.HashMap (Nat × Nat) Bool := {}
  replay : Replay := {}
  controls : List PfcLog.Row := []
  lastKey : Option DaysExecutor.EventKey := none

def stepRow (state : ReplayState) (row : Row) : Except String ReplayState := do
  match state.lastKey with
  | none => pure ()
  | some previous =>
      require row.srcLine (decide (previous < row.key)) "global key went backwards"
  let (due, later) := state.controls.span (fun control => decide (control.key < row.key))
  let replay ← due.foldlM (applyControl state.monitors) state.replay
  let replay ← checkRow state.monitors replay row
  pure { state with replay, controls := later, lastKey := some row.key }

/-- Classify the Parekh–Gallager fluid-clock integration step: returns `(crossed, exhausted)`
where `crossed` is the number of fluid departures crossed and `exhausted` is true when all
active fluid work drains (`total` reaches 0). -/
def fluidAdvanceSummary (rateBps : Nat) (weights : List Nat) (state : Wfq.State) (timeNs : Nat) :
    Nat × Bool := Id.run do
  let active := (state.finishTimes.zip weights).filter (fun (f, _) => state.virtualTime < f)
  let mut total := active.foldl (fun sum (_, w) => sum + w) 0
  let mut work := (((timeNs - state.lastUpdatedNs) * rateBps : Nat) : Rat) / 1_000_000_000
  let mut v := state.virtualTime
  let mut crossed := 0
  for (finish, weight) in active.mergeSort (fun a b => a.1 ≤ b.1) do
    let cost := (finish - v) * total
    if work ≤ cost then return (crossed, false)
    v := finish
    work := work - cost
    total := total - weight
    crossed := crossed + 1
  return (crossed, !active.isEmpty)

def recordCover (coverage : CoverageState) (row : Row) : CoverageState :=
  let coverage := covTick coverage
  let coverage := if row.weights.length ≥ 2 then covHit coverage "class_count_ge_2" else coverage
  match row.kind with
  | .initial => coverage
  | .enqueue =>
      let idle := row.before.activePackets.all (· = 0)
      if idle then
        covHit coverage "enqueue_when_idle"
      else
        let n := row.weights.length
        let coverage :=
          match row.flow with
          | some flow =>
              if n > 0 then
                let prevFinish := row.before.finishTimes.getD (flow % n) 0
                if row.after.virtualTime < prevFinish then
                  covHit coverage "enqueue_start_from_prev_finish"
                else
                  covHit coverage "enqueue_start_from_virtual_time"
              else coverage
          | none => coverage
        let (crossed, exhausted) :=
          fluidAdvanceSummary row.rateBps row.weights row.before row.key.timeNs
        let coverage :=
          if (crossed ≥ 1 && !exhausted) || crossed ≥ 2 then
            covHit coverage "fluid_advance_piecewise"
          else coverage
        if exhausted then covHit coverage "fluid_advance_exhausted" else coverage
  | .select =>
      let coverage :=
        if !row.pausedPriorities.isEmpty then covHit coverage "select_with_pfc_pause" else coverage
      let eligible := row.queuedPackets.filter fun p => !row.pausedPriorities.contains p.pfcPriority
      let coverage :=
        if eligible.length = 1 then covHit coverage "select_single_eligible"
        else if eligible.length ≥ 2 then covHit coverage "select_multi_eligible"
        else coverage
      match eligible with
      | [] => coverage
      | first :: rest =>
          let minFinish :=
            rest.foldl (fun best p => if p.finish < best then p.finish else best) first.finish
          let tieCount := (eligible.filter (·.finish = minFinish)).length
          let coverage :=
            if tieCount ≥ 2 then covHit coverage "select_finish_tag_tie" else coverage
          let skippedPaused := row.queuedPackets.any fun p =>
            row.pausedPriorities.contains p.pfcPriority && p.finish < minFinish
          if skippedPaused then covHit coverage "select_pfc_skips_lower_tag" else coverage
  | .complete =>
      let (crossed, exhausted) :=
        fluidAdvanceSummary row.rateBps row.weights row.before row.key.timeNs
      let coverage :=
        if (crossed ≥ 1 && !exhausted) || crossed ≥ 2 then
          covHit coverage "fluid_advance_piecewise"
        else coverage
      let coverage :=
        if exhausted then covHit coverage "fluid_advance_exhausted" else coverage
      if row.after.activePackets.all (· = 0) then
        covHit coverage "complete_drains_idle"
      else
        covHit coverage "complete_nonempty"

def traceSpec : TraceSpec :=
  { Row := Row
    State := ReplayState
    init := {}
    step := stepRow }

def observeCoverage (coverage : CoverageState) (_ : ReplayState) (row : Row) : CoverageState :=
  recordCover coverage row

def replayCanonicalRowsWithCoverage (start : ReplayState) (rows : List Row)
    (coverage : CoverageState) :
    Except (String × CoverageState) (ReplayState × CoverageState) :=
  TraceSpec.replayWithObserverM traceSpec observeCoverage start rows coverage

theorem replayCanonicalRowsWithCoverage_sound {start : ReplayState} {rows : List Row}
    {coverage : CoverageState} {state : ReplayState} {coverage' : CoverageState} :
    replayCanonicalRowsWithCoverage start rows coverage = .ok (state, coverage') →
      TraceSpec.Replay traceSpec start rows state := by
  intro h
  exact TraceSpec.replayWithObserverM_sound traceSpec observeCoverage h

theorem replayCanonicalRowsWithCoverage_agrees (start : ReplayState) (rows : List Row)
    (coverage : CoverageState) :
    Except.mapError Prod.fst
        ((replayCanonicalRowsWithCoverage start rows coverage).map Prod.fst) =
      TraceSpec.replayM traceSpec start rows :=
  TraceSpec.replayWithObserverM_agrees traceSpec observeCoverage start rows coverage

def startState (rows : List Row) (pfc : Option (List PfcLog.Row)) : Except String ReplayState := do
  let initial := rows.filter (·.kind = .initial)
  let monitors ← rows.foldlM
    (fun (monitors : Std.HashMap (Nat × Nat) Bool) row => do
      let id := (row.nodeId, row.queueId)
      require row.srcLine (monitors.getD id row.pfcMonitor = row.pfcMonitor)
        s!"WFQ config discontinuity for {queueLabel row}"
      pure (monitors.insert id row.pfcMonitor))
    {}
  let controls ← match pfc with
    | none => do
        match rows.find? (·.pfcMonitor) with
        | some row =>
            throw s!"line {row.srcLine}: {queueLabel row} has a PFC monitor: pass the run's PFC certificate"
        | none => pure []
    | some pfcRows => do
        PfcLog.checkRows pfcRows
        let sorted ← PfcLog.canonicalize pfcRows
        pure (sorted.filter (·.kind = .control))
  let replay ← initial.foldlM checkInitial {}
  pure { monitors, replay, controls }

def endTime (events : List Row) (pfc : Option (List PfcLog.Row)) : Nat :=
  (pfc.getD []).foldl (fun t row => max t row.key.timeNs)
    ((events.getLast?.map (·.key.timeNs)).getD 0)

def checkDeadlines (state : ReplayState) (cut : Nat) : Except String Unit := do
  for (_, queue) in state.replay.queues do
    if let some deadline := queue.deadline then
      if deadline ≤ cut then throw s!"WFQ missing departure at {deadline} ns"

/-- Replays `rows`, joining every queue with a PFC monitor to `pfc`, the run's PFC certificate. -/
def checkRowsWithCoverage (rows : List Row) (pfc : Option (List PfcLog.Row) := none) :
    CheckOutcome :=
  match canonicalize (rows.filter (·.kind != .initial)) with
  | .error error => .error (error, {})
  | .ok events =>
      match startState rows pfc with
      | .error error => .error (error, {})
      | .ok start =>
          match replayCanonicalRowsWithCoverage start events {} with
          | .error error => .error error
          | .ok (state, coverage) =>
              match checkDeadlines state (endTime events pfc) with
              | .error error => .error (error, coverage)
              | .ok _ => .ok coverage

theorem checkRowsWithCoverage_sound {rows : List Row} {pfc : Option (List PfcLog.Row)}
    {coverage : CoverageState} :
    checkRowsWithCoverage rows pfc = .ok coverage →
      ∃ events start state,
        canonicalize (rows.filter (·.kind != .initial)) = .ok events ∧
        startState rows pfc = .ok start ∧
        TraceSpec.Replay traceSpec start events state ∧
        checkDeadlines state (endTime events pfc) = .ok () := by
  intro h
  unfold checkRowsWithCoverage at h
  cases hcanon : canonicalize (rows.filter (·.kind != .initial)) with
  | error error => simp [hcanon] at h
  | ok events =>
      simp [hcanon] at h
      cases hstart : startState rows pfc with
      | error error => simp [hstart] at h
      | ok start =>
          simp [hstart] at h
          cases hrun : replayCanonicalRowsWithCoverage start events {} with
          | error error => simp [hrun] at h
          | ok pair =>
              rcases pair with ⟨state, coverage'⟩
              simp [hrun] at h
              cases hdead : checkDeadlines state (endTime events pfc) with
              | error error => simp [hdead] at h
              | ok _ =>
                  exact ⟨events, start, state, rfl, rfl,
                    replayCanonicalRowsWithCoverage_sound hrun, hdead⟩

def checkRows (rows : List Row) (pfc : Option (List PfcLog.Row)) : Except String Unit :=
  match checkRowsWithCoverage rows pfc with
  | .ok _ => pure ()
  | .error (error, _) => throw error

def parseCsv (content : String) : Except String (List Row) :=
  parseCsvRows content
    ["time_ns", "event_phase", "event_origin_node", "event_origin_sequence", "kind", "node_id",
     "queue_id", "rate_bps", "weights", "pfc_monitor", "payload", "flow_id", "size_bytes",
     "pfc_priority", "virtual_start", "finish_tag", "before_virtual_time",
     "before_last_updated_ns", "before_finish_tags", "before_active_packets",
     "queued_packets", "paused_priorities", "after_virtual_time", "after_last_updated_ns",
     "after_finish_tags", "after_active_packets"]
    parseRow

end WfqLog

end LeanGuard.Days.MechanismEventLog
