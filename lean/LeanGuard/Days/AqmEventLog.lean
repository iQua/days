import DaysExecutor.Event
import LeanGuard.Days.Semantics
import LeanGuard.Shared.Check
import LeanGuard.Shared.Coverage
import LeanGuard.Shared.Csv
import LeanGuard.Shared.TraceSpec

namespace LeanGuard.Days.AqmEventLog

open LeanGuard.Shared
open LeanGuard.Days.Semantics

/-- The low queue refuses the data on a trim. The high FIFO's capacity is outside this trace. -/
inductive TraceAction
  | enqueue | mark | drop | trim
  deriving DecidableEq, Repr

def TraceAction.ramp : TraceAction → Aqm.Action
  | .enqueue => .enqueue
  | .mark => .mark
  | .drop | .trim => .drop

structure Row where
  timeNs : Nat
  eventPhase : Nat
  originNode : Nat
  originSeq : Nat
  nodeId : Nat
  queueId : Nat
  payloadId : Nat
  packetKind : String
  queuedBytesBefore : Nat
  packetSizeBytes : Nat
  ecnBefore : Bool
  ecnAfter : Bool
  seed : Nat
  capacityBytes : Nat
  kminBytes : Nat
  kmaxBytes : Nat
  pmaxNumerator : Nat
  pmaxDenominator : Nat
  action : TraceAction
  srcLine : Nat
deriving DecidableEq, Repr

def key (row : Row) : DaysExecutor.EventKey :=
  { timeNs := row.timeNs
    phase := row.eventPhase
    originNode := row.originNode
    originSeq := row.originSeq }

def parseBit (value : String) : Except String Bool :=
  match value with
  | "0" => pure false
  | "1" => pure true
  | other => throw s!"invalid bit: '{other}'"

/-- The executor's packet kinds (`aqm_trace.rs`), and whether each is a data packet, the only
kind Days marks. -/
def dataKind : String → Except String Bool
  | "data" | "tcp_data" | "roce_data" | "swift_data" | "hpcc_data" | "falcon_data" => pure true
  | "roce_trimmed"
  | "feedback" | "tcp_ack" | "pfc" | "roce_ack" | "roce_nack"
  | "roce_selective_ack" | "roce_selective_nack"
  | "roce_pacing_timer" | "hpcc_ack" | "hpcc_nack" | "hpcc_pacing_timer"
  | "stage_notify" | "swift_ack" | "swift_nack"
  | "swift_resource_nack" | "swift_pacing_timer" | "swift_drain_timer"
  | "roce_nscc_ack" | "tcp_sack_ack" | "falcon_ack" | "falcon_eack" | "falcon_nack"
  | "falcon_pacing_timer" | "falcon_ack_timer" | "tcp_pacing_timer" => pure false
  | other => throw s!"invalid packet kind: '{other}'"

def parsePacketKind (value : String) : Except String String := do
  let _ ← dataKind value
  pure value

def Row.isData (row : Row) : Bool :=
  match dataKind row.packetKind with
  | .ok isData => isData
  | .error _ => false

def parseAction : String → Except String TraceAction
  | "enqueue" => pure .enqueue
  | "mark" => pure .mark
  | "drop" => pure .drop
  | "trim" => pure .trim
  | other => throw s!"invalid AQM action: '{other}'"

def parseRow (lineNo : Nat) (idx : Std.HashMap String Nat) (fields : Array String) :
    Except String Row := do
  let result : Except String Row := do
    pure
      { timeNs := ← parseNat (← getField idx fields "time_ns")
        eventPhase := ← parseNat (← getField idx fields "event_phase")
        originNode := ← parseNat (← getField idx fields "event_origin_node")
        originSeq := ← parseNat (← getField idx fields "event_origin_sequence")
        nodeId := ← parseNat (← getField idx fields "node_id")
        queueId := ← parseNat (← getField idx fields "queue_id")
        payloadId := ← parseNat (← getField idx fields "payload_id")
        packetKind := ← parsePacketKind (← getField idx fields "packet_kind")
        queuedBytesBefore := ← parseNat (← getField idx fields "queued_bytes_before")
        packetSizeBytes := ← parseNat (← getField idx fields "packet_size_bytes")
        ecnBefore := ← parseBit (← getField idx fields "ecn_before")
        ecnAfter := ← parseBit (← getField idx fields "ecn_after")
        seed := ← parseNat (← getField idx fields "seed")
        capacityBytes := ← parseNat (← getField idx fields "capacity_bytes")
        kminBytes := ← parseNat (← getField idx fields "kmin_bytes")
        kmaxBytes := ← parseNat (← getField idx fields "kmax_bytes")
        pmaxNumerator := ← parseNat (← getField idx fields "pmax_numerator")
        pmaxDenominator := ← parseNat (← getField idx fields "pmax_denominator")
        action := ← parseAction (← getField idx fields "action")
        srcLine := lineNo }
  match result with
  | .ok row => pure row
  | .error error => throw s!"line {lineNo}: {error}"

def parseCsv (content : String) : Except String (List Row) :=
  parseCsvRows content
    ["time_ns", "event_phase", "event_origin_node", "event_origin_sequence", "node_id",
     "queue_id", "payload_id", "packet_kind", "queued_bytes_before", "packet_size_bytes",
     "ecn_before", "ecn_after", "seed", "capacity_bytes", "kmin_bytes", "kmax_bytes",
     "pmax_numerator", "pmax_denominator", "action"]
    parseRow

def expectedEcnAfter (before : Bool) : TraceAction → Bool
  | .mark => true
  | .enqueue | .drop | .trim => before

def Row.config (row : Row) : Aqm.RampConfig :=
  { capacityBytes := row.capacityBytes
    kminBytes := row.kminBytes
    kmaxBytes := row.kmaxBytes
    pmaxNumerator := row.pmaxNumerator
    pmaxDenominator := row.pmaxDenominator }

/-- The decision a row's inputs determine. A parameter of the checks below, so the differential
reference (`Days/Test/AqmReference.lean`) can supply its own, independently written. -/
abbrev Decision := Row → Aqm.Action

/-- At service the queue depth excludes the packet that just left. The packet's
actual size is still checked against capacity and matched across hops. -/
def Row.addedBytes (row : Row) : Nat :=
  if row.eventPhase == 2 then 0 else row.packetSizeBytes

/-- The shipped decision: the executor's rule (`Aqm.rampDecision`) on the row's config, its
packet's kind (Days marks only data packets) and the draw it recomputes from the seed, the
queue and the payload. -/
def decision : Decision := fun row =>
  Aqm.rampDecision row.config row.isData row.queuedBytesBefore row.addedBytes
    (Aqm.draw (Aqm.queueKey row.seed row.nodeId row.queueId) row.payloadId)

def checkRow (decide : Decision) (row : Row) : Except String Unit := do
  require row.srcLine (row.eventPhase == 0 || row.eventPhase == 2)
    "AQM certificate must have arrival phase 0 or service phase 2"
  if row.eventPhase == 2 then
    require row.srcLine (row.originNode == row.nodeId) "service must originate at its own switch"
    require row.srcLine (row.action.ramp != .drop) "drops and trims occur at arrival"
    require row.srcLine (row.queuedBytesBefore + row.packetSizeBytes ≤ row.capacityBytes)
      "service removes a packet from an overfull queue"
  require row.srcLine (row.packetKind != "roce_trimmed") "a trimmed header bypasses the ECN ramp"
  require row.srcLine (row.action != .trim || row.packetKind == "roce_data")
    "only RoCE data can be trimmed"
  require row.srcLine (row.packetSizeBytes > 0) "packet size must be positive"
  require row.srcLine
    (row.queuedBytesBefore ≤ Aqm.maxQueueBytes && row.packetSizeBytes ≤ Aqm.maxQueueBytes)
    "AQM byte operands exceed the u64 representation domain"
  require row.srcLine
    (row.seed ≤ Aqm.maxQueueBytes && row.nodeId ≤ Aqm.maxQueueBytes &&
      row.queueId ≤ Aqm.maxQueueBytes && row.payloadId ≤ Aqm.maxQueueBytes)
    "AQM draw inputs exceed the u64 representation domain"
  require row.srcLine row.config.wellFormed "ECN ramp configuration is not well formed"
  require row.srcLine
    (row.ecnAfter = expectedEcnAfter row.ecnBefore row.action)
    "ECN mark transition mismatch"
  require row.srcLine (row.action.ramp = decide row)
    s!"ECN ramp decision mismatch ({row.packetKind} packet)"

def canonicalize (rows : List Row) : Except String (List Row) := do
  let sorted := rows.toArray.qsort (fun a b => decide (key a < key b)) |>.toList
  let rec check : List Row → Except String Unit
    | [] | [_] => pure ()
    | first :: second :: rest => do
        require second.srcLine (key first < key second) "duplicate canonical event key"
        check (second :: rest)
  check sorted
  pure sorted

def sameConfig (first second : Row) : Bool :=
  first.config = second.config

def kindChangeMessage (row : Row) (firstKind : String) (firstLine : Nat) : String :=
  s!"packet kind of payload {row.payloadId} changes between its rows: {firstKind} at line {firstLine}, {row.packetKind} here"

structure ReplayState where
  lastKey : Option DaysExecutor.EventKey := none
  seed : Option Nat := none
  lastQueue : Std.HashMap (Nat × Nat) Row := ∅
  seenPayloads : Std.HashMap Nat (Nat × Row) := ∅
deriving Repr

/-- Single-pass replay step: verifies key monotonicity, the row's ECN ramp decision, run-wide
seed and per-queue config continuity, and per-payload identity/size/drop/CE monotonicity. -/
def stepRow (state : ReplayState) (row : Row) : Except String ReplayState := do
  match state.lastKey with
  | none => pure ()
  | some previous =>
      require row.srcLine (decide (previous < key row)) "duplicate canonical event key"
  checkRow decision row
  let seed ←
    match state.seed with
    | none => pure (some row.seed)
    | some first =>
        require row.srcLine (row.seed = first) "the seed differs from the run's first row"
        pure (some first)
  -- A drop or trim on arrival says nothing about the configured mark point.
  let previous := state.lastQueue.get? (row.nodeId, row.queueId)
  match previous with
  | none => pure ()
  | some prior =>
      require row.srcLine (sameConfig prior row)
        s!"AQM config does not continue the prior config for queue (node_id={row.nodeId}, queue_id={row.queueId})"
      if prior.action.ramp != .drop && row.action.ramp != .drop then
        require row.srcLine (prior.eventPhase == row.eventPhase) "mark point changed on a queue"
  let lastQueue :=
    if row.action.ramp == .drop && previous.isSome then state.lastQueue
    else state.lastQueue.insert (row.nodeId, row.queueId) row
  let seenPayloads ←
    match state.seenPayloads.get? row.payloadId with
    | none => pure (state.seenPayloads.insert row.payloadId (row.srcLine, row))
    | some (first, prior) =>
        require row.srcLine (prior.packetKind == row.packetKind)
          (kindChangeMessage row prior.packetKind first)
        require row.srcLine (prior.packetSizeBytes == row.packetSizeBytes)
          "payload size changed between hops"
        require row.srcLine (prior.action != .trim) "trimmed header returned to the data queue"
        require row.srcLine (prior.action != .drop) "forwarded a dropped packet"
        require row.srcLine (!prior.ecnAfter || row.ecnBefore) "lost CE between hops"
        pure (state.seenPayloads.insert row.payloadId (first, row))
  pure { lastKey := some (key row), seed, lastQueue, seenPayloads }

/-- Observational semantic coverpoints for the Days ECN byte ramp (`Aqm.rampDecision`) and
multi-hop payload continuity. Purely observational; never alters replay state or verdicts. -/
def recordCover (coverage : CoverageState) (state : ReplayState) (row : Row) : CoverageState :=
  let coverage := covTick coverage
  if !row.config.wellFormed then
    coverage
  else
    let coverage :=
      if state.seenPayloads.contains row.payloadId then
        covHit coverage "multihop_payload"
      else
        coverage
    -- The same storage bit carries ECE on a DCTCP ACK. Only data can arrive with CE.
    let coverage := if row.ecnBefore && row.isData then covHit coverage "ce_already_set" else coverage
    let coverage := if row.action == .trim then covHit coverage "trim" else coverage
    let coverage := if row.eventPhase == 2 then covHit coverage "departure" else coverage
    let depth := row.queuedBytesBefore + row.addedBytes
    if !Aqm.queueByteSumRepresentable row.queuedBytesBefore row.packetSizeBytes then
      covHit coverage "byte_overflow_drop"
    else if row.capacityBytes < depth then
      covHit coverage "byte_cap_drop"
    else
      let coverage :=
        if depth = row.capacityBytes then covHit coverage "at_capacity_admit" else coverage
      if !row.isData then
        if depth < row.kminBytes then covHit coverage "non_data_below_kmin"
        else covHit coverage "non_data_at_or_above_kmin"
      else if depth < row.kminBytes then
        covHit coverage "below_kmin"
      else if row.kmaxBytes ≤ depth then
        let coverage := covHit coverage "at_or_above_kmax"
        if depth = row.kmaxBytes then covHit coverage "at_kmax_boundary" else coverage
      else
        let coverage :=
          if depth = row.kminBytes then covHit coverage "at_kmin_ramp_boundary" else coverage
        let u := Aqm.draw (Aqm.queueKey row.seed row.nodeId row.queueId) row.payloadId
        let span := row.pmaxDenominator * (row.kmaxBytes - row.kminBytes)
        if (u * span) / LeanGuard.Days.SplitMix.modulus <
            row.pmaxNumerator * (depth - row.kminBytes) then
          covHit coverage "inside_ramp_mark"
        else
          covHit coverage "inside_ramp_pass"

def traceSpec : TraceSpec :=
  { Row := Row
    State := ReplayState
    init := {}
    step := stepRow }

def observeCoverage (coverage : CoverageState) (state : ReplayState) (row : Row) : CoverageState :=
  recordCover coverage state row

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
    Except.mapError Prod.fst
        ((replayCanonicalRowsWithCoverage rows coverage).map Prod.fst) =
      TraceSpec.replayM traceSpec traceSpec.init rows :=
  TraceSpec.replayWithObserverM_agrees traceSpec observeCoverage traceSpec.init rows coverage

def checkRowsWithCoverage (rows : List Row) : CheckOutcome :=
  match canonicalize rows with
  | .error error => .error (error, {})
  | .ok sorted =>
      match replayCanonicalRowsWithCoverage sorted {} with
      | .error error => .error error
      | .ok (_, coverage) => .ok coverage

def checkRows (rows : List Row) : Except String Unit :=
  match canonicalize rows with
  | .error error => .error error
  | .ok sorted =>
      match TraceSpec.replayM traceSpec traceSpec.init sorted with
      | .error error => .error error
      | .ok _ => .ok ()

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

theorem checkRowsWithCoverage_agrees (rows : List Row) :
    Except.mapError Prod.fst ((checkRowsWithCoverage rows).map (fun _ => ())) =
      checkRows rows := by
  unfold checkRowsWithCoverage checkRows
  cases hcanon : canonicalize rows with
  | error error => rfl
  | ok sorted =>
      have hagrees := replayCanonicalRowsWithCoverage_agrees sorted {}
      cases hrun : replayCanonicalRowsWithCoverage sorted {} with
      | error err =>
          simp [hrun, Except.map, Except.mapError] at hagrees ⊢
          simp [← hagrees]
      | ok pair =>
          simp [hrun, Except.map, Except.mapError] at hagrees ⊢
          simp [← hagrees]

end LeanGuard.Days.AqmEventLog
