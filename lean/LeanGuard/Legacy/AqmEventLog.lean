import Std

import LeanGuard.Shared.Check
import LeanGuard.Shared.Csv
import LeanGuard.Shared.Key
import LeanGuard.Shared.Coverage
import LeanGuard.Shared.TraceSpec
import LeanGuard.Legacy.Aqm.Semantics

namespace LeanGuard.Legacy.AqmEventLog

open LeanGuard.Shared
open LeanGuard.Legacy.Aqm.Semantics

inductive Kind where
  | decision
  deriving DecidableEq, Repr

/-- 1:1 with a single row in `aqm_events.csv` emitted by Days under `--features lean`. -/
structure Row where
  timeNs : Nat
  eventId : Nat
  kind : Kind
  schedulerId : Nat
  queueId : Nat
  packetId : Nat
  flowId : Nat
  sizeBytes : Nat
  action : Action
  capacity : Nat
  capacityUnit : CapacityUnit
  queueLength : Nat
  byteLength : Nat
  ecnBefore : String
  ecnAfter : String
  strategy : Strategy
  ecnThresholdPpb : Option Nat
  redMinThresholdPpb : Option Nat
  redMaxThresholdPpb : Option Nat
  redMaxProbabilityPpb : Option Nat
  redAvgQueueLength : Option Nat
  redRandMaxPpb : Option Nat
  redRandMinPpb : Option Nat
  srcLine : Nat
  deriving DecidableEq, Repr

def key (r : Row) : Nat × Nat :=
  (r.timeNs, r.eventId)

def parseKind (s : String) : Except String Kind :=
  match s with
  | "decision" => pure Kind.decision
  | other => throw s!"invalid kind: {other}"

def parseAction (s : String) : Except String Action :=
  match s with
  | "enqueue" => pure Action.enqueue
  | "drop" => pure Action.drop
  | "mark_ecn" => pure Action.markEcn
  | other => throw s!"invalid action: {other}"

def parseStrategy (s : String) : Except String Strategy :=
  match s with
  | "tail_drop" => pure Strategy.tailDrop
  | "red" => pure Strategy.red
  | "red_ecn" => pure Strategy.redEcn
  | "ecn_threshold" => pure Strategy.ecnThreshold
  | other => throw s!"invalid drop_strategy: {other}"

def parseCapacityUnit (s : String) : Except String CapacityUnit :=
  match s with
  | "bytes" => pure CapacityUnit.bytes
  | "packets" => pure CapacityUnit.packets
  | other => throw s!"invalid capacity_unit: {other}"

def parseRow (lineNo : Nat) (idx : Std.HashMap String Nat) (fields : Array String) :
    Except String Row := do
  let res : Except String Row := do
    let timeNs ← parseNat (← getField idx fields "time_ns")
    let eventId ← parseNat (← getField idx fields "event_id")
    let kind ← parseKind (← getField idx fields "kind")
    let schedulerId ← parseNat (← getField idx fields "scheduler_id")
    let queueId ← parseNat (← getField idx fields "queue_id")
    let packetId ← parseNat (← getField idx fields "packet_id")
    let flowId ← parseNat (← getField idx fields "flow_id")
    let sizeBytes ← parseNat (← getField idx fields "size_bytes")
    let action ← parseAction (← getField idx fields "action")
    let capacity ← parseNat (← getField idx fields "capacity")
    let capacityUnit ← parseCapacityUnit (← getField idx fields "capacity_unit")
    let queueLength ← parseNat (← getField idx fields "queue_length")
    let byteLength ← parseNat (← getField idx fields "byte_length")
    let ecnBefore ← getField idx fields "ecn_before"
    let ecnAfter ← getField idx fields "ecn_after"
    let strategy ← parseStrategy (← getField idx fields "drop_strategy")
    let ecnThresholdPpb ← parseOpt parseNat (← getField idx fields "ecn_threshold_ppb")
    let redMinThresholdPpb ← parseOpt parseNat (← getField idx fields "red_min_threshold_ppb")
    let redMaxThresholdPpb ← parseOpt parseNat (← getField idx fields "red_max_threshold_ppb")
    let redMaxProbabilityPpb ← parseOpt parseNat (← getField idx fields "red_max_probability_ppb")
    let redAvgQueueLength ← parseOpt parseNat (← getField idx fields "red_avg_queue_length")
    let redRandMaxPpb ← parseOpt parseNat (← getField idx fields "red_rand_max_ppb")
    let redRandMinPpb ← parseOpt parseNat (← getField idx fields "red_rand_min_ppb")
    pure
      { timeNs
        eventId
        kind
        schedulerId
        queueId
        packetId
        flowId
        sizeBytes
        action
        capacity
        capacityUnit
        queueLength
        byteLength
        ecnBefore
        ecnAfter
        strategy
        ecnThresholdPpb
        redMinThresholdPpb
        redMaxThresholdPpb
        redMaxProbabilityPpb
        redAvgQueueLength
        redRandMaxPpb
        redRandMinPpb
        srcLine := lineNo }
  match res with
  | .ok r => pure r
  | .error e => throw s!"line {lineNo}: {e}"

def parseCsv (content : String) : Except String (List Row) :=
  parseCsvRows content
    ["time_ns", "event_id", "kind", "scheduler_id", "queue_id", "packet_id", "flow_id",
     "size_bytes", "action", "capacity", "capacity_unit", "queue_length", "byte_length",
     "ecn_before", "ecn_after", "drop_strategy", "ecn_threshold_ppb",
     "red_min_threshold_ppb", "red_max_threshold_ppb", "red_max_probability_ppb",
     "red_avg_queue_length", "red_rand_max_ppb", "red_rand_min_ppb"]
    parseRow

def toEvent (r : Row) : Event :=
  { timeNs := r.timeNs
    eventId := r.eventId
    schedulerId := r.schedulerId
    queueId := r.queueId
    packetId := r.packetId
    flowId := r.flowId
    sizeBytes := r.sizeBytes
    action := r.action
    capacity := r.capacity
    capacityUnit := r.capacityUnit
    queueLength := r.queueLength
    byteLength := r.byteLength
    ecnBefore := r.ecnBefore
    ecnAfter := r.ecnAfter
    strategy := r.strategy
    ecnThresholdPpb := r.ecnThresholdPpb
    redMinThresholdPpb := r.redMinThresholdPpb
    redMaxThresholdPpb := r.redMaxThresholdPpb
    redMaxProbabilityPpb := r.redMaxProbabilityPpb
    redAvgQueueLength := r.redAvgQueueLength
    redRandMaxPpb := r.redRandMaxPpb
    redRandMinPpb := r.redRandMinPpb }

def recordRedSignalCover (cov : CoverageState) (e : Event) : CoverageState :=
  match e.strategy with
  | Strategy.red =>
      if e.action = Action.drop then
        covHit cov "red_signal_drop"
      else
        cov
  | Strategy.redEcn =>
      if e.action = Action.markEcn && isEcnCapable e.ecnBefore && e.ecnAfter == "ce" then
        covHit cov "red_ecn_signal_mark"
      else if e.action = Action.drop && e.ecnBefore == "not_ect" then
        covHit cov "red_ecn_signal_drop_not_ect"
      else
        cov
  | _ => cov

def recordRedCover (cov : CoverageState) (g : Global) (e : Event) : CoverageState :=
  if e.capacity = 0 then cov
  else if queueOverflow e then
    if e.action = Action.drop then
      covHit cov "red_overflow_drop"
    else
      cov
  else
    match e.redMinThresholdPpb, e.redMaxThresholdPpb, e.redAvgQueueLength with
    | some minPpb, some maxPpb, some avg =>
        let minTh := redThresholdUnits minPpb e.capacity
        let maxTh := redThresholdUnits maxPpb e.capacity
        if !(minTh < maxTh) then
          cov
        else if avg >= maxTh then
          recordRedSignalCover (covHit cov "red_avg_over_max") e
        else if avg < minTh then
          covHit cov "red_avg_under_min"
        else
          let cov := covHit cov "red_avg_between"
          match e.redMaxProbabilityPpb, e.redRandMinPpb with
          | some maxProbPpb, some r =>
              let prevCount := g.redCounts.get? (queueKey e)
              let count := match prevCount with | some c => c + 1 | none => 0
              let pbPpb := redProbPpb e minPpb maxPpb maxProbPpb avg
              let paPpb := redPaPpb pbPpb count
              if r <= paPpb then
                recordRedSignalCover (covHit cov "red_probability_hit") e
              else
                covHit cov "red_probability_miss"
          | _, _ => cov
    | _, _, _ => cov

def recordCover (cov : CoverageState) (g : Global) (r : Row) : CoverageState :=
  let e := toEvent r
  match e.strategy with
  | Strategy.tailDrop =>
      let overflow := queueOverflow e
      if overflow then
        covHit cov "taildrop_overflow_drop"
      else
        covHit cov "taildrop_enqueue"
  | Strategy.ecnThreshold =>
      match e.ecnThresholdPpb with
      | none => cov
      | some t =>
          let overflow := queueOverflow e
          let thresh := exceedsThreshold e t
          let cov :=
            if overflow then
              covHit cov "ecn_threshold_drop_overflow"
            else if thresh then
              covHit cov "ecn_threshold_mark"
            else
              covHit cov "ecn_threshold_pass"
          if (!overflow) && thresh && e.action = Action.drop && e.ecnBefore == "not_ect" then
            covHit cov "mark_non_ecn_packet_drop"
          else
            cov
    | Strategy.red | Strategy.redEcn =>
        recordRedCover cov g e

def traceSpec : TraceSpec :=
  { Row := Row
    State := Global
    init := {}
    step := fun g r => step r.srcLine g (toEvent r) }

def observeCoverage (cov : CoverageState) (g : Global) (r : Row) : CoverageState :=
  recordCover (covTick cov) g r

def replayCanonicalRowsWithCoverage (rows : List Row) (cov : CoverageState) :
    Except (String × CoverageState) (Global × CoverageState) :=
  TraceSpec.replayWithObserverM traceSpec observeCoverage traceSpec.init rows cov

theorem replayCanonicalRowsWithCoverage_sound {rows : List Row} {cov : CoverageState}
    {g : Global} {cov' : CoverageState} :
    replayCanonicalRowsWithCoverage rows cov = .ok (g, cov') →
      TraceSpec.Replay traceSpec traceSpec.init rows g := by
  intro h
  exact TraceSpec.replayWithObserverM_sound traceSpec observeCoverage h

theorem replayCanonicalRows_preserves
    {Inv : Global → Prop}
    (hstep : ∀ {g r g'}, Inv g → traceSpec.step g r = .ok g' → Inv g')
    {rows : List Row} {g : Global} :
    TraceSpec.replayM traceSpec traceSpec.init rows = .ok g →
      Inv traceSpec.init → Inv g := by
  intro h hs
  exact TraceSpec.replayM_preserves traceSpec hstep h hs

def checkRowsWithCoverage (rows : List Row) : CheckOutcome :=
  match canonicalizeRows rows key (fun r => r.srcLine) with
  | .error e => .error (e, {})
  | .ok rowsSorted =>
      match replayCanonicalRowsWithCoverage rowsSorted {} with
      | .error err => .error err
      | .ok (_, cov) => .ok cov

theorem checkRowsWithCoverage_sound {rows : List Row} {cov : CoverageState} :
    checkRowsWithCoverage rows = .ok cov →
      ∃ rowsSorted g,
        canonicalizeRows rows key (fun r => r.srcLine) = .ok rowsSorted ∧
        TraceSpec.Replay traceSpec traceSpec.init rowsSorted g := by
  intro h
  unfold checkRowsWithCoverage at h
  cases hcanon : canonicalizeRows rows key (fun r => r.srcLine) with
  | error e =>
      simp [hcanon] at h
  | ok rowsSorted =>
      simp [hcanon] at h
      cases hrun : replayCanonicalRowsWithCoverage rowsSorted {} with
      | error err =>
          simp [hrun] at h
      | ok pair =>
          rcases pair with ⟨g, cov'⟩
          simp [hrun] at h
          exact
            ⟨ rowsSorted
            , g
            , by simp
            , replayCanonicalRowsWithCoverage_sound hrun ⟩

def checkRows (rows : List Row) : Except String Unit := do
  match checkRowsWithCoverage rows with
  | .ok _ => pure ()
  | .error (e, _) => throw e

-- The DRR scheduler uses a single drop policy across its two classes.
#guard
  let a : Row := ⟨0, 0, .decision, 1, 0, 0, 0, 1000, .enqueue, 2, .packets, 0, 0,
    "not_ect", "not_ect", .tailDrop, none, none, none, none, none, none, none, 2⟩
  let b := { a with timeNs := 1000, eventId := 1, packetId := 1, srcLine := 3 }
  let c := { a with
    timeNs := 2000, eventId := 2, queueId := 1, flowId := 1,
    queueLength := 1, byteLength := 1000, srcLine := 4 }
  let full := { c with action := .drop, capacity := 1 }
  (checkRows [a, b, c]).isOk && (checkRows [a, b, { full with schedulerId := 2 }]).isOk &&
    !(checkRows [a, b, full]).isOk && !(checkRows [a, b, { full with queueId := 0 }]).isOk &&
    !(checkRows [a, b, { c with capacityUnit := .bytes, action := .drop }]).isOk &&
    !(checkRows [a, b, { c with strategy := .ecnThreshold, ecnThresholdPpb := some ppbDenom }]).isOk

-- RED overflow witnesses can omit policy fields before or after they become
-- known. Omissions cannot clear a previously supplied threshold or probability.
#guard
  [Strategy.red, Strategy.redEcn].all fun strategy =>
    let overflow : Row := ⟨0, 0, .decision, 0, 0, 0, 0, 1500, .drop, 1000, .bytes, 0, 0,
      "not_ect", "not_ect", strategy, none, none, none, none, none, none, none, 2⟩
    let admit := { overflow with
      timeNs := 1, eventId := 1, packetId := 1, sizeBytes := 100, action := .enqueue,
      redMinThresholdPpb := some 700000000, redMaxThresholdPpb := some 900000000,
      redMaxProbabilityPpb := some 800000000, redAvgQueueLength := some 0 }
    let later := { overflow with timeNs := 2, eventId := 2, packetId := 2 }
    let final := { later with timeNs := 3, eventId := 3, packetId := 3, queueId := 1 }
    let accepts := fun row => (checkRows [overflow, admit, later, row]).isOk
    (checkRows [overflow, admit]).isOk && (checkRows [admit, later]).isOk &&
      (checkRows [{ overflow with redMinThresholdPpb := some 700000000 }, admit, later]).isOk &&
      !(checkRows [{ overflow with redMinThresholdPpb := some 600000000 }, admit]).isOk &&
      accepts { final with redMaxProbabilityPpb := some 800000000 } &&
      !accepts { admit with eventId := 3, timeNs := 3, redMinThresholdPpb := none } &&
      !accepts { final with redMinThresholdPpb := some 600000000 } &&
      !accepts { final with redMaxThresholdPpb := some 950000000 } &&
      !accepts { final with redMaxProbabilityPpb := some 700000000 }

-- An overflow resets the RED count, but neither it nor an under-minimum
-- average resets the queue policy. Random draws and averages are observations.
#guard
  let a : Row := ⟨0, 0, .decision, 0, 0, 0, 0, 100, .enqueue, 1000, .packets, 0, 0,
    "not_ect", "not_ect", .red, none, some 200000000, some 800000000, some 100000000,
    some 0, none, none, 2⟩
  let overflow := { a with eventId := 1, action := .drop, queueLength := 1000 }
  let hit := { a with
    eventId := 2, action := .drop, redAvgQueueLength := some 500, redRandMinPpb := some 52000000 }
  let unlimited := { a with capacity := 0 }
  (checkRows [a, overflow, hit]).isOk && (checkRows [unlimited]).isOk &&
    !(checkRows [{ unlimited with redAvgQueueLength := some 1 }]).isOk &&
    !(checkRows [{ unlimited with redRandMinPpb := some 0 }]).isOk &&
    !(checkRows [a, { overflow with redMaxProbabilityPpb := some 200000000 }]).isOk

end LeanGuard.Legacy.AqmEventLog
