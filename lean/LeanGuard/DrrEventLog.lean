import Std

import LeanGuard.Shared.Check
import LeanGuard.Shared.Csv
import LeanGuard.Shared.Key
import LeanGuard.Shared.Coverage
import LeanGuard.Shared.TraceSpec
import LeanGuard.Drr.Semantics

namespace LeanGuard.DrrEventLog

open LeanGuard.Shared
open LeanGuard.Drr.Semantics

/-- 1:1 with a single row in `drr_events.csv` emitted by Days under `--features lean`. -/
structure Row where
  timeNs : Nat
  eventId : Nat
  kind : Kind
  schedulerId : Nat
  classCount : Nat
  batchId : Option Nat
  packetId : Nat
  flowId : Nat
  classId : Nat
  sizeBytes : Nat
  quantumBytes : Nat
  deficitBytes : Nat
  rateBps : Nat
  currentQueue : Nat
  scanSteps : Nat
  departureTimeNs : Option Nat
  srcLine : Nat
deriving DecidableEq, Repr

def key (r : Row) : Nat × Nat :=
  (r.timeNs, r.eventId)

def parseKind (s : String) : Except String Kind :=
  match s with
  | "enqueue" => pure Kind.enqueue
  | "schedule" => pure Kind.schedule
  | other => throw s!"invalid kind: {other}"

def parseRow (lineNo : Nat) (idx : Std.HashMap String Nat) (fields : Array String) :
    Except String Row := do
  let res : Except String Row := do
    let timeNs ← parseNat (← getField idx fields "time_ns")
    let eventId ← parseNat (← getField idx fields "event_id")
    let kind ← parseKind (← getField idx fields "kind")
    let schedulerId ← parseNat (← getField idx fields "scheduler_id")
    let classCount ← parseNat (← getField idx fields "class_count")
    let batchId ← parseOpt parseNat (← getField idx fields "batch_id")
    let packetId ← parseNat (← getField idx fields "packet_id")
    let flowId ← parseNat (← getField idx fields "flow_id")
    let classId ← parseNat (← getField idx fields "class_id")
    let sizeBytes ← parseNat (← getField idx fields "size_bytes")
    let quantumBytes ← parseNat (← getField idx fields "quantum_bytes")
    let deficitBytes ← parseNat (← getField idx fields "deficit_bytes")
    let rateBps ← parseNat (← getField idx fields "rate_bps")
    let currentQueue ← parseNat (← getField idx fields "current_queue")
    let scanSteps ← parseNat (← getField idx fields "scan_steps")
    let departureTimeNs ← parseOpt parseNat (← getField idx fields "departure_time_ns")
    pure
      { timeNs
        eventId
        kind
        schedulerId
        classCount
        batchId
        packetId
        flowId
        classId
        sizeBytes
        quantumBytes
        deficitBytes
        rateBps
        currentQueue
        scanSteps
        departureTimeNs
        srcLine := lineNo }
  match res with
  | .ok r => pure r
  | .error e => throw s!"line {lineNo}: {e}"

def parseCsv (content : String) : Except String (List Row) :=
  parseCsvRows content
    ["time_ns", "event_id", "kind", "scheduler_id", "class_count", "batch_id", "packet_id",
     "flow_id", "class_id", "size_bytes", "quantum_bytes", "deficit_bytes", "rate_bps",
     "current_queue", "scan_steps", "departure_time_ns"]
    parseRow

def toEvent (r : Row) : Event :=
  { timeNs := r.timeNs
    eventId := r.eventId
    kind := r.kind
    schedulerId := r.schedulerId
    classCount := r.classCount
    batchId := r.batchId
    packetId := r.packetId
    flowId := r.flowId
    classId := r.classId
    sizeBytes := r.sizeBytes
    quantumBytes := r.quantumBytes
    deficitBytes := r.deficitBytes
    rateBps := r.rateBps
    currentQueue := r.currentQueue
    scanSteps := r.scanSteps
    departureTimeNs := r.departureTimeNs }

def listAny (xs : List Nat) (p : Nat → Bool) : Bool :=
  match xs with
  | [] => false
  | x :: rest => if p x then true else listAny rest p

def recordCover (cov : CoverageState) (g : Global) (r : Row) : CoverageState :=
  let cov :=
    if r.classCount >= 2 then
      covHit cov "class_count_ge_2"
    else
      cov
  match r.kind with
  | Kind.enqueue => cov
  | Kind.schedule =>
      let cov :=
        if r.scanSteps > 0 then
          covHit cov "scanSteps_gt_0"
        else
          cov
      let st := g.schedulers.getD r.schedulerId {}
      let classCount := r.classCount
      let cov :=
        if r.scanSteps > 0 && classCount > 0 &&
            (st.currentQueue + r.scanSteps >= classCount) then
          covHit cov "wraparound_updates_deficits"
        else
          cov
      let cov :=
        if r.scanSteps > 0 && classCount > 0 &&
            (st.currentQueue + r.scanSteps >= classCount) then
          let needsReset := listAny (classIds classCount)
            (fun cid => queueEmpty st cid && getDeficit st cid > 0)
          if needsReset then
            covHit cov "deficit_reset_on_empty"
          else
            cov
        else
          cov
      let cov :=
        if r.deficitBytes = 0 then
          covHit cov "size_eq_deficit"
        else
          covHit cov "size_lt_deficit"
      cov

structure ReplayState where
  g : Global := {}
  lastKey : Option (Nat × Nat) := none
deriving Repr

def stepRow (s : ReplayState) (r : Row) : Except String ReplayState := do
  match s.lastKey with
  | none => pure ()
  | some pk => require r.srcLine (keyLt pk (key r)) "global key went backwards"
  let g' ← step r.srcLine s.g (toEvent r)
  pure { g := g', lastKey := some (key r) }

def traceSpec : TraceSpec :=
  { Row := Row
    State := ReplayState
    init := {}
    step := stepRow }

def observeCoverage (cov : CoverageState) (s : ReplayState) (r : Row) : CoverageState :=
  recordCover (covTick cov) s.g r

def replayCanonicalRowsWithCoverage (rows : List Row) (cov : CoverageState) :
    Except (String × CoverageState) (ReplayState × CoverageState) :=
  TraceSpec.replayWithObserverM traceSpec observeCoverage traceSpec.init rows cov

theorem replayCanonicalRowsWithCoverage_sound {rows : List Row} {cov : CoverageState}
    {s : ReplayState} {cov' : CoverageState} :
    replayCanonicalRowsWithCoverage rows cov = .ok (s, cov') →
      TraceSpec.Replay traceSpec traceSpec.init rows s := by
  intro h
  exact TraceSpec.replayWithObserverM_sound traceSpec observeCoverage h

theorem replayCanonicalRows_preserves
    {Inv : ReplayState → Prop}
    (hstep : ∀ {s r s'}, Inv s → traceSpec.step s r = .ok s' → Inv s')
    {rows : List Row} {s : ReplayState} :
    TraceSpec.replayM traceSpec traceSpec.init rows = .ok s →
      Inv traceSpec.init → Inv s := by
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
      ∃ rowsSorted s,
        canonicalizeRows rows key (fun r => r.srcLine) = .ok rowsSorted ∧
        TraceSpec.Replay traceSpec traceSpec.init rowsSorted s := by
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
          rcases pair with ⟨s, cov'⟩
          simp [hrun] at h
          exact
            ⟨ rowsSorted
            , s
            , by simp
            , replayCanonicalRowsWithCoverage_sound hrun ⟩

def checkRows (rows : List Row) : Except String Unit := do
  match checkRowsWithCoverage rows with
  | .ok _ => pure ()
  | .error (e, _) => throw e

-- Class 1 needs two wraps. The first wrap already pays class 0.
#guard
  let a : Row := ⟨0, 0, .enqueue, 1, 2, none, 0, 0, 0, 1000, 1500, 0, 8000000, 0, 0, none, 2⟩
  let b := { a with eventId := 1, classId := 1, packetId := 1, sizeBytes := 3000 }
  let serve := { b with
    eventId := 2, kind := .schedule, batchId := some 1
    currentQueue := 1, scanSteps := 5, departureTimeNs := some 3000000 }
  (checkRows [b, serve]).isOk && !(checkRows [a, b, serve]).isOk

end LeanGuard.DrrEventLog
