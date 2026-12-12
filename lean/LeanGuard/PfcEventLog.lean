import Std

import LeanGuard.Shared.Check
import LeanGuard.Shared.Csv
import LeanGuard.Shared.Key
import LeanGuard.Shared.Coverage
import LeanGuard.Shared.TraceSpec
import LeanGuard.Pfc.Semantics

namespace LeanGuard.PfcEventLog

open LeanGuard.Shared
open LeanGuard.Pfc.Semantics

/-- 1:1 with a single row in `pfc_events.csv` emitted by Days under `--features l2_pfc,lean`. -/
structure Row where
  timeNs : Nat
  eventId : Nat
  kind : Kind
  senderId : Nat
  receiverId : Nat
  priority : Nat
  pfcFrameId : Nat
  classEnable : Nat
  pauseQuanta : Nat
  queueOccupancyBytes : Option Nat
  xoffThresholdBytes : Option Nat
  xonThresholdBytes : Option Nat
  bufferCapacityBytes : Option Nat
  refreshIntervalNs : Option Nat
  drainIntervalNs : Option Nat
  srcLine : Nat
deriving DecidableEq, Repr

def key (r : Row) : Nat × Nat :=
  (r.timeNs, r.eventId)

def parseKind (s : String) : Except String Kind :=
  match s with
  | "pfc_sent" => pure Kind.pfcSent
  | "pfc_recv" => pure Kind.pfcRecv
  | other => throw s!"invalid kind: {other}"

def parseRow (lineNo : Nat) (idx : Std.HashMap String Nat) (fields : Array String) :
    Except String Row := do
  let res : Except String Row := do
    let timeNs ← parseNat (← getField idx fields "time_ns")
    let eventId ← parseNat (← getField idx fields "event_id")
    let kind ← parseKind (← getField idx fields "kind")
    let senderId ← parseNat (← getField idx fields "sender_id")
    let receiverId ← parseNat (← getField idx fields "receiver_id")
    let priority ← parseNat (← getField idx fields "priority")
    let pfcFrameId ← parseNat (← getField idx fields "pfc_frame_id")
    let classEnable ← parseNat (← getField idx fields "class_enable")
    let pauseQuanta ← parseNat (← getField idx fields "pause_quanta")
    let queueOccupancyBytes ← parseOpt parseNat (← getField idx fields "queue_occupancy_bytes")
    let xoffThresholdBytes ← parseOpt parseNat (← getField idx fields "xoff_threshold_bytes")
    let xonThresholdBytes ← parseOpt parseNat (← getField idx fields "xon_threshold_bytes")
    let bufferCapacityBytes ← parseOpt parseNat (← getField idx fields "buffer_capacity_bytes")
    let refreshIntervalNs ← parseOpt parseNat (← getField idx fields "refresh_interval_ns")
    let drainIntervalNs ← parseOpt parseNat (← getField idx fields "drain_interval_ns")
    pure
      { timeNs
        eventId
        kind
        senderId
        receiverId
        priority
        pfcFrameId
        classEnable
        pauseQuanta
        queueOccupancyBytes
        xoffThresholdBytes
        xonThresholdBytes
        bufferCapacityBytes
        refreshIntervalNs
        drainIntervalNs
        srcLine := lineNo }
  match res with
  | .ok r => pure r
  | .error e => throw s!"line {lineNo}: {e}"

def parseCsv (content : String) : Except String (List Row) :=
  parseCsvRows content
    ["time_ns", "event_id", "kind", "sender_id", "receiver_id", "priority", "pfc_frame_id",
     "class_enable", "pause_quanta", "queue_occupancy_bytes", "xoff_threshold_bytes",
     "xon_threshold_bytes", "buffer_capacity_bytes", "refresh_interval_ns",
     "drain_interval_ns"]
    parseRow

def toEvent (r : Row) : Event :=
  { timeNs := r.timeNs
    eventId := r.eventId
    kind := r.kind
    senderId := r.senderId
    receiverId := r.receiverId
    priority := r.priority
    pfcFrameId := r.pfcFrameId
    classEnable := r.classEnable
    pauseQuanta := r.pauseQuanta
    queueOccupancyBytes := r.queueOccupancyBytes
    xoffThresholdBytes := r.xoffThresholdBytes
    xonThresholdBytes := r.xonThresholdBytes
    bufferCapacityBytes := r.bufferCapacityBytes
    refreshIntervalNs := r.refreshIntervalNs
    drainIntervalNs := r.drainIntervalNs
    srcLine := r.srcLine }

def recordCover (cov : CoverageState) (g : Global) (r : Row) : CoverageState :=
  let cov :=
    match r.priority with
    | 0 => covHit cov "prio_0_seen"
    | 1 => covHit cov "prio_1_seen"
    | 2 => covHit cov "prio_2_seen"
    | 3 => covHit cov "prio_3_seen"
    | 4 => covHit cov "prio_4_seen"
    | 5 => covHit cov "prio_5_seen"
    | 6 => covHit cov "prio_6_seen"
    | 7 => covHit cov "prio_7_seen"
    | _ => cov
  let cov :=
    match r.kind with
    | Kind.pfcSent =>
        let timerDue := match g.priorities.get? (r.senderId, r.priority) with
          | some s =>
              -- A PAUSE below XOFF is unambiguously a refresh. Credit a
              -- threshold-level row only if a callback is still owed.
              s.active && r.pauseQuanta > 0 &&
                match advanceTimers r.srcLine s r.timeNs with
                | .ok timers =>
                    let due := timers.getD r.timeNs {}
                    if r.queueOccupancyBytes.getD 0 < s.xoff then due.belowXoff < due.possible
                    else due.sends < due.required
                | .error _ => false
          | none => false
        let cov :=
          if r.pauseQuanta = 0 then
            covHit cov "resume"
          else if timerDue then
            covHit cov "pause_refresh"
          else
            covHit cov "pause_assert"
        let cov :=
          match r.queueOccupancyBytes, r.xoffThresholdBytes with
          | some occ, some xoff =>
              if occ = xoff then
                covHit cov "occ_eq_xoff"
              else if occ > xoff then
                covHit cov "occ_gt_xoff"
              else
                cov
          | _, _ => cov
        match r.queueOccupancyBytes, r.xonThresholdBytes with
        | some occ, some xon =>
            if occ = xon then
              covHit cov "occ_eq_xon"
            else if occ < xon then
              covHit cov "occ_lt_xon"
            else
              cov
        | _, _ => cov
    | Kind.pfcRecv => cov
  cov

def traceSpec : TraceSpec :=
  { Row := Row
    State := Global
    init := {}
    step := fun g r => step r.srcLine g (toEvent r) }

def observeCoverage (cov : CoverageState) (g : Global) (r : Row) : CoverageState :=
  recordCover (covTick cov) g r

def initialState (quantumNs : Nat) : Global := { quantumNs }

def replayCanonicalRowsWithCoverage (rows : List Row) (cov : CoverageState) (quantumNs : Nat := 0) :
    Except (String × CoverageState) (Global × CoverageState) :=
  TraceSpec.replayWithObserverM traceSpec observeCoverage (initialState quantumNs) rows cov

theorem replayCanonicalRowsWithCoverage_sound {quantumNs : Nat} {rows : List Row} {cov : CoverageState}
    {g : Global} {cov' : CoverageState} :
    replayCanonicalRowsWithCoverage rows cov quantumNs = .ok (g, cov') →
      TraceSpec.Replay traceSpec (initialState quantumNs) rows g := by
  intro h
  exact TraceSpec.replayWithObserverM_sound traceSpec observeCoverage h

theorem replayCanonicalRows_preserves {quantumNs : Nat}
    {Inv : Global → Prop}
    (hstep : ∀ {g r g'}, Inv g → traceSpec.step g r = .ok g' → Inv g')
    {rows : List Row} {g : Global} :
    TraceSpec.replayM traceSpec (initialState quantumNs) rows = .ok g →
      Inv (initialState quantumNs) → Inv g := by
  intro h hs
  exact TraceSpec.replayM_preserves traceSpec hstep h hs

def checkLastTimers (g : Global) (rows : List Row) : Except String Unit := do
  let some last := rows.getLast? | return
  for (_, state) in g.priorities do
    if state.active && !state.timers.isEmpty then
      discard <| advanceTimers last.srcLine state last.timeNs

def checkRowsWithCoverage (rows : List Row) (quantumNs : Nat := 0) : CheckOutcome :=
  match canonicalizeRows rows key (fun r => r.srcLine) with
  | .error e => .error (e, {})
  | .ok rowsSorted =>
      match replayCanonicalRowsWithCoverage rowsSorted {} quantumNs with
      | .error err => .error err
      | .ok (g, cov) =>
          match checkLastTimers g rowsSorted with
          | .error e => .error (e, cov)
          | .ok _ => .ok cov

theorem checkRowsWithCoverage_sound {quantumNs : Nat} {rows : List Row} {cov : CoverageState} :
    checkRowsWithCoverage rows quantumNs = .ok cov →
      ∃ rowsSorted g,
        canonicalizeRows rows key (fun r => r.srcLine) = .ok rowsSorted ∧
        TraceSpec.Replay traceSpec (initialState quantumNs) rowsSorted g ∧
        checkLastTimers g rowsSorted = .ok () := by
  intro h
  unfold checkRowsWithCoverage at h
  cases hcanon : canonicalizeRows rows key (fun r => r.srcLine) with
  | error e =>
      simp [hcanon] at h
  | ok rowsSorted =>
      simp [hcanon] at h
      cases hrun : replayCanonicalRowsWithCoverage rowsSorted {} quantumNs with
      | error err =>
          simp [hrun] at h
      | ok pair =>
          rcases pair with ⟨g, cov'⟩
          cases htimers : checkLastTimers g rowsSorted with
          | error e => simp [hrun, htimers] at h
          | ok _ =>
              exact ⟨rowsSorted, g, by simp, replayCanonicalRowsWithCoverage_sound hrun, htimers⟩

def checkRows (rows : List Row) : Except String Unit := do
  match checkRowsWithCoverage rows with
  | .ok _ => pure ()
  | .error (e, _) => throw e

-- Reasserting at XOFF does not postpone an existing timer. A drain can empty
-- the queue without clearing the pause before that timer fires.
#guard
  let send := fun (t id occ : Nat) =>
    (⟨t, id, .pfcSent, 1, 2, 0, id, 1, 100, some occ, some 1000, some 500, some 5000,
      some 100, some 300, id + 2⟩ : Row)
  let start := send 0 0 1000
  let due := send 100 2 750
  (checkRows [start, send 2 1 1000, due, send 200 3 0]).isOk &&
    !(checkRows [start, send 99 1 750]).isOk &&
    !(checkRows [start, { send 101 1 1000 with priority := 1, classEnable := 2 }]).isOk &&
    !(checkRows [start, due, send 101 3 750]).isOk &&
    !(checkRows [start, { due with refreshIntervalNs := some 50 }]).isOk

-- RESUME does not cancel the first callback. It fires only if paused again.
#guard
  let a : Row := ⟨0, 0, .pfcSent, 1, 2, 0, 0, 1, 100, some 1000, some 1000,
    some 500, some 5000, some 100, none, 2⟩
  let resume := { a with
    timeNs := 10, eventId := 1, pfcFrameId := 1, pauseQuanta := 0, queueOccupancyBytes := some 500 }
  let restart := { a with timeNs := 20, eventId := 2, pfcFrameId := 2 }
  let old := { a with timeNs := 100, eventId := 3, pfcFrameId := 3, queueOccupancyBytes := some 750 }
  let fresh := { old with timeNs := 120, eventId := 4, pfcFrameId := 4 }
  let tied := { restart with timeNs := 100 }
  let later := { fresh with timeNs := 200 }
  (checkRows [a, resume, restart, old, fresh]).isOk && !(checkRows [a, resume, old]).isOk &&
    (checkRows [a, resume, tied, later]).isOk &&
    (checkRows [a, resume, tied, old, later, { later with eventId := 5, pfcFrameId := 5 }]).isOk &&
    !(checkRows [a, resume, tied, old, { old with eventId := 4, pfcFrameId := 4 }]).isOk &&
    !(checkRows [{ a with refreshIntervalNs := none }, { old with refreshIntervalNs := none }]).isOk

-- A 100 ns timer on a 64 ns clock cannot fire until the second tick.
#guard
  let a : Row := ⟨0, 0, .pfcSent, 1, 2, 0, 0, 1, 100, some 1000, some 1000,
    some 500, some 5000, some 100, none, 2⟩
  let refresh := fun t => { a with
    timeNs := t, eventId := 1, pfcFrameId := 1, queueOccupancyBytes := some 750 }
  (checkRowsWithCoverage [a, refresh 128] 64).isOk &&
    !(checkRowsWithCoverage [a, refresh 64] 64).isOk &&
    !(checkRows [a, refresh 128]).isOk

end LeanGuard.PfcEventLog
