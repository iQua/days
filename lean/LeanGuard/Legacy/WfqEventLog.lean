import Std

import LeanGuard.Shared.Check
import LeanGuard.Shared.Csv
import LeanGuard.Shared.Key
import LeanGuard.Shared.Coverage
import LeanGuard.Shared.TraceSpec
import LeanGuard.Legacy.Wfq.Semantics

namespace LeanGuard.Legacy.WfqEventLog

open LeanGuard.Shared
open LeanGuard.Legacy.Wfq.Semantics

/-- 1:1 with a single row in `wfq_events.csv` emitted by Days under `--features lean`. -/
structure Row where
    timeNs : Nat
    eventId : Nat
    kind : Kind
    schedulerId : Nat
    packetId : Nat
    flowId : Nat
    classId : Nat
    sizeBytes : Nat
    weight : Nat
    rateBps : Nat
    vtimeNs : Nat
    finishTimeNs : Nat
    departureTimeNs : Option Nat
    srcLine : Nat
deriving DecidableEq, Repr

def key (r : Row) : Nat × Nat :=
    (r.timeNs, r.eventId)

def parseKind (s : String) : Except String Kind :=
    match s with
    | "enqueue" => pure Kind.enqueue
    | "schedule" => pure Kind.schedule
    | "depart" => pure Kind.depart
    | other => throw s!"invalid kind: {other}"

def parseRow (lineNo : Nat) (idx : Std.HashMap String Nat) (fields : Array String) :
    Except String Row := do
    let res : Except String Row := do
        let timeNs ← parseNat (← getField idx fields "time_ns")
        let eventId ← parseNat (← getField idx fields "event_id")
        let kind ← parseKind (← getField idx fields "kind")
        let schedulerId ← parseNat (← getField idx fields "scheduler_id")
        let packetId ← parseNat (← getField idx fields "packet_id")
        let flowId ← parseNat (← getField idx fields "flow_id")
        let classId ← parseNat (← getField idx fields "class_id")
        let sizeBytes ← parseNat (← getField idx fields "size_bytes")
        let weight ← parseNat (← getField idx fields "weight")
        let rateBps ← parseNat (← getField idx fields "rate_bps")
        let vtimeNs ← parseNat (← getField idx fields "vtime_ns")
        let finishTimeNs ← parseNat (← getField idx fields "finish_time_ns")
        let departureTimeNs ← parseOpt parseNat (← getField idx fields "departure_time_ns")
        pure
            { timeNs
              eventId
              kind
              schedulerId
              packetId
              flowId
              classId
              sizeBytes
              weight
              rateBps
              vtimeNs
              finishTimeNs
              departureTimeNs
              srcLine := lineNo }
    match res with
    | .ok r => pure r
    | .error e => throw s!"line {lineNo}: {e}"

def parseCsv (content : String) : Except String (List Row) :=
    parseCsvRows content
        ["time_ns", "event_id", "kind", "scheduler_id", "packet_id", "flow_id", "class_id",
         "size_bytes", "weight", "rate_bps", "vtime_ns", "finish_time_ns",
         "departure_time_ns"]
        parseRow

def toEvent (r : Row) : Event :=
    { timeNs := r.timeNs
      eventId := r.eventId
      kind := r.kind
      schedulerId := r.schedulerId
      packetId := r.packetId
      flowId := r.flowId
      classId := r.classId
      sizeBytes := r.sizeBytes
      weight := r.weight
      rateBps := r.rateBps
      vtimeNs := r.vtimeNs
      finishTimeNs := r.finishTimeNs
      departureTimeNs := r.departureTimeNs }

def recordCover (cov : CoverageState) (g : Global) (r : Row) : CoverageState :=
    let st := g.schedulers.getD r.schedulerId {}
    let cov := covSeen cov r.classId
    let cov :=
        if cov.seen.size >= 2 then
            covHit cov "class_count_ge_2"
        else
            cov
    let cov :=
        match r.kind with
        | Kind.enqueue =>
            if !hasActive st then
                covHit cov "enqueue_when_empty"
            else
                cov
        | Kind.schedule =>
            let queueList := st.queue.toList
            let cov :=
                match queueList with
                | [] => cov
                | _ => covHit cov "schedule_nonempty"
            let cov :=
                match queueList with
                | [] => cov
                | (_, first) :: rest =>
                    let rec minFinish (best : Nat) (xs : List ((Nat × Nat) × QueuedPacket)) : Nat :=
                        match xs with
                        | [] => best
                        | (_, q) :: xs' =>
                            let best' := if q.finishTimeNs < best then q.finishTimeNs else best
                            minFinish best' xs'
                    let minVal := minFinish first.finishTimeNs rest
                    let rec countMin (target : Nat) (count : Nat)
                        (xs : List ((Nat × Nat) × QueuedPacket)) : Nat :=
                        match xs with
                        | [] => count
                        | (_, q) :: xs' =>
                            let count' := if q.finishTimeNs = target then count + 1 else count
                            countMin target count' xs'
                    let count := countMin minVal 0 queueList
                    if count >= 2 then
                        covHit cov "finish_time_tie_observed"
                    else
                        cov
            cov
        | Kind.depart =>
            let count := st.flowCounts.get? r.classId |>.getD 0
            if count = 0 then
                cov
            else
                let flowCounts := st.flowCounts.insert r.classId (count - 1)
                let stTemp := { st with flowCounts := flowCounts }
                if !hasActive stTemp then
                    covHit cov "queue_becomes_empty_after_depart"
                else
                    cov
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

def initialState (quantumNs : Nat) : ReplayState := { g := { quantumNs } }

def replayCanonicalRowsWithCoverage (rows : List Row) (cov : CoverageState) (quantumNs : Nat := 0) :
    Except (String × CoverageState) (ReplayState × CoverageState) :=
  TraceSpec.replayWithObserverM traceSpec observeCoverage (initialState quantumNs) rows cov

theorem replayCanonicalRowsWithCoverage_sound {quantumNs : Nat} {rows : List Row} {cov : CoverageState}
    {s : ReplayState} {cov' : CoverageState} :
    replayCanonicalRowsWithCoverage rows cov quantumNs = .ok (s, cov') →
      TraceSpec.Replay traceSpec (initialState quantumNs) rows s := by
  intro h
  exact TraceSpec.replayWithObserverM_sound traceSpec observeCoverage h

theorem replayCanonicalRows_preserves {quantumNs : Nat}
    {Inv : ReplayState → Prop}
    (hstep : ∀ {s r s'}, Inv s → traceSpec.step s r = .ok s' → Inv s')
    {rows : List Row} {s : ReplayState} :
    TraceSpec.replayM traceSpec (initialState quantumNs) rows = .ok s →
      Inv (initialState quantumNs) → Inv s := by
  intro h hs
  exact TraceSpec.replayM_preserves traceSpec hstep h hs

def checkRowsWithCoverage (rows : List Row) (quantumNs : Nat := 0) : CheckOutcome :=
  match canonicalizeRows rows key (fun r => r.srcLine) with
  | .error e => .error (e, {})
  | .ok rowsSorted =>
      match replayCanonicalRowsWithCoverage rowsSorted {} quantumNs with
      | .error err => .error err
      | .ok (_, cov) => .ok cov

theorem checkRowsWithCoverage_sound {quantumNs : Nat} {rows : List Row} {cov : CoverageState} :
    checkRowsWithCoverage rows quantumNs = .ok cov →
      ∃ rowsSorted s,
        canonicalizeRows rows key (fun r => r.srcLine) = .ok rowsSorted ∧
        TraceSpec.Replay traceSpec (initialState quantumNs) rowsSorted s := by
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

-- Independent rounding of start and departure can straddle a nanosecond boundary.
#guard
  let a : Row := ⟨0, 0, .enqueue, 1, 0, 0, 0, 1, 1, 32000000000, 0, 0, none, 2⟩
  let valid := fun (r : Row) (dep : Nat) =>
    (checkRows [r, { r with kind := .schedule, eventId := 1, departureTimeNs := some dep }]).isOk
  let half := { a with rateBps := 16000000000, finishTimeNs := 1 }
  valid a 0 && valid a 1 && !(valid a 2) && valid half 1 && !(valid half 0)

-- Two consecutive quarter-nanosecond services cannot both finish at 0.
#guard
  let a : Row := ⟨0, 0, .enqueue, 1, 0, 0, 0, 1, 1, 32000000000, 0, 0, none, 2⟩
  let b := { a with eventId := 2, packetId := 1, finishTimeNs := 1 }
  let chain := fun dep =>
    (checkRows [a, { a with eventId := 1, kind := .schedule, departureTimeNs := some 0 }, b,
      { a with eventId := 3, kind := .depart, departureTimeNs := some 0 },
      { b with eventId := 4, kind := .schedule, departureTimeNs := some dep }]).isOk
  chain 1 && !(chain 0)

-- The legacy writer rounds to ns before rounding up to the configured grid.
#guard
  let a : Row := ⟨0, 0, .enqueue, 1, 0, 0, 0, 1024, 1, 100000000, 0, 81920, none, 2⟩
  let schedule := fun t => { a with eventId := 1, kind := .schedule, departureTimeNs := some t }
  (checkRowsWithCoverage [a, schedule 100000] 100000).isOk &&
    !(checkRowsWithCoverage [a, schedule 81920] 100000).isOk &&
    !(checkRows [a, schedule 100000]).isOk

private def service (r : Row) (dep : Nat) : List Row :=
  [r, { r with kind := .schedule, eventId := r.eventId + 1, departureTimeNs := some dep },
      { r with kind := .depart, eventId := r.eventId + 2, timeNs := dep, departureTimeNs := some dep }]

-- The writer's f64 service time is just below 7.5 ns. A positive start
-- that also logs as 0 can produce 8 ns.
#guard
  let a : Row := ⟨0, 0, .enqueue, 1, 0, 0, 0, 375, 2, 400000000000, 0, 4, none, 2⟩
  let valid := fun dep => (checkRows (service a dep)).isOk
  valid 7 && valid 8 && !(valid 6) && !(valid 9)

-- A 1 ns grid fixes the origin at zero. Without it the last f64 before
-- 0.5 ns logs as 0 but adding 1 ms rounds the sum to 1,000,001 ns.
#guard
  let b : Row := ⟨0, 0, .enqueue, 1, 0, 0, 0, 1000, 1, 8000000, 0, 1000000, none, 2⟩
  let valid := fun q dep => (checkRowsWithCoverage (service b dep) q).isOk
  let x := Float.ofBits ((0.5e-9 : Float).toBits - 1)
  LegacyClock.toNs x == 0 && LegacyClock.toNs (x + 1000.0 * 8.0 / 8000000.0) == 1000001 &&
    valid 0 1000000 && valid 0 1000001 && !(valid 0 999999) && !(valid 0 1000002) &&
    valid 1 1000000 && !(valid 1 999999) && !(valid 1 1000001)

-- On a grid the start is known. Rounding the absolute f64 sum gives
-- 768 ns, whereas rounding the duration first would yield 832 ns.
#guard
  let a : Row := ⟨256, 0, .enqueue, 1, 0, 0, 0, 1025, 1, 16000000000, 0, 513, none, 2⟩
  let valid := fun dep => (checkRowsWithCoverage (service a dep) 64).isOk
  valid 768 && !(valid 832)

-- Draining the queue allows an idle gap but cannot erase busy_until.
-- Two 125.375 ns services finish no earlier than 250.75 ns.
#guard
  let a : Row := ⟨0, 0, .enqueue, 1, 0, 0, 0, 1003, 1, 64000000000, 0, 125, none, 2⟩
  let valid := fun start dep =>
    (checkRows (service a 125 ++ service { a with timeNs := start, eventId := 3, packetId := 1 } dep)).isOk
  valid 125 251 && !(valid 125 250) && !(valid 125 249) && valid 200 325

-- Frozen traces with a half-ns first finish followed by a whole-ns
-- serialization. Rust adds the latter to the unrounded first departure.
private def backloggedPair (a b : Row) (first last : Nat) : Bool :=
  let valid := fun dep =>
    (checkRows [a, { a with eventId := 1, kind := .schedule, departureTimeNs := some first }, b,
      { a with eventId := 3, timeNs := first, kind := .depart,
               vtimeNs := a.finishTimeNs, departureTimeNs := some first },
      { b with eventId := 4, timeNs := first, kind := .schedule,
               vtimeNs := a.finishTimeNs, departureTimeNs := some dep },
      { b with eventId := 5, timeNs := dep, kind := .depart,
               vtimeNs := 0, departureTimeNs := some dep }]).isOk
  valid last && valid (last + 1) && !(valid (last - 1)) && !(valid (last + 2))

#guard
  let a : Row := ⟨0, 0, .enqueue, 1, 0, 0, 0, 1001, 3, 16000000000, 0, 167, none, 2⟩
  let b : Row := ⟨3, 2, .enqueue, 1, 0, 1, 0, 1008, 3, 16000000000, 1, 335, none, 4⟩
  backloggedPair a b 501 1004

#guard
  let a : Row := ⟨0, 0, .enqueue, 1, 0, 0, 0, 1006, 2, 32000000000, 0, 126, none, 2⟩
  let b : Row := ⟨2, 2, .enqueue, 1, 0, 1, 0, 1008, 2, 32000000000, 1, 252, none, 4⟩
  backloggedPair a b 252 503

#guard
  let a : Row := ⟨0, 0, .enqueue, 1, 0, 0, 0, 1125, 4, 400000000000, 0, 6, none, 2⟩
  let b : Row := ⟨4, 2, .enqueue, 1, 0, 1, 0, 1100, 4, 400000000000, 1, 11, none, 4⟩
  backloggedPair a b 23 44

end LeanGuard.Legacy.WfqEventLog
