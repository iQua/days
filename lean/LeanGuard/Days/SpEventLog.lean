import Std

import DaysExecutor.Event
import LeanGuard.Shared.Check
import LeanGuard.Shared.Coverage
import LeanGuard.Shared.Csv
import LeanGuard.Shared.TraceSpec
import LeanGuard.Days.Sp.Semantics

namespace LeanGuard.Days.SpEventLog

open LeanGuard.Shared
open LeanGuard.Days.Sp.Semantics

/-- Stable executor SP certificate row carrying the full canonical event key. -/
structure Row where
    timeNs : Nat
    eventPhase : Nat
    originNode : Nat
    originSeq : Nat
    kind : Kind
    schedulerId : Nat
    classCount : Nat
    packetId : Nat
    flowId : Nat
    classId : Nat
    priority : Nat
    sizeBytes : Nat
    departureTimeNs : Option Nat
    pfcPriority : Nat
    rate : Option Nat
    srcLine : Nat
deriving DecidableEq, Repr

def key (r : Row) : DaysExecutor.EventKey :=
    { timeNs := r.timeNs
      phase := r.eventPhase
      originNode := r.originNode
      originSeq := r.originSeq }

def keyLt (a b : DaysExecutor.EventKey) : Bool :=
    decide (a < b)

def parseKind (s : String) : Except String Kind :=
    match s with
    | "enqueue" => pure .enqueue
    | "schedule" => pure .schedule
    | "depart" => pure .depart
    | "initial_queued" => pure .initialQueued
    | "initial_in_service" => pure .initialInService
    | "initial_pause" => pure .initialPause
    | "pause" => pure .pause
    | "resume" => pure .resume
    | other => throw s!"invalid kind: {other}"

/-- An event row's key field; an initial row has none. -/
def parseKeyField (kind : Kind) (value : String) : Except String Nat :=
    if kind.isInitial then
        if value = "" then pure 0 else throw "an initial row has no event key"
    else
        parseNat value

def parseRow (lineNo : Nat) (idx : Std.HashMap String Nat) (fields : Array String) :
    Except String Row := do
    let res : Except String Row := do
        let kind ← parseKind (← getField idx fields "kind")
        let timeNs ← parseKeyField kind (← getField idx fields "time_ns")
        let eventPhase ← parseKeyField kind (← getField idx fields "event_phase")
        let originNode ← parseKeyField kind (← getField idx fields "origin_node")
        let originSeq ← parseKeyField kind (← getField idx fields "origin_seq")
        let schedulerId ← parseNat (← getField idx fields "scheduler_id")
        if idx.contains "node_id" || idx.contains "queue_id" then
            let node ← parseNat (← getField idx fields "node_id")
            let queue ← parseNat (← getField idx fields "queue_id")
            unless queue < 2^32 && schedulerId == node * 2^32 + queue do
                throw "scheduler_id does not encode node_id and queue_id"
            if kind == .schedule || kind == .depart then
                unless originNode == node do throw "SP service event has the wrong origin"
        let control := kind == .initialPause || kind == .pause || kind == .resume
        let rate ← parseOpt parseNat (← getOptionalField idx fields "rate_bps")
        let pfc ← parseOpt parseNat (← getOptionalField idx fields "pfc_priority")
        unless rate.all (0 < ·) && pfc.all (· < 8) && rate.isSome == pfc.isSome &&
               (!control || pfc.isSome) do throw "invalid SP link or PFC class"
        let packetField := fun name => do
            let value ← getField idx fields name
            if !control then parseNat value
            else if value.isEmpty then pure 0 else throw "SP control contains a packet"
        let classCount ← packetField "class_count"
        let packetId ← packetField "packet_id"
        let flowId ← packetField "flow_id"
        let classId ← packetField "class_id"
        let priority ← packetField "priority"
        let sizeBytes ← packetField "size_bytes"
        let departureTimeNs ← parseOpt parseNat (← getField idx fields "departure_time_ns")
        if control && departureTimeNs.isSome then throw "SP control contains a deadline"
        pure
            { timeNs
              eventPhase
              originNode
              originSeq
              kind
              schedulerId
              classCount
              packetId
              flowId
              classId
              priority
              sizeBytes
              departureTimeNs
              rate
              pfcPriority := pfc.getD 0
              srcLine := lineNo }
    match res with
    | .ok row => pure row
    | .error error => throw s!"line {lineNo}: {error}"

def parseCsv (content : String) : Except String (List Row) :=
    parseCsvRows content
        ["kind", "time_ns", "event_phase", "origin_node", "origin_seq", "scheduler_id",
         "class_count", "packet_id", "flow_id", "class_id", "priority", "size_bytes",
         "departure_time_ns"]
        parseRow

def toEvent (r : Row) : Event :=
    { key := key r
      kind := r.kind
      schedulerId := r.schedulerId
      classCount := r.classCount
      packetId := r.packetId
      flowId := r.flowId
      classId := r.classId
      priority := r.priority
      sizeBytes := r.sizeBytes
      departureTimeNs := r.departureTimeNs
      rate := r.rate
      pfcPriority := r.pfcPriority }

def canonicalizeRows (rows : List Row) : Except String (List Row) := do
    let sorted := rows.toArray.qsort (fun a b => keyLt (key a) (key b)) |>.toList
    let rec checkKeys : List Row → Except String Unit
        | [] => pure ()
        | [_] => pure ()
        | first :: second :: rest => do
            if key first = key second then
                throw
                    s!"duplicate key at lines {first.srcLine} and {second.srcLine}: (time_ns={(key first).timeNs}, event_phase={(key first).phase}, origin_node={(key first).originNode}, origin_seq={(key first).originSeq})"
            require second.srcLine (keyLt (key first) (key second))
                "canonical key order violated"
            checkKeys (second :: rest)
    checkKeys sorted
    pure sorted

def hasLowerPriority (priority : Nat) : List QueuedPacket → Bool
    | [] => false
    | packet :: rest => packet.priority < priority || hasLowerPriority priority rest

def hasEqualPriorityAfter (selected : Nat × Nat) (priority : Nat) : List QueuedPacket → Bool
    | [] => false
    | packet :: rest =>
        if packet.key = selected then
            rest.any (fun later => later.priority = priority)
        else
            hasEqualPriorityAfter selected priority rest

def recordCover (coverage : CoverageState) (g : Global) (r : Row) : CoverageState :=
    let st := g.schedulers.getD r.schedulerId {}
    let coverage := if r.kind == .pause || r.kind == .resume then covTick coverage
        else covSeen (covTick coverage) r.classId
    let coverage := if r.classCount ≥ 2 then covHit coverage "class_count_ge_2" else coverage
    match r.kind with
    | .enqueue => covHit coverage "enqueue"
    | .schedule =>
        let coverage := if st.queue.isEmpty then coverage else covHit coverage "schedule_nonempty"
        let coverage :=
            if hasLowerPriority r.priority st.queue then
                covHit coverage "higher_priority_preempts"
            else
                coverage
        let coverage :=
            if hasEqualPriorityAfter (packetKey r.flowId r.packetId) r.priority st.queue then
                covHit coverage "equal_priority_fifo_tie"
            else
                coverage
        if st.queue.length = 1 then covHit coverage "queue_drained" else coverage
    | .depart => covHit coverage "depart"
    | .pause | .resume => covHit coverage "pfc_control"
    | .initialQueued | .initialInService | .initialPause => coverage

structure ReplayState where
    g : Global := {}
    lastKey : Option DaysExecutor.EventKey := none
deriving Repr

def stepRow (state : ReplayState) (row : Row) : Except String ReplayState := do
    match state.lastKey with
    | none => pure ()
    | some previous => require row.srcLine (keyLt previous (key row)) "global key went backwards"
    let g' ← step row.srcLine state.g (toEvent row)
    pure { g := g', lastKey := some (key row) }

def traceSpec : TraceSpec :=
    { Row := Row
      State := ReplayState
      init := {}
      step := stepRow }

def observeCoverage (coverage : CoverageState) (state : ReplayState) (row : Row) : CoverageState :=
    recordCover coverage state.g row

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

/-- The starting state of a run resumed from a checkpoint: its `initial_queued` and
`initial_in_service` rows, applied in file order to the empty state. -/
def startState (rows : List Row) : Except String ReplayState := do
    let g ← (rows.filter (·.kind.isInitial)).foldlM
        (fun g row => step row.srcLine g (toEvent row)) ({} : Global)
    pure { g }

def checkRowsWithCoverage (rows : List Row) : CheckOutcome :=
    match startState rows with
    | .error error => .error (error, {})
    | .ok start =>
        match canonicalizeRows (rows.filter (!·.kind.isInitial)) with
        | .error error => .error (error, {})
        | .ok sorted =>
            match replayCanonicalRowsWithCoverage start sorted {} with
            | .error error => .error error
            | .ok (state, coverage) =>
                if let some last := state.lastKey then
                    if state.g.schedulers.any (fun _ st =>
                        st.idleWithWork || st.pending.any (·.departureTimeNs ≤ last.timeNs)) then
                        .error ("missing SP service or departure due by the observed cut", coverage)
                    else .ok coverage
                else .ok coverage

theorem checkRowsWithCoverage_sound {rows : List Row} {coverage : CoverageState} :
    checkRowsWithCoverage rows = .ok coverage →
      ∃ start sorted state,
        startState rows = .ok start ∧
        canonicalizeRows (rows.filter (!·.kind.isInitial)) = .ok sorted ∧
        TraceSpec.Replay traceSpec start sorted state := by
    intro h
    unfold checkRowsWithCoverage at h
    cases hstart : startState rows with
    | error error => simp [hstart] at h
    | ok start =>
        simp [hstart] at h
        cases hcanon : canonicalizeRows (rows.filter (!·.kind.isInitial)) with
        | error error => simp [hcanon] at h
        | ok sorted =>
            simp [hcanon] at h
            cases hrun : replayCanonicalRowsWithCoverage start sorted {} with
            | error error => simp [hrun] at h
            | ok pair =>
                rcases pair with ⟨state, coverage'⟩
                simp [hrun] at h
                exact ⟨start, sorted, state, rfl, rfl,
                    replayCanonicalRowsWithCoverage_sound hrun⟩

end LeanGuard.Days.SpEventLog
