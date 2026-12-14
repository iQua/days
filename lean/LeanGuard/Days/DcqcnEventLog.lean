import DaysExecutor.Event
import LeanGuard.Days.Dcqcn.Semantics
import LeanGuard.Shared.Check
import LeanGuard.Shared.Coverage
import LeanGuard.Shared.Csv
import LeanGuard.Shared.TraceSpec

namespace LeanGuard.Days.DcqcnEventLog

/-! Replay checker of `dcqcn_transitions_csv` (pinned schema
`days-gpu/plans/briefs/p16/dcqcn-schema.md`). Every row is recomputed from its `before` state:
a `feedback` row is `onFeedback(before, time)`, any other row `settle(before, bound)` when it froze
its flow and `materialize(before, bound)` otherwise; the bound is the event time for an arrival
(phase 0) and the next nanosecond for a timer (phase 1). Rows are in (event key, flow) order, each
source's first row starts from the pristine controller, each later row continues the previous one,
and a frozen source has no later row. -/

open LeanGuard.Shared
open LeanGuard.Days

inductive Kind
  | feedback
  | tick
  | advance
  deriving DecidableEq, Repr

def parseKind : String → Except String Kind
  | "feedback" => pure .feedback
  | "tick" => pure .tick
  | "advance" => pure .advance
  | other => throw s!"invalid DCQCN row kind: '{other}'"

def parseBit (value : String) : Except String Bool :=
  match value with
  | "0" => pure false
  | "1" => pure true
  | other => throw s!"invalid bit: '{other}'"

def parseU64 (value : String) : Except String Nat := do
  let parsed ← parseNat value
  if parsed ≤ Dcqcn.maxU64 then
    pure parsed
  else
    throw s!"value exceeds u64: '{value}'"

structure Row where
  key : DaysExecutor.EventKey
  nodeId : Nat
  flowId : Nat
  kind : Kind
  boundNs : Nat
  frozen : Bool
  counts : Dcqcn.Counts
  config : Dcqcn.Config
  before : Dcqcn.State
  after : Dcqcn.State
  srcLine : Nat
  deriving Repr

def parseConfig (field : String → Except String String) : Except String Dcqcn.Config := do
  pure
    { initialRateBps := ← parseU64 (← field "initial_rate_bps")
      minimumRateBps := ← parseU64 (← field "minimum_rate_bps")
      maximumRateBps := ← parseU64 (← field "maximum_rate_bps")
      additiveRateBps := ← parseU64 (← field "additive_rate_bps")
      hyperRateBps := ← parseU64 (← field "hyper_rate_bps")
      gQ63 := ← parseU64 (← field "g_q63")
      alphaIntervalNs := ← parseU64 (← field "alpha_interval_ns")
      decreaseIntervalNs := ← parseU64 (← field "decrease_interval_ns")
      increaseIntervalNs := ← parseU64 (← field "increase_interval_ns")
      fastRecoverySteps := ← parseU64 (← field "fast_recovery_steps")
      clampTargetRate := ← parseBit (← field "clamp_target_rate") }

def parseState (field : String → Except String String) : Except String Dcqcn.State := do
  pure
    { alphaQ63 := ← parseU64 (← field "alpha_q63")
      currentRateBps := ← parseU64 (← field "current_rate_bps")
      targetRateBps := ← parseU64 (← field "target_rate_bps")
      nextAlphaNs := ← parseU64 (← field "next_alpha_ns")
      nextDecreaseNs := ← parseU64 (← field "next_decrease_ns")
      nextIncreaseNs := ← parseU64 (← field "next_increase_ns")
      stage := ← parseU64 (← field "stage")
      armed := ← parseBit (← field "armed")
      alphaPending := ← parseBit (← field "alpha_pending")
      decreasePending := ← parseBit (← field "decrease_pending")
      increaseArmed := ← parseBit (← field "increase_armed") }

def parseRow (lineNo : Nat) (idx : Std.HashMap String Nat) (fields : Array String) :
    Except String Row := do
  let field := getField idx fields
  let result : Except String Row := do
    pure
      { key :=
          { timeNs := ← parseU64 (← field "time_ns")
            phase := ← parseU64 (← field "event_phase")
            originNode := ← parseU64 (← field "event_origin_node")
            originSeq := ← parseU64 (← field "event_origin_sequence") }
        nodeId := ← parseU64 (← field "node_id")
        flowId := ← parseU64 (← field "flow_id")
        kind := ← parseKind (← field "kind")
        boundNs := ← parseU64 (← field "bound_ns")
        frozen := ← parseBit (← field "frozen")
        counts :=
          { alphaTicks := ← parseU64 (← field "alpha_ticks")
            increaseFires := ← parseU64 (← field "increase_fires")
            decreaseCuts := ← parseU64 (← field "decrease_cuts") }
        config := ← parseConfig field
        before := ← parseState (fun name => field s!"before_{name}")
        after := ← parseState (fun name => field s!"after_{name}")
        srcLine := lineNo }
  match result with
  | .ok row => pure row
  | .error error => throw s!"line {lineNo}: {error}"

def parseCsv (content : String) (allowEmpty : Bool := false) : Except String (List Row) :=
  parseCsvRows content
    ["time_ns", "event_phase", "event_origin_node", "event_origin_sequence", "node_id",
     "flow_id", "kind", "bound_ns", "frozen", "alpha_ticks", "increase_fires",
     "decrease_cuts", "initial_rate_bps", "minimum_rate_bps", "maximum_rate_bps",
     "additive_rate_bps", "hyper_rate_bps", "g_q63", "alpha_interval_ns",
     "decrease_interval_ns", "increase_interval_ns", "fast_recovery_steps",
     "clamp_target_rate", "before_alpha_q63", "before_current_rate_bps",
     "before_target_rate_bps", "before_next_alpha_ns", "before_next_decrease_ns",
     "before_next_increase_ns", "before_stage", "before_armed", "before_alpha_pending",
     "before_decrease_pending", "before_increase_armed", "after_alpha_q63",
     "after_current_rate_bps", "after_target_rate_bps", "after_next_alpha_ns",
     "after_next_decrease_ns", "after_next_increase_ns", "after_stage", "after_armed",
     "after_alpha_pending", "after_decrease_pending", "after_increase_armed"]
    parseRow (allowEmpty := allowEmpty)

/-- Rows are ordered by (event key, flow); one event yields at most one row per flow. -/
def checkOrder : List Row → Except String Unit
  | [] | [_] => pure ()
  | first :: second :: rest => do
      require second.srcLine
        (first.key < second.key || (first.key = second.key && first.flowId < second.flowId))
        "duplicate or backward (event key, flow)"
      checkOrder (second :: rest)

/-- The transition a row must show, recomputed from its `before` state. -/
def expected (row : Row) : Dcqcn.State × Dcqcn.Counts :=
  match row.kind with
  | .feedback => Dcqcn.onFeedback row.config row.before row.key.timeNs
  | .tick | .advance =>
      if row.frozen then Dcqcn.settle row.config row.before row.boundNs
      else Dcqcn.materialize row.config row.before row.boundNs

def checkRow (row : Row) : Except String Unit := do
  require row.srcLine (Dcqcn.validConfig row.config) "invalid DCQCN configuration"
  require row.srcLine (Dcqcn.validState row.config row.before) "invalid DCQCN before-state"
  require row.srcLine (Dcqcn.validState row.config row.after) "invalid DCQCN after-state"
  require row.srcLine (row.key.phase ≤ 1) "DCQCN row from a phase-2 event"
  require row.srcLine (row.boundNs = row.key.timeNs + row.key.phase)
    "DCQCN bound is not the event time (arrival) or the next nanosecond (timer)"
  match row.kind with
  | .feedback =>
      require row.srcLine (row.key.phase = 0) "DCQCN feedback must be an arrival (phase 0)"
      require row.srcLine (!row.frozen) "DCQCN feedback on a frozen controller"
  | .tick =>
      require row.srcLine (row.key.phase = 1) "DCQCN pacing tick must have phase 1"
  | .advance => pure ()
  let (state, counts) := expected row
  require row.srcLine (row.after = state) "DCQCN after-state mismatch"
  require row.srcLine (row.counts = counts) "DCQCN transition counts mismatch"
  if row.kind = .advance then
    require row.srcLine (row.frozen || 0 < counts.increaseFires + counts.decreaseCuts)
      "DCQCN advance row applied no rate instant and froze nothing"

structure SourceState where
  node : Nat
  config : Dcqcn.Config
  after : Dcqcn.State
  frozen : Bool
  lastTick : Option Nat
  interval : Option Nat
  deriving Repr

structure ReplayState where
  sources : Std.HashMap Nat SourceState := ∅
  lastKey : Option (DaysExecutor.EventKey × Nat) := none
  deriving Repr

def rowKeyLt (a b : DaysExecutor.EventKey × Nat) : Bool :=
  decide (a.1 < b.1 || (a.1 = b.1 && a.2 < b.2))

def canonicalizeRows (rows : List Row) : Except String (List Row) := do
  require 1 (!rows.isEmpty) "empty DCQCN trace"
  checkOrder rows
  pure rows

/-- A flow has one owner and one controller. Every unreliable tick has a row, so even the
standalone log must fit a single grid. Witness replay additionally pins its origin and spacing. -/
def stepRow (state : ReplayState) (row : Row) : Except String ReplayState := do
  match state.lastKey with
  | none => pure ()
  | some previous =>
      require row.srcLine (rowKeyLt previous (row.key, row.flowId))
        "duplicate or backward (event key, flow)"
  let (lastTick, interval) ←
    match state.sources.get? row.flowId with
    | none =>
        require row.srcLine (row.before = Dcqcn.pristine row.config)
          s!"DCQCN first state is not pristine for source (node_id={row.nodeId}, flow_id={row.flowId})"
        pure (none, none)
    | some prior =>
        require row.srcLine (prior.node = row.nodeId) "DCQCN flow changed sender"
        require row.srcLine (!prior.frozen)
          s!"DCQCN row after the freeze of source (node_id={row.nodeId}, flow_id={row.flowId})"
        require row.srcLine (prior.config = row.config)
          s!"DCQCN config discontinuity for source (node_id={row.nodeId}, flow_id={row.flowId})"
        require row.srcLine (prior.after = row.before)
          s!"DCQCN state discontinuity for source (node_id={row.nodeId}, flow_id={row.flowId})"
        pure (prior.lastTick, prior.interval)
  checkRow row
  let (lastTick, interval) ←
    if row.kind = .tick then
      let interval ←
        match lastTick with
        | none => pure interval
        | some t =>
            let gap := row.key.timeNs - t
            require row.srcLine (gap > 0 && interval.all (· == gap)) "irregular DCQCN tick grid"
            pure (some gap)
      pure (some row.key.timeNs, interval)
    else
      pure (lastTick, interval)
  pure
    { sources := state.sources.insert row.flowId
        ⟨row.nodeId, row.config, row.after, row.frozen, lastTick, interval⟩
      lastKey := some (row.key, row.flowId) }

/-- Observational alpha-update coverpoints mirroring `Dcqcn.alphaThrough`. -/
def observeAlphaThrough (cov : CoverageState) (config : Dcqcn.Config)
    (state : Dcqcn.State) (time : Nat) : CoverageState :=
  if time < state.nextAlphaNs || state.nextAlphaNs = Dcqcn.maxU64 ||
      config.alphaIntervalNs = 0 then
    cov
  else
    let ticks := (time - state.nextAlphaNs) / config.alphaIntervalNs + 1
    let cov := if state.alphaPending then covHit cov "alpha_increase" else cov
    if !state.alphaPending || ticks > 1 then covHit cov "alpha_decay" else cov

/-- Observational replay mirroring `Dcqcn.materialize`, recording semantic branch coverpoints
without altering replay state or verdicts. -/
def observeMaterialize (config : Dcqcn.Config) (state : Dcqcn.State) (bound : Nat)
    (cov : CoverageState) (changed : Bool := false) : Dcqcn.State × CoverageState × Bool :=
  if _hstop : bound ≤ min (Dcqcn.increaseDue state) (Dcqcn.decreaseDue state) ∨
      Dcqcn.maxU64 ≤ min (Dcqcn.increaseDue state) (Dcqcn.decreaseDue state) ∨
      config.increaseIntervalNs = 0 then
    (state, cov, changed)
  else if _hinc : Dcqcn.increaseDue state ≤ Dcqcn.decreaseDue state then
    let cov :=
      if Dcqcn.increaseDue state = Dcqcn.decreaseDue state then
        covHit cov "coincident_increase_decrease"
      else
        cov
    let steps := config.fastRecoverySteps
    let (cov, target) :=
      if state.stage = steps then
        let raw := state.targetRateBps + config.additiveRateBps
        let cov := covHit cov "additive_increase"
        let cov := if config.maximumRateBps ≤ raw then covHit cov "target_clamped_max" else cov
        (cov, min config.maximumRateBps raw)
      else if steps < state.stage then
        let raw := state.targetRateBps + config.hyperRateBps
        let cov := covHit cov "hyper_increase"
        let cov := if config.maximumRateBps ≤ raw then covHit cov "target_clamped_max" else cov
        (cov, min config.maximumRateBps raw)
      else
        (covHit cov "fast_recovery", state.targetRateBps)
    let cov :=
      if state.currentRateBps % 2 = 1 && target % 2 = 1 then
        covHit cov "increase_odd_average_floor"
      else
        cov
    observeMaterialize config (Dcqcn.increaseFire config state (Dcqcn.increaseDue state))
      bound cov true
  else
    let decTime := Dcqcn.decreaseDue state
    let cov := observeAlphaThrough cov config state decTime
    let ticked := Dcqcn.alphaThrough config state decTime
    let cov :=
      if config.clampTargetRate || ticked.1.stage ≠ 0 then
        covHit cov "decrease_updates_target"
      else
        covHit cov "decrease_keeps_target"
    let cut := ticked.1.currentRateBps * (2 ^ 64 - ticked.1.alphaQ63) / 2 ^ 64
    let cov :=
      if cut ≤ config.minimumRateBps then
        covHit cov "rate_clamped_min"
      else
        covHit cov "decrease_cut"
    observeMaterialize config (Dcqcn.decreaseCheck config ticked.1 decTime) bound cov true
termination_by
  (if state.decreasePending then bound + 1 else 0) + (bound - Dcqcn.increaseDue state)
decreasing_by
  · have harmed : state.increaseArmed = true := by
      cases h : state.increaseArmed
      · simp [Dcqcn.increaseDue, h] at _hstop _hinc; omega
      · rfl
    simp only [Dcqcn.increaseDue, harmed, if_true] at _hstop _hinc ⊢
    simp only [Dcqcn.increaseFire, harmed, if_true, Dcqcn.later]
    split <;> omega
  · have hpending : state.decreasePending = true := by
      cases h : state.decreasePending
      · simp [Dcqcn.decreaseDue, h] at _hstop _hinc
        omega
      · rfl
    simp only [hpending, if_true, Dcqcn.decreaseCheck, Bool.false_eq_true, if_false]
    omega

/-- Observational semantic coverpoints for the Days Mellanox-form DCQCN controller. -/
def recordCover (coverage : CoverageState) (row : Row) : CoverageState :=
  let cov := covTick coverage
  if !Dcqcn.validConfig row.config then
    cov
  else
    match row.kind with
    | .feedback =>
        if !row.before.armed then
          covHit cov "first_feedback_arm"
        else
          let (materialized, cov, _) :=
            observeMaterialize row.config row.before row.key.timeNs cov
          let cov :=
            if row.key.timeNs = 0 then cov
            else observeAlphaThrough cov row.config materialized (row.key.timeNs - 1)
          if materialized.decreasePending then
            covHit cov "feedback_decrease_gated"
          else
            covHit cov "feedback_decrease_opened"
    | .tick | .advance =>
        if row.frozen then
          if !row.before.armed then
            covHit cov "freeze_unarmed"
          else
            let cov := covHit cov "freeze_armed"
            let (materialized, cov, _) :=
              observeMaterialize row.config row.before row.boundNs cov
            if row.boundNs = 0 then cov
            else observeAlphaThrough cov row.config materialized (row.boundNs - 1)
        else
          let (_, cov, changed) :=
            observeMaterialize row.config row.before row.boundNs cov
          match row.kind with
          | .tick =>
              if changed then covHit cov "tick_rate_update" else covHit cov "tick_idle"
          | .advance =>
              if changed then covHit cov "advance_rate_update" else cov
          | .feedback => cov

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
    Except.mapError Prod.fst
        ((replayCanonicalRowsWithCoverage rows coverage).map Prod.fst) =
      TraceSpec.replayM traceSpec traceSpec.init rows :=
  TraceSpec.replayWithObserverM_agrees traceSpec observeCoverage traceSpec.init rows coverage

def checkRowsWithCoverage (rows : List Row) : CheckOutcome :=
  match canonicalizeRows rows with
  | .error error => .error (error, {})
  | .ok sorted =>
      match replayCanonicalRowsWithCoverage sorted {} with
      | .error error => .error error
      | .ok (_, coverage) => .ok coverage

def checkRows (rows : List Row) : Except String Unit :=
  match canonicalizeRows rows with
  | .error error => .error error
  | .ok sorted =>
      match TraceSpec.replayM traceSpec traceSpec.init sorted with
      | .error error => .error error
      | .ok _ => .ok ()

theorem checkRowsWithCoverage_sound {rows : List Row} {coverage : CoverageState} :
    checkRowsWithCoverage rows = .ok coverage →
      ∃ sorted state,
        canonicalizeRows rows = .ok sorted ∧
        TraceSpec.Replay traceSpec traceSpec.init sorted state := by
  intro h
  unfold checkRowsWithCoverage at h
  cases hcanon : canonicalizeRows rows with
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
  cases hcanon : canonicalizeRows rows with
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

def readCompanion (csv : String) : Except String (List Row) := do
  let rows ← parseCsv csv (allowEmpty := true)
  unless rows.isEmpty do checkRows rows
  return rows

/-! ## The CNP join for unreliable flows (P16 D1 fix round 1)

`dcqcn_cnp_arrivals_csv` lists every CNP the executor delivered to a reaction point
(`time_ns,flow_id,payload`). An unreliable flow (one with `tick` rows, ruling D17) applies a CNP
that arrives at or before its freeze, the `frozen` row of its finishing or stopping tick: a CNP is a
phase-0 arrival, so at the freezing tick's own instant it still applies. Each such CNP is exactly
one `feedback` row of its flow at its time, and every `feedback` row of an unreliable flow is one
such CNP. A CNP after the freeze is ignored (ruling D11); the row checks above already reject any
row after a freeze. Queue pairs get no CNP (ruling D4): their feedback is the ECN echo, joined by
the RoCE checker. -/

structure CnpArrival where
  timeNs : Nat
  flowId : Nat
  payload : Nat
  srcLine : Nat
  deriving Repr

def parseCnpCsv (content : String) : Except String (List CnpArrival) :=
  parseCsvRows content ["time_ns", "flow_id", "payload"] (allowEmpty := true) fun lineNo idx fields => do
    let row : Except String CnpArrival := do
      pure
        { timeNs := ← parseU64 (← getField idx fields "time_ns")
          flowId := ← parseU64 (← getField idx fields "flow_id")
          payload := ← parseU64 (← getField idx fields "payload")
          srcLine := lineNo }
    row.mapError fun error => s!"line {lineNo}: {error}"

/-- Strict `(time, flow, payload)` order. Payload identity also spans distinct times and flows. -/
def checkCnpOrder : List CnpArrival → Except String Unit
  | [] | [_] => pure ()
  | first :: second :: rest => do
      let lt := first.timeNs < second.timeNs ||
        (first.timeNs = second.timeNs && (first.flowId < second.flowId ||
          (first.flowId = second.flowId && first.payload < second.payload)))
      require second.srcLine lt "duplicate or backward (time, flow, payload)"
      checkCnpOrder (second :: rest)

def inRole {α : Type} (role : String) (result : Except String α) : Except String α :=
  match result with
  | .ok value => pure value
  | .error error => throw s!"{role}: {error}"

def checkCnpJoin (rows : List Row) (cnps : List CnpArrival) : Except String Unit := do
  inRole "cnp" (checkCnpOrder cnps)
  let mut unreliable : Std.HashSet Nat := ∅
  let mut freeze : Std.HashMap Nat Nat := ∅
  for row in rows do
    if row.kind = .tick then unreliable := unreliable.insert row.flowId
    if row.frozen then freeze := freeze.insert row.flowId row.key.timeNs
  -- The unreliable flows' feedback rows, as a multiset over (time, flow).
  let mut feedback : Std.HashMap (Nat × Nat) Nat := ∅
  for row in rows do
    if row.kind = .feedback && unreliable.contains row.flowId then
      let key := (row.key.timeNs, row.flowId)
      feedback := feedback.insert key (feedback.getD key 0 + 1)
  let mut seen : Std.HashSet Nat := ∅
  for cnp in cnps do
    if seen.contains cnp.payload then
      throw s!"cnp: line {cnp.srcLine}: CNP payload {cnp.payload} already delivered"
    seen := seen.insert cnp.payload
    if !unreliable.contains cnp.flowId then
      throw s!"cnp: line {cnp.srcLine}: CNP arrival for flow {cnp.flowId}, which has no DCQCN tick rows (not an unreliable DCQCN flow)"
    let live := (freeze.get? cnp.flowId).all (cnp.timeNs ≤ ·)
    if live then
      let key := (cnp.timeNs, cnp.flowId)
      match feedback.getD key 0 with
      | 0 =>
          throw s!"cnp: line {cnp.srcLine}: CNP arrival at {cnp.timeNs} before the freeze of flow {cnp.flowId} has no DCQCN feedback row"
      | count + 1 => feedback := feedback.insert key count
  for row in rows do
    if row.kind = .feedback && unreliable.contains row.flowId &&
        feedback.getD (row.key.timeNs, row.flowId) 0 > 0 then
      throw s!"dcqcn: line {row.srcLine}: DCQCN feedback row of unreliable flow {row.flowId} with no CNP arrival at its time"

def checkTrace (rows : List Row) (cnps : List CnpArrival) : Except String Unit :=
  match checkRows rows with
  | .error error => .error error
  | .ok _ => checkCnpJoin rows cnps

def checkTraceWithCoverage (rows : List Row) (cnps : List CnpArrival) : CheckOutcome :=
  match checkRowsWithCoverage rows with
  | .error error => .error error
  | .ok coverage =>
      match checkCnpJoin rows cnps with
      | .ok _ => .ok coverage
      | .error error => .error (error, coverage)

theorem checkTraceWithCoverage_sound {rows : List Row} {cnps : List CnpArrival}
    {coverage : CoverageState} :
    checkTraceWithCoverage rows cnps = .ok coverage →
      ∃ sorted state,
        canonicalizeRows rows = .ok sorted ∧
        TraceSpec.Replay traceSpec traceSpec.init sorted state ∧
        checkCnpJoin rows cnps = .ok () := by
  intro h
  unfold checkTraceWithCoverage at h
  cases hrows : checkRowsWithCoverage rows with
  | error error => simp [hrows] at h
  | ok cov =>
      simp [hrows] at h
      cases hjoin : checkCnpJoin rows cnps with
      | error error => simp [hjoin] at h
      | ok u =>
          cases u
          rcases checkRowsWithCoverage_sound hrows with ⟨sorted, state, hcanon, hreplay⟩
          exact ⟨sorted, state, hcanon, hreplay, rfl⟩

theorem checkTraceWithCoverage_agrees (rows : List Row) (cnps : List CnpArrival) :
    Except.mapError Prod.fst ((checkTraceWithCoverage rows cnps).map (fun _ => ())) =
      checkTrace rows cnps := by
  unfold checkTraceWithCoverage checkTrace
  have hagrees := checkRowsWithCoverage_agrees rows
  cases hrows : checkRowsWithCoverage rows with
  | error err =>
      simp [hrows, Except.map, Except.mapError] at hagrees ⊢
      simp [← hagrees]
  | ok cov =>
      simp [hrows, Except.map, Except.mapError] at hagrees ⊢
      rw [← hagrees]
      cases checkCnpJoin rows cnps <;> rfl

end LeanGuard.Days.DcqcnEventLog
