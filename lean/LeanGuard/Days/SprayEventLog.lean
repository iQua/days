import LeanGuard.Days.Spray.Semantics
import LeanGuard.Shared.Check
import LeanGuard.Shared.Csv

/-!
# Event-log checker for per-packet spraying (R26)

Replays per-flow spray configuration, feedback marks, data injections and replies against `LeanGuard.Days.Spray`, verifying:
1. Valid spraying config (`validConfig`), structured fabric (`Fabric.validBool`),
   and transport admission (`transportAllowedForSpray`, refusing Go-Back-N RoCE).
2. Monotone timestamps per flow, exact committed ordinal progression `j`,
   feedback cursor progression, marked-feedback penalty/expiration/saturation
   rules, and exact `choice` / `path_rank` / switch-path agreement.
3. Each `reply` names its triggering send by flow and ordinal. Its choice and
   rank match that send and its switches appear in the reverse order.
-/

namespace LeanGuard.Days.MechanismEventLog.SprayLog

open LeanGuard.Shared
open LeanGuard.Days.Spray

def u64Bound : Nat := 2 ^ 64

private def parseU64 (s : String) : Except String Nat := do
  let v ← parseNat s
  if v ≥ u64Bound then throw s!"value '{s}' exceeds u64"
  pure v

private def parseMode : String → Except String SprayMode
  | "random" => pure .random
  | "permute" => pure .permute
  | "ecmp" => pure .ecmp
  | "feedback" => pure .feedback
  | other => throw s!"invalid spray mode: '{other}'"

private def parseTransport : String → Except String FlowTransport
  | "constant" => pure .constant
  | "tcp" => pure .tcp
  | "roce_gbn" => pure .roceGoBackN
  | "roce_selective" => pure .roceSelective
  | other => throw s!"invalid flow transport: '{other}'"

private def parseSwitchPath (s : String) : Except String (List Nat) := do
  if s.isEmpty then throw "switch_path must be non-empty"
  (s.splitOn ";").mapM parseU64

structure ConfigRow where
  seed : Nat
  config : Config
  fabric : Fabric
  line : Nat

structure FlowRow where
  flowId : Nat
  flowKey : Nat
  srcSw : Nat
  dstSw : Nat
  transport : FlowTransport
  line : Nat

structure FeedbackRow where
  timeNs : Nat
  flowId : Nat
  ev : Nat
  line : Nat

structure SendRow where
  timeNs : Nat
  flowId : Nat
  ordinal : Nat
  choice : Nat
  rank : Nat
  cursorAfter : Nat
  switchPath : List Nat
  line : Nat

structure ReplyRow where
  timeNs : Nat
  flowId : Nat
  ordinal : Nat
  choice : Nat
  rank : Nat
  switchPath : List Nat
  line : Nat

inductive TraceRow
  | config (row : ConfigRow)
  | flow (row : FlowRow)
  | feedback (row : FeedbackRow)
  | send (row : SendRow)
  | reply (row : ReplyRow)

private def parseRow (line : Nat) (idx : Std.HashMap String Nat) (fields : Array String) :
    Except String TraceRow := do
  let read := getField idx fields
  let parse : Except String TraceRow := do
    match ← read "kind" with
    | "config" =>
        let seed ← parseU64 (← read "seed")
        let mode ← parseMode (← read "mode")
        let entropyCount ← parseU64 (← read "entropy_count")
        let holdNs ← parseU64 (← read "hold_ns")
        let saturatedPct ← parseU64 (← read "saturated_pct")
        let fabricKind ← read "fabric"
        let paramA ← parseU64 (← read "param_a")
        let paramB ← parseU64 (← read "param_b")
        let fabric ← match fabricKind with
          | "fat_tree" => pure (.fatTree paramA)
          | "rail" => pure (.rail paramA paramB)
          | other => throw s!"invalid spray fabric: '{other}'"
        pure (.config {
          seed
          config := { mode, entropyCount, holdNs, saturatedPct }
          fabric
          line
        })
    | "flow" =>
        pure (.flow {
          flowId := ← parseU64 (← read "flow_id")
          flowKey := ← parseU64 (← read "flow_key")
          srcSw := ← parseU64 (← read "src_sw")
          dstSw := ← parseU64 (← read "dst_sw")
          transport := ← parseTransport (← read "transport")
          line
        })
    | "feedback" =>
        pure (.feedback {
          timeNs := ← parseU64 (← read "time_ns")
          flowId := ← parseU64 (← read "flow_id")
          ev := ← parseU64 (← read "ev")
          line
        })
    | "send" =>
        pure (.send {
          timeNs := ← parseU64 (← read "time_ns")
          flowId := ← parseU64 (← read "flow_id")
          ordinal := ← parseU64 (← read "ordinal")
          choice := ← parseU64 (← read "choice")
          rank := ← parseU64 (← read "rank")
          cursorAfter := ← parseU64 (← read "cursor_after")
          switchPath := ← parseSwitchPath (← read "switch_path")
          line
        })
    | "reply" =>
        pure (.reply {
          timeNs := ← parseU64 (← read "time_ns")
          flowId := ← parseU64 (← read "flow_id")
          ordinal := ← parseU64 (← read "ordinal")
          choice := ← parseU64 (← read "choice")
          rank := ← parseU64 (← read "rank")
          switchPath := ← parseSwitchPath (← read "switch_path")
          line
        })
    | other => throw s!"invalid spray trace row kind: '{other}'"
  parse.mapError fun err => s!"line {line}: {err}"

def schema : List String :=
  [ "kind", "seed", "mode", "entropy_count", "hold_ns", "saturated_pct",
    "fabric", "param_a", "param_b", "flow_id", "flow_key", "src_sw", "dst_sw",
    "transport", "time_ns", "ev", "ordinal", "choice", "rank", "cursor_after",
    "switch_path" ]

def parseCsv (content : String) : Except String (List TraceRow) :=
  parseCsvRows content schema parseRow

private structure FlowTracker where
  flowKey : Nat
  srcSw : Nat
  dstSw : Nat
  candidates : Nat
  lastTimeNs : Nat
  ordinal : Nat
  feedback : FeedbackState

def checkRows (rows : List TraceRow) : Except String Unit := do
  let mut cfgOpt : Option ConfigRow := none
  let mut flows : Std.HashMap Nat FlowTracker := {}
  let mut sent : Std.HashMap (Nat × Nat) (Nat × Nat) := {}
  let mut sawSend := false
  for row in rows do
    match row with
    | .config c =>
        require c.line cfgOpt.isNone "duplicate spray config row"
        require c.line (validConfig c.config) "invalid spray configuration"
        require c.line c.fabric.validBool "invalid spray fabric parameters"
        cfgOpt := some c
    | .flow f =>
        let some cfg := cfgOpt | throw s!"line {f.line}: flow row before config row"
        require f.line (!flows.contains f.flowId) s!"duplicate spray flow {f.flowId}"
        require f.line (transportAllowedForSpray f.transport)
          s!"disallowed transport for per-packet spraying on flow {f.flowId}"
        let m := cfg.fabric.candidateCount f.srcSw f.dstSw
        require f.line (m > 0) s!"flow {f.flowId} endpoints not legal leaves in fabric"
        flows := flows.insert f.flowId {
          flowKey := f.flowKey
          srcSw := f.srcSw
          dstSw := f.dstSw
          candidates := m
          lastTimeNs := 0
          ordinal := 0
          feedback := FeedbackState.init
        }
    | .feedback fb =>
        let some cfg := cfgOpt | throw s!"line {fb.line}: feedback row before config row"
        require fb.line (cfg.config.mode == .feedback)
          "marked feedback row only allowed in feedback mode"
        let some tr := flows.get? fb.flowId
          | throw s!"line {fb.line}: unknown spray flow {fb.flowId}"
        require fb.line (fb.timeNs ≥ tr.lastTimeNs)
          s!"non-monotone timestamp on flow {fb.flowId}"
        let some nextFb := onMarkedFeedback cfg.config.entropyCount cfg.config.holdNs fb.timeNs
            fb.ev tr.feedback
          | throw s!"line {fb.line}: rejected marked feedback ev={fb.ev} on flow {fb.flowId}"
        flows := flows.insert fb.flowId { tr with lastTimeNs := fb.timeNs, feedback := nextFb }
    | .send s =>
        let some cfg := cfgOpt | throw s!"line {s.line}: send row before config row"
        let some tr := flows.get? s.flowId
          | throw s!"line {s.line}: unknown spray flow {s.flowId}"
        require s.line (s.timeNs ≥ tr.lastTimeNs)
          s!"non-monotone timestamp on flow {s.flowId}"
        require s.line (s.ordinal == tr.ordinal)
          s!"ordinal mismatch on flow {s.flowId}: expected {tr.ordinal}, got {s.ordinal}"
        let (expectedChoice, nextOrdinal, nextFeedback, expectedCursor) ←
          match cfg.config.mode with
          | .random =>
              let some (c, nj) := selectRandom cfg.seed tr.flowKey tr.candidates tr.ordinal
                | throw s!"line {s.line}: selectRandom failed"
              pure (c, nj, tr.feedback, 0)
          | .permute =>
              let some (c, nj) := selectPermute cfg.seed tr.flowKey tr.candidates tr.ordinal
                | throw s!"line {s.line}: selectPermute failed"
              pure (c, nj, tr.feedback, 0)
          | .ecmp =>
              let some (c, nj) := selectEcmp cfg.seed tr.flowKey cfg.config.entropyCount tr.ordinal
                | throw s!"line {s.line}: selectEcmp failed"
              pure (c, nj, tr.feedback, 0)
          | .feedback =>
              let some (c, st') := selectFeedback cfg.seed tr.flowKey cfg.config.entropyCount
                  cfg.config.saturatedPct s.timeNs tr.feedback
                | throw s!"line {s.line}: selectFeedback failed"
              pure (c, st'.sendOrdinal, st', st'.cursor)
        require s.line (s.choice == expectedChoice)
          s!"choice mismatch on flow {s.flowId} ord {s.ordinal}: expected {expectedChoice}, got {s.choice}"
        require s.line (s.cursorAfter == expectedCursor)
          s!"cursor mismatch on flow {s.flowId} ord {s.ordinal}: expected {expectedCursor}, got {s.cursorAfter}"
        let some expectedRank :=
            cfg.fabric.choiceToRank cfg.config.mode cfg.seed tr.flowKey tr.srcSw tr.dstSw s.choice
          | throw s!"line {s.line}: choiceToRank rejected choice {s.choice}"
        require s.line (s.rank == expectedRank)
          s!"rank mismatch on flow {s.flowId} ord {s.ordinal}: expected {expectedRank}, got {s.rank}"
        let some expectedPath := cfg.fabric.switchPath tr.srcSw tr.dstSw expectedRank
          | throw s!"line {s.line}: switchPath rejected rank {expectedRank}"
        require s.line (s.switchPath == expectedPath)
          s!"switch path mismatch on flow {s.flowId} ord {s.ordinal}"
        flows := flows.insert s.flowId {
          tr with
          lastTimeNs := s.timeNs
          ordinal := nextOrdinal
          feedback := nextFeedback
        }
        sent := sent.insert (s.flowId, s.ordinal) (s.choice, s.rank)
        sawSend := true
    | .reply r =>
        let some cfg := cfgOpt | throw s!"line {r.line}: reply before config row"
        let some tr := flows.get? r.flowId
          | throw s!"line {r.line}: unknown spray flow {r.flowId}"
        require r.line (r.timeNs ≥ tr.lastTimeNs) s!"non-monotone timestamp on flow {r.flowId}"
        let some (choice, rank) := sent.get? (r.flowId, r.ordinal)
          | throw s!"line {r.line}: no matching send on flow {r.flowId} ord {r.ordinal}"
        require r.line (r.choice == choice && r.rank == rank)
          s!"reply differs from send on flow {r.flowId} ord {r.ordinal}"
        let some path :=
            cfg.fabric.feedbackSwitchPath cfg.config.mode cfg.seed tr.flowKey tr.srcSw tr.dstSw choice
          | throw s!"line {r.line}: invalid reply path"
        require r.line (r.switchPath == path)
          s!"reply switch path mismatch on flow {r.flowId} ord {r.ordinal}"
        sent := sent.erase (r.flowId, r.ordinal)
        flows := flows.insert r.flowId { tr with lastTimeNs := r.timeNs }
  if cfgOpt.isNone then throw "spray trace missing config row"
  if !sawSend then throw "spray trace missing send rows"
  pure ()

end LeanGuard.Days.MechanismEventLog.SprayLog
