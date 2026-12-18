-- Reproduced by Proof/Tcp/reference.sh. See the original checker for comments.
import LeanGuard.Days.TcpEventLog

namespace TcpProof.Total

open LeanGuard.Shared LeanGuard.Days.TcpEventLog

def consumeRenoCredit (cwnd credit mss : Nat) : Nat × Nat :=
  if credit < max cwnd 1 then (cwnd, credit)
  else consumeRenoCredit (saturatingAdd cwnd mss) (credit - max cwnd 1) mss
termination_by credit
decreasing_by omega

def renoExpected (r : Row) : Except String Snapshot := do
  let b := r.before
  match r.kind with
  | .newAck =>
      let acked ← requireSome r.srcLine "acked_bytes" r.ackedBytes
      let acknowledgment ← requireSome r.srcLine "acknowledgment" r.acknowledgment
      let s := onProgress b acknowledgment
      let next :=
        match b.phase with
        | .slowStart =>
            let window := saturatingAdd b.cwndBytes (min r.mssBytes acked)
            if window >= b.ssthreshBytes then
              { s with phase := .congestionAvoidance, cwndBytes := b.ssthreshBytes, caCredit := 0 }
            else { s with cwndBytes := window }
        | .congestionAvoidance =>
            let (window, credit) := consumeRenoCredit b.cwndBytes
              (saturatingAdd b.caCredit acked) r.mssBytes
            { s with cwndBytes := window, caCredit := credit }
        | .fastRecovery =>
            if fullAck b acknowledgment then
              { s with phase := .congestionAvoidance, cwndBytes := b.ssthreshBytes, caCredit := 0 }
            else { s with cwndBytes := partialWindow b.cwndBytes acked r.mssBytes }
      pure { next with cwndScaled := bytesToScaled next.cwndBytes r.mssBytes }
  | .duplicateAck =>
      let recoveryHigh ← requireSome r.srcLine "recovery_high_input" r.recoveryHighInput
      let dup := saturatingSucc b.duplicateAcks
      if enterRecovery b dup then
        let threshold := max (r.flightBytes / 2) (saturatingMul 2 r.mssBytes)
        let cwnd := saturatingAdd threshold (saturatingMul 3 r.mssBytes)
        pure { b with
          phase := Phase.fastRecovery
          cwndBytes := cwnd
          ssthreshBytes := threshold
          duplicateAcks := dup
          recoveryHigh := recoveryHigh
          caCredit := 0
          cwndScaled := bytesToScaled cwnd r.mssBytes
          ssthreshScaled := bytesToScaled threshold r.mssBytes }
      else if b.phase = .fastRecovery then
        let cwnd := saturatingAdd b.cwndBytes r.mssBytes
        pure { b with
          cwndBytes := cwnd
          duplicateAcks := dup
          cwndScaled := bytesToScaled cwnd r.mssBytes }
      else pure { b with duplicateAcks := dup }
  | .timeout =>
      let recoveryHigh ← requireSome r.srcLine "recovery_high_input" r.recoveryHighInput
      let threshold := max (r.flightBytes / 2) (saturatingMul 2 r.mssBytes)
      pure { b with
        phase := Phase.slowStart
        cwndBytes := r.mssBytes
        ssthreshBytes := threshold
        duplicateAcks := 0
        recoveryHigh := recoveryHigh
        caCredit := 0
        cwndScaled := scale
        ssthreshScaled := bytesToScaled threshold r.mssBytes }

def stepRow (s : ReplayState) (r : Row) : Except String ReplayState := do
  match s.lastKey with
  | none => pure ()
  | some previous =>
      require r.srcLine (eventKeyLt previous (key r)) "global canonical EventKey went backwards"
  checkRowDomain r
  checkSnapshotShape r.srcLine r.algorithm r.mssBytes r.before
  checkSnapshotShape r.srcLine r.algorithm r.mssBytes r.after
  match s.flows.get? r.flowId with
  | none => do
      require r.srcLine (r.before = initialSnapshot r.algorithm r.mssBytes)
        "first row does not start at the algorithm's initial state"
  | some previous => do
      require r.srcLine (previous.owner == r.nodeId) "TCP flow changed sender"
      require r.srcLine (previous.algorithm = r.algorithm && previous.mssBytes = r.mssBytes)
        "algorithm or MSS changed within a flow"
      require r.srcLine (previous.snapshot = r.before) "TCP state continuity mismatch"
  match r.algorithm with
  | .reno =>
      let expected ← renoExpected r
      require r.srcLine (r.after = expected) "Reno transition mismatch"
  | .cubic => checkCubic r
  let next : FlowState := ⟨r.nodeId, r.algorithm, r.mssBytes, r.after⟩
  pure { flows := s.flows.insert r.flowId next, lastKey := some (key r) }

def traceSpec : TraceSpec :=
  { Row := Row, State := ReplayState, init := {}, step := stepRow }

def replayCanonicalRowsWithCoverage (rows : List Row) (cov : CoverageState) :=
  TraceSpec.replayWithObserverM traceSpec observeCoverage traceSpec.init rows cov

theorem replayCanonicalRowsWithCoverage_agrees (rows : List Row) (cov : CoverageState) :
    Except.mapError Prod.fst ((replayCanonicalRowsWithCoverage rows cov).map Prod.fst) =
      TraceSpec.replayM traceSpec traceSpec.init rows :=
  TraceSpec.replayWithObserverM_agrees traceSpec observeCoverage traceSpec.init rows cov

def checkRowsWithCoverage (rows : List Row) : CheckOutcome :=
  match canonicalizeTcpRows rows with
  | .error error => .error (error, {})
  | .ok sorted =>
      match replayCanonicalRowsWithCoverage sorted {} with
      | .ok (_, coverage) => .ok coverage
      | .error error => .error error

def checkRows (rows : List Row) : Except String Unit := do
  match checkRowsWithCoverage rows with
  | .ok _ => pure ()
  | .error (error, _) => throw error

end TcpProof.Total
