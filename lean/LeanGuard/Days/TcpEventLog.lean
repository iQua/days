import Std

import LeanGuard.Shared.Check
import LeanGuard.Shared.Coverage
import LeanGuard.Shared.Csv
import LeanGuard.Shared.Key
import LeanGuard.Shared.TraceSpec

namespace LeanGuard.Days.TcpEventLog

open LeanGuard.Shared

def scale : Nat := 1000000000
def maxCubicWindow : Nat := 2000000 * scale
def maxU64 : Nat := 18446744073709551615
def maxU16 : Nat := 65535

inductive Kind | newAck | duplicateAck | timeout
deriving DecidableEq, Repr

inductive Algorithm | reno | cubic
deriving DecidableEq, Repr

inductive Phase | slowStart | congestionAvoidance | fastRecovery
deriving DecidableEq, Repr

structure Snapshot where
  phase : Phase
  cwndBytes : Nat
  ssthreshBytes : Nat
  duplicateAcks : Nat
  recoveryHigh : Nat
  -- Reno counts bytes. RFC 9438 v1 stores W_est in nanosegments here.
  caCredit : Nat
  cwndScaled : Nat
  ssthreshScaled : Nat
  wMaxScaled : Nat
  wLastMaxScaled : Nat  -- cwnd_prior, before fast convergence
  epochStartNs : Option Nat
  srttNs : Nat
  kNs : Nat
deriving DecidableEq, Repr

structure Row where
  timeNs : Nat
  eventPhase : Nat
  eventOriginNode : Nat
  eventOriginSequence : Nat
  kind : Kind
  nodeId : Nat
  flowId : Nat
  algorithm : Algorithm
  mssBytes : Nat
  ackedBytes : Option Nat
  rttNs : Option Nat
  flightBytes : Nat
  acknowledgment : Option Nat
  recoveryHighInput : Option Nat
  before : Snapshot
  after : Snapshot
  srcLine : Nat
deriving DecidableEq, Repr

structure CanonicalEventKey where
  timeNs : Nat
  phase : Nat
  originNode : Nat
  originSequence : Nat
deriving DecidableEq, Repr

def key (r : Row) : CanonicalEventKey :=
  { timeNs := r.timeNs, phase := r.eventPhase, originNode := r.eventOriginNode,
    originSequence := r.eventOriginSequence }

def eventKeyLt (a b : CanonicalEventKey) : Bool :=
  decide (a.timeNs < b.timeNs ∨
    (a.timeNs = b.timeNs ∧ (a.phase < b.phase ∨
      (a.phase = b.phase ∧ (a.originNode < b.originNode ∨
        (a.originNode = b.originNode ∧ a.originSequence < b.originSequence))))))

def canonicalizeTcpRows (rows : List Row) : Except String (List Row) := do
  let rec checkKeys : List Row → Except String Unit
    | [] => pure ()
    | [_] => pure ()
    | a :: b :: rest => do
        if decide (key a = key b) then
          throw (s!"duplicate canonical EventKey at lines {a.srcLine} and {b.srcLine}: " ++
            s!"(time_ns={a.timeNs}, phase={a.eventPhase}, origin_node={a.eventOriginNode}, " ++
            s!"origin_sequence={a.eventOriginSequence})")
        require b.srcLine (eventKeyLt (key a) (key b)) "canonical EventKey order violated"
        checkKeys (b :: rest)
  checkKeys rows
  pure rows

def parseBoundedNat (name : String) (upper : Nat) (value : String) : Except String Nat := do
  let parsed ← parseNat value
  if parsed <= upper then pure parsed
  else throw s!"{name} exceeds its fixed-width domain"

def parseU64 (name : String) : String → Except String Nat := parseBoundedNat name maxU64
def parseU16 (name : String) : String → Except String Nat := parseBoundedNat name maxU16

def parseKind : String → Except String Kind
  | "new_ack" => pure .newAck
  | "duplicate_ack" => pure .duplicateAck
  | "timeout" => pure .timeout
  | other => throw s!"invalid TCP transition kind: {other}"

def parseAlgorithm : String → Except String Algorithm
  | "Reno" => pure .reno
  | "CUBIC" => pure .cubic
  | other => throw s!"invalid TCP algorithm: {other}"

def parsePhase : String → Except String Phase
  | "slow_start" => pure .slowStart
  | "congestion_avoidance" => pure .congestionAvoidance
  | "fast_recovery" => pure .fastRecovery
  | other => throw s!"invalid TCP phase: {other}"

def readSnapshot (get : String → Except String String) : Except String Snapshot := do
  let n := fun name => do parseU64 name (← get name)
  return ⟨← parsePhase (← get "phase"), ← n "cwnd_bytes", ← n "ssthresh_bytes",
    ← n "dupacks", ← n "recovery_high", ← n "ca_credit", ← n "cwnd_scaled",
    ← n "ssthresh_scaled", ← n "w_max_scaled", ← n "w_last_max_scaled",
    ← parseOpt (parseU64 "epoch_ns") (← get "epoch_ns"), ← n "srtt_ns", ← n "k_ns"⟩

def parseRow (lineNo : Nat) (idx : Std.HashMap String Nat) (fields : Array String) :
    Except String Row := do
  let result : Except String Row := do
    pure {
      timeNs := ← parseU64 "time_ns" (← getField idx fields "time_ns")
      eventPhase := ← parseU16 "event_phase" (← getField idx fields "event_phase")
      eventOriginNode := ← parseU64 "event_origin_node" (← getField idx fields "event_origin_node")
      eventOriginSequence := ← parseU64 "event_origin_sequence" (← getField idx fields "event_origin_sequence")
      kind := ← parseKind (← getField idx fields "kind")
      nodeId := ← parseU64 "node_id" (← getField idx fields "node_id")
      flowId := ← parseU64 "flow_id" (← getField idx fields "flow_id")
      algorithm := ← parseAlgorithm (← getField idx fields "algorithm")
      mssBytes := ← parseU64 "mss_bytes" (← getField idx fields "mss_bytes")
      ackedBytes := ← parseOpt (parseU64 "acked_bytes") (← getField idx fields "acked_bytes")
      rttNs := ← parseOpt (parseU64 "rtt_ns") (← getField idx fields "rtt_ns")
      flightBytes := ← parseU64 "flight_bytes" (← getField idx fields "flight_bytes")
      acknowledgment := ← parseOpt (parseU64 "acknowledgment") (← getField idx fields "acknowledgment")
      recoveryHighInput := ← parseOpt (parseU64 "recovery_high_input") (← getField idx fields "recovery_high_input")
      before := ← readSnapshot fun name => getField idx fields s!"before_{name}"
      after := ← readSnapshot fun name => getField idx fields s!"after_{name}"
      srcLine := lineNo }
  match result with
  | .ok row => pure row
  | .error error => throw s!"line {lineNo}: {error}"

def parseCsv (content : String) (allowEmpty := false) : Except String (List Row) :=
  parseCsvRows content
    ["time_ns", "event_phase", "event_origin_node", "event_origin_sequence", "kind", "node_id",
     "flow_id", "algorithm", "mss_bytes", "acked_bytes", "rtt_ns", "flight_bytes",
     "acknowledgment", "recovery_high_input", "before_phase", "before_cwnd_bytes",
     "before_ssthresh_bytes", "before_dupacks", "before_recovery_high", "before_ca_credit",
     "before_cwnd_scaled", "before_ssthresh_scaled", "before_w_max_scaled",
     "before_w_last_max_scaled", "before_epoch_ns", "before_srtt_ns", "before_k_ns",
     "after_phase", "after_cwnd_bytes", "after_ssthresh_bytes", "after_dupacks",
     "after_recovery_high", "after_ca_credit", "after_cwnd_scaled", "after_ssthresh_scaled",
     "after_w_max_scaled", "after_w_last_max_scaled", "after_epoch_ns", "after_srtt_ns",
     "after_k_ns"]
    parseRow allowEmpty

def saturatingU64 (value : Nat) : Nat := min value maxU64
def saturatingAdd (left right : Nat) : Nat := saturatingU64 (left + right)
def saturatingMul (left right : Nat) : Nat := saturatingU64 (left * right)
def saturatingSucc (value : Nat) : Nat := saturatingAdd value 1
def encodedEpoch (value : Nat) : Option Nat := if value = maxU64 then none else some value

def bytesToScaled (bytes mss : Nat) : Nat := saturatingU64 (bytes * scale / mss)
def scaledToBytes (window mss : Nat) : Nat := saturatingU64 (window * mss / scale)

def checkSnapshotShape (lineNo : Nat) (algorithm : Algorithm) (mss : Nat) (s : Snapshot) :
    Except String Unit := do
  require lineNo (mss > 0) "mss_bytes must be positive"
  let values := [s.cwndBytes, s.ssthreshBytes, s.duplicateAcks, s.recoveryHigh,
    s.caCredit, s.cwndScaled, s.ssthreshScaled, s.wMaxScaled, s.wLastMaxScaled, s.srttNs, s.kNs]
  require lineNo (values.all (· <= maxU64)) "snapshot exceeds the fixed u64 state domain"
  require lineNo (s.epochStartNs.all (· < maxU64))
    "snapshot epoch uses or exceeds Rust's reserved u64::MAX sentinel"
  match algorithm with
  | .reno =>
      require lineNo (s.cwndScaled = bytesToScaled s.cwndBytes mss)
        "Reno cwnd byte/scaled projections disagree"
      require lineNo (s.ssthreshScaled = bytesToScaled s.ssthreshBytes mss)
        "Reno threshold byte/scaled projections disagree"
      require lineNo (s.wMaxScaled = 0 && s.wLastMaxScaled = 0 && s.epochStartNs = none
        && s.srttNs = 0 && s.kNs = 0) "Reno row contains CUBIC-only state"
  | .cubic =>
      require lineNo (s.cwndBytes = scaledToBytes s.cwndScaled mss)
        "CUBIC cwnd byte/scaled projections disagree"
      require lineNo (s.ssthreshBytes = scaledToBytes s.ssthreshScaled mss)
        "CUBIC threshold byte/scaled projections disagree"
      require lineNo (s.caCredit <= maxCubicWindow) "CUBIC W_est exceeds the window limit"

def initialSnapshot (algorithm : Algorithm) (mss : Nat) : Snapshot :=
  match algorithm with
  | .reno =>
      let window := saturatingMul 2 mss
      { phase := if window >= 65535 then .congestionAvoidance else .slowStart,
        cwndBytes := window, ssthreshBytes := 65535,
        duplicateAcks := 0, recoveryHigh := 0, caCredit := 0,
        cwndScaled := bytesToScaled window mss,
        ssthreshScaled := bytesToScaled 65535 mss, wMaxScaled := 0,
        wLastMaxScaled := 0, epochStartNs := none, srttNs := 0, kNs := 0 }
  | .cubic =>
      let threshold := bytesToScaled 65535 mss
      { phase := if scale >= threshold then .congestionAvoidance else .slowStart,
        cwndBytes := mss,
        ssthreshBytes := scaledToBytes threshold mss,
        duplicateAcks := 0, recoveryHigh := 0, caCredit := 0,
        cwndScaled := scale, ssthreshScaled := threshold,
        wMaxScaled := 0, wLastMaxScaled := 0,
        epochStartNs := none, srttNs := 0, kNs := 0 }

def consumeRenoCredit (cwnd credit mss : Nat) : Nat × Nat :=
  if credit < max cwnd 1 then (cwnd, credit)
  else consumeRenoCredit (saturatingAdd cwnd mss) (credit - max cwnd 1) mss
termination_by credit decreasing_by omega

-- recover is the exclusive end of the flight. Equality ends NewReno recovery
-- but another loss cannot trigger fast retransmit until ACK advances past it.
def onProgress (b : Snapshot) (ack : Nat) : Snapshot :=
  { b with duplicateAcks := 0, recoveryHigh := if ack > b.recoveryHigh then 0 else b.recoveryHigh }

def fullAck (b : Snapshot) (ack : Nat) : Bool :=
  b.recoveryHigh != 0 && ack >= b.recoveryHigh

def enterRecovery (b : Snapshot) (dup : Nat) : Bool :=
  b.phase != .fastRecovery && dup == 3 && b.recoveryHigh == 0

def partialWindow (window acked smss : Nat) : Nat :=
  let debit := if acked >= smss then acked - smss else acked
  max smss (window - debit)

-- The third duplicate and every expiry cut from at most the uninflated
-- window. Only expiry can hold a previous threshold and CUBIC prior.
def expiryWindows (phase : Phase) (recover flight high cwnd threshold one prior : Nat)
    (bytes cut : Nat → Nat) : Nat × Nat :=
  let below := high - flight < recover
  if below ∧ phase = .slowStart ∧ cwnd = one then (threshold, prior)
  else
    let window := if phase = .fastRecovery then threshold else cwnd
    let reduced := cut (min flight (bytes window))
    (if phase = .fastRecovery ∨ below then min threshold reduced else reduced, window)

def renoThreshold (mss flight : Nat) : Nat :=
  max (flight / 2) (saturatingMul 2 mss)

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
        let threshold := renoThreshold r.mssBytes (min r.flightBytes b.cwndBytes)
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
      let threshold := (expiryWindows b.phase b.recoveryHigh r.flightBytes recoveryHigh
        b.cwndBytes b.ssthreshBytes r.mssBytes 0 id (renoThreshold r.mssBytes)).1
      pure { b with
        phase := Phase.slowStart
        cwndBytes := r.mssBytes
        ssthreshBytes := threshold
        duplicateAcks := 0
        recoveryHigh := recoveryHigh
        caCredit := 0
        cwndScaled := scale
        ssthreshScaled := bytesToScaled threshold r.mssBytes }

def updatedSrtt (before sample : Nat) : Nat :=
  if before = 0 then max sample 1
  else saturatingU64 ((before * 7 + max sample 1) / 8)

-- RFC 9438 Figure 2 in ns and nanosegments. Check the supplied integer
-- against both sides of the floor, independently of the executor's root finder.
def startCubicEpoch (r : Row) (s : Snapshot) : Except String Snapshot := do
  let wMax := if s.wMaxScaled = 0 then s.cwndScaled else s.wMaxScaled
  let radicand := (wMax - s.cwndScaled) * 2500000000000000000
  let k := r.after.kNs
  require r.srcLine (k ^ 3 <= radicand && (k + 1) ^ 3 > radicand)
    "CUBIC K is not the floor cube root of its exact fixed-point radicand"
  pure { s with
    phase := .congestionAvoidance
    epochStartNs := encodedEpoch r.timeNs
    wMaxScaled := wMax
    wLastMaxScaled := if s.wLastMaxScaled = 0 then s.cwndScaled else s.wLastMaxScaled
    caCredit := s.cwndScaled
    kNs := k }

def cubicWindow (wMaxScaled kNs elapsedNs : Nat) : Nat :=
  let distance := if elapsedNs < kNs then kNs - elapsedNs else elapsedNs - kNs
  let magnitude := saturatingU64 (distance ^ 3 * 2 / 5000000000000000000)
  if elapsedNs < kNs then max scale (wMaxScaled - magnitude)
  else min maxCubicWindow (max scale (saturatingAdd wMaxScaled magnitude))

def tcpFriendlyWindow (s : Snapshot) (ackedScaled : Nat) : Nat :=
  let (num, den) := if s.caCredit < s.wLastMaxScaled then (9, 17) else (1, 1)
  let increment := ackedScaled * scale * num / (max s.cwndScaled scale * den)
  min maxCubicWindow (s.caCredit + increment)

def cubicAckStep (cwnd rawTarget : Nat) : Nat :=
  let target := min (cwnd + cwnd / 2) (max cwnd rawTarget)
  min maxCubicWindow (cwnd + (target - cwnd) * scale / max cwnd scale)

def cubicThreshold (mss bytes : Nat) : Nat :=
  let flight := min (bytesToScaled bytes mss) maxCubicWindow
  max (flight * 7 / 10) (2 * scale)

def setCubicWindow (s : Snapshot) (mss window threshold : Nat) : Snapshot :=
  { s with
    cwndScaled := window
    ssthreshScaled := threshold
    cwndBytes := scaledToBytes window mss
    ssthreshBytes := scaledToBytes threshold mss }

def checkCubic (r : Row) : Except String Unit := do
  let b := r.before
  let a := r.after
  match r.kind with
  | .newAck =>
      let acked ← requireSome r.srcLine "acked_bytes" r.ackedBytes
      let rtt ← requireSome r.srcLine "rtt_ns" r.rttNs
      let acknowledgment ← requireSome r.srcLine "acknowledgment" r.acknowledgment
      require r.srcLine (acked > 0 && rtt > 0) "new ACK requires positive byte and RTT inputs"
      let s := { (onProgress b acknowledgment) with srttNs := updatedSrtt b.srttNs rtt }
      let ackedScaled := bytesToScaled acked r.mssBytes
      match b.phase with
      | .slowStart =>
          let window := min (b.cwndScaled + min scale ackedScaled) maxCubicWindow
          let next := setCubicWindow s r.mssBytes window b.ssthreshScaled
          let expected ← if window >= b.ssthreshScaled then startCubicEpoch r next else pure next
          require r.srcLine (a = expected) "CUBIC slow-start transition mismatch"
      | .congestionAvoidance =>
          let epoch ← if s.epochStartNs.isNone then startCubicEpoch r s else pure s
          let elapsed := r.timeNs - epoch.epochStartNs.getD r.timeNs
          let cubic := cubicWindow epoch.wMaxScaled epoch.kNs
          let friendly := tcpFriendlyWindow epoch ackedScaled
          let window := if cubic elapsed < friendly then max b.cwndScaled friendly else
            cubicAckStep b.cwndScaled (cubic (saturatingAdd elapsed epoch.srttNs))
          let expected := setCubicWindow { epoch with caCredit := friendly }
            r.mssBytes window b.ssthreshScaled
          require r.srcLine (a = expected) "CUBIC congestion-avoidance transition mismatch"
      | .fastRecovery =>
          let full := fullAck b acknowledgment
          let window := if full then b.ssthreshScaled else partialWindow b.cwndScaled ackedScaled scale
          let next := setCubicWindow s r.mssBytes window b.ssthreshScaled
          let expected ← if full then startCubicEpoch r next else pure next
          require r.srcLine (a = expected) "CUBIC recovery ACK transition mismatch"
  | .duplicateAck =>
      let recoveryHigh ← requireSome r.srcLine "recovery_high_input" r.recoveryHighInput
      let dup := saturatingSucc b.duplicateAcks
      if enterRecovery b dup then
        let threshold := cubicThreshold r.mssBytes (min r.flightBytes b.cwndBytes)
        let window := min (threshold + 3 * scale) maxCubicWindow
        let wMax := if b.cwndScaled < b.wMaxScaled then b.cwndScaled * 17 / 20 else b.cwndScaled
        let expected := setCubicWindow
          { b with
            phase := .fastRecovery
            duplicateAcks := dup
            recoveryHigh := recoveryHigh
            wMaxScaled := wMax
            wLastMaxScaled := b.cwndScaled
            caCredit := 0
            epochStartNs := none
            kNs := 0 }
          r.mssBytes window threshold
        require r.srcLine (a = expected) "CUBIC fast-retransmit transition mismatch"
      else if b.phase = .fastRecovery then
        let window := min (b.cwndScaled + scale) maxCubicWindow
        let expected := setCubicWindow { b with duplicateAcks := dup }
          r.mssBytes window b.ssthreshScaled
        require r.srcLine (a = expected) "CUBIC recovery inflation mismatch"
      else
        require r.srcLine (a = { b with duplicateAcks := dup })
          "CUBIC duplicate ACK transition mismatch"
  | .timeout =>
      let recoveryHigh ← requireSome r.srcLine "recovery_high_input" r.recoveryHighInput
      let windows := expiryWindows b.phase b.recoveryHigh r.flightBytes recoveryHigh
        b.cwndScaled b.ssthreshScaled scale b.wLastMaxScaled
        (fun w => scaledToBytes w r.mssBytes) (cubicThreshold r.mssBytes)
      let expected := setCubicWindow
        { b with
          phase := .slowStart
          duplicateAcks := 0
          recoveryHigh := recoveryHigh
          wMaxScaled := 0
          wLastMaxScaled := windows.2
          caCredit := 0
          epochStartNs := none
          kNs := 0 }
        r.mssBytes scale windows.1
      require r.srcLine (a = expected) "CUBIC timeout transition mismatch"

structure FlowState where
  owner : Nat
  algorithm : Algorithm
  mssBytes : Nat
  snapshot : Snapshot
deriving Repr

structure ReplayState where
  flows : Std.HashMap Nat FlowState := ∅
  lastKey : Option CanonicalEventKey := none
deriving Repr

def checkRowDomain (r : Row) : Except String Unit := do
  let values := [r.timeNs, r.eventOriginNode, r.eventOriginSequence, r.nodeId, r.flowId,
    r.mssBytes, r.flightBytes]
  require r.srcLine (values.all (· <= maxU64)) "row exceeds the fixed u64 domain"
  require r.srcLine (r.flightBytes > 0) "TCP transition without outstanding data"
  if r.kind == .newAck then
    let sample ← requireSome r.srcLine "rtt_ns" r.rttNs
    let acked ← requireSome r.srcLine "acked_bytes" r.ackedBytes
    require r.srcLine (sample > 0 && sample ≤ r.timeNs && acked > 0 && acked ≤ r.flightBytes &&
      r.eventPhase == 0 && r.recoveryHighInput.isNone) "invalid ACK phase, RTT or byte count"
  else
    require r.srcLine (r.rttNs.isNone && r.ackedBytes.isNone && r.acknowledgment.isNone &&
      r.timeNs > 0 && r.recoveryHighInput.any (· ≥ r.flightBytes)) "invalid loss inputs"
    require r.srcLine (if r.kind == .timeout then r.eventPhase == 1 && r.eventOriginNode == r.nodeId
      else r.eventPhase == 0) "invalid TCP trigger phase or timer owner"
  require r.srcLine (r.ackedBytes.all (· <= maxU64)) "acked_bytes exceeds the fixed u64 domain"
  require r.srcLine (r.rttNs.all (· <= maxU64)) "rtt_ns exceeds the fixed u64 domain"
  require r.srcLine (r.acknowledgment.all (· <= maxU64))
    "acknowledgment exceeds the fixed u64 domain"
  require r.srcLine (r.recoveryHighInput.all (· <= maxU64))
    "recovery_high_input exceeds the fixed u64 domain"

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

def recordCover (cov : CoverageState) (r : Row) : CoverageState :=
  let base := match r.algorithm, r.kind with
    | .reno, .newAck => "reno_new_ack"
    | .reno, .duplicateAck => "reno_duplicate_ack"
    | .reno, .timeout => "reno_timeout"
    | .cubic, .newAck => if r.before.phase = .congestionAvoidance
        then "cubic_ca_exact" else "cubic_new_ack_exact"
    | .cubic, .duplicateAck => "cubic_duplicate_ack"
    | .cubic, .timeout => "cubic_timeout"
  let cov := covHit (covTick cov) base
  let cov := match r.algorithm, r.kind with
    | .reno, .duplicateAck =>
        if r.before.phase = .fastRecovery then covHit cov "reno_recovery_inflation"
        else if r.after.phase = .fastRecovery then covHit cov "reno_fast_recovery_enter"
        else cov
    | .cubic, .duplicateAck =>
        if r.before.phase = .fastRecovery then covHit cov "cubic_recovery_inflation"
        else if r.after.phase = .fastRecovery then covHit cov "cubic_fast_recovery_enter"
        else cov
    | .cubic, .newAck =>
        if r.before.epochStartNs.isNone && r.after.phase = .congestionAvoidance then
          covHit cov "cubic_k_checked"
        else cov
    | _, _ => cov
  match r.algorithm, r.kind, r.before.phase, r.acknowledgment with
  | .reno, .newAck, .fastRecovery, some acknowledgment =>
      if fullAck r.before acknowledgment then covHit cov "reno_recovery_full_ack"
      else covHit cov "reno_recovery_partial_ack"
  | .cubic, .newAck, .fastRecovery, some acknowledgment =>
      if fullAck r.before acknowledgment then covHit cov "cubic_recovery_full_ack"
      else covHit cov "cubic_recovery_partial_ack"
  | _, _, _, _ => cov

def traceSpec : TraceSpec :=
  { Row := Row, State := ReplayState, init := {}, step := stepRow }

def observeCoverage (cov : CoverageState) (_ : ReplayState) (r : Row) : CoverageState :=
  recordCover cov r

def replayCanonicalRowsWithCoverage (rows : List Row) (cov : CoverageState) :=
  TraceSpec.replayWithObserverM traceSpec observeCoverage traceSpec.init rows cov

theorem replayCanonicalRowsWithCoverage_sound {rows : List Row} {cov : CoverageState}
    {s : ReplayState} {cov' : CoverageState} :
    replayCanonicalRowsWithCoverage rows cov = .ok (s, cov') →
      TraceSpec.Replay traceSpec traceSpec.init rows s := by
  intro h
  exact TraceSpec.replayWithObserverM_sound traceSpec observeCoverage h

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

theorem checkRowsWithCoverage_sound {rows : List Row} {coverage : CoverageState} :
    checkRowsWithCoverage rows = .ok coverage →
      ∃ sorted state,
        canonicalizeTcpRows rows = .ok sorted ∧
        TraceSpec.Replay traceSpec traceSpec.init sorted state := by
  intro h
  unfold checkRowsWithCoverage at h
  cases hcanon : canonicalizeTcpRows rows with
  | error error => simp [hcanon] at h
  | ok sorted =>
      simp [hcanon] at h
      cases hrun : replayCanonicalRowsWithCoverage sorted {} with
      | error error => simp [hrun] at h
      | ok pair =>
          rcases pair with ⟨state, coverage'⟩
          simp [hrun] at h
          exact ⟨sorted, state, rfl, replayCanonicalRowsWithCoverage_sound hrun⟩

def checkRows (rows : List Row) : Except String Unit := do
  match checkRowsWithCoverage rows with
  | .ok _ => pure ()
  | .error (error, _) => throw error

end LeanGuard.Days.TcpEventLog
