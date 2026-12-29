import Proof.Tcp.Host
import LeanGuard.Days.TcpEventLog

/-!
# The controller log

The projection to LeanGuard is for *fresh* traces. The checker insists on
initialization on first sight of a flow. In particular a recovery threshold
was produced by loss, and a row cannot come from an imported event at time
zero. The byte, window and RTT statements below use the checker's own
functions. Neither CSV parsing nor log ordering is a TCP transition.
-/

namespace TcpProof.Guard

open TcpSpec TcpHost LeanGuard.Shared LeanGuard.Days.TcpEventLog

def phase : TcpSpec.Phase → LeanGuard.Days.TcpEventLog.Phase
  | .slowStart => .slowStart
  | .avoidance => .congestionAvoidance
  | .recovery => .fastRecovery

def row (r : Row) : Input → Row
  | .progress bytes sample flight ack _ =>
    { r with
      kind := .newAck, ackedBytes := some bytes, rttNs := some sample,
      flightBytes := flight, acknowledgment := some ack, recoveryHighInput := none }
  | .duplicate flight high =>
    { r with
      kind := .duplicateAck, ackedBytes := none, rttNs := none,
      flightBytes := flight, acknowledgment := none, recoveryHighInput := some high }
  | .expiry flight high =>
    { r with
      kind := .timeout, ackedBytes := none, rttNs := none,
      flightBytes := flight, acknowledgment := none, recoveryHighInput := some high }

/-- The event key and flow columns supplied by the log writer. -/
structure Columns (r : Row) : Prop where
  instant : 0 < r.timeNs
  fits : r.timeNs ≤ word
  owner : r.nodeId ≤ word
  origin : r.eventOriginNode ≤ word
  index : r.eventOriginSequence ≤ word
  flow : r.flowId ≤ word
  mss : r.mssBytes ≤ word

theorem ack_domain {r : Row} (hr : Columns r) (hp : r.eventPhase = 0)
    {una nxt ack echo : ℕ} {ece : Bool} (hn : nxt ≤ word) {i : Input}
    (h : feedback una nxt ack r.timeNs echo ece = some i) :
    checkRowDomain (row r i) = .ok () := by
  obtain ⟨pos, t, u, o, k, f, m⟩ := hr
  simp only [feedback] at h
  split_ifs at h <;> cases h
  · have ed : min ack nxt ≤ word := by omega
    have fl : nxt - una ≤ word := by omega
    have fp : 0 < nxt - una := by omega
    have ab : min ack nxt - una ≤ word := by omega
    have ap : 0 < min ack nxt - una := by omega
    have af : min ack nxt - una ≤ nxt - una := by omega
    have sp : 0 < max (r.timeNs - echo) 1 := by omega
    have st : max (r.timeNs - echo) 1 ≤ r.timeNs := by omega
    have sw : max (r.timeNs - echo) 1 ≤ word := by omega
    simp [checkRowDomain, row, requireSome, require, show maxU64 = word by rfl,
      t, u, o, k, f, m, ed, fl, fp, ab, ap, af, sp, st, sw, hp, Option.all]
    rfl
  · have fl : nxt - una ≤ word := by omega
    have fp : 0 < nxt - una := by omega
    simp [checkRowDomain, row, require, show maxU64 = word by rfl,
      t, u, o, k, f, m, fl, fp, pos, hn, hp, Option.all, Option.any]
    rfl

theorem expiry_domain {r : Row} (hr : Columns r) (hp : r.eventPhase = 1)
    (ho : r.eventOriginNode = r.nodeId) {una nxt : ℕ} (live : una < nxt) (hn : nxt ≤ word) :
    checkRowDomain (row r (.expiry (nxt - una) nxt)) = .ok () := by
  obtain ⟨pos, t, u, _, k, f, m⟩ := hr
  have fl : nxt - una ≤ word := by omega
  have fp : 0 < nxt - una := by omega
  simp [checkRowDomain, row, require, show maxU64 = word by rfl,
    t, u, ho, k, f, m, fl, fp, pos, hn, hp, Option.all, Option.any]
  rfl

theorem credit (w c m : ℕ) : consumeRenoCredit w c m = count m w c := by
  rw [consumeRenoCredit, count]
  split
  · rfl
  · exact credit _ _ m
termination_by c
decreasing_by omega

theorem pass (high ack : ℕ) :
    (if ack > high then 0 else high) = passed high ack := by
  unfold passed
  split_ifs <;> omega

theorem debit (w a m : ℕ) : partialWindow w a m = deflate w a m := by
  unfold partialWindow deflate
  split_ifs <;> rfl

theorem convert_self {m : ℕ} (h : 0 < m) : bytesToScaled m m = scale := by
  unfold bytesToScaled saturatingU64
  rw [Nat.mul_div_cancel_left _ h]
  rfl

def reno (s : Reno) : Snapshot :=
  ⟨phase s.phase, s.cwnd, s.ssthresh, s.dupacks, s.recover, s.counted,
    bytesToScaled s.cwnd s.smss, bytesToScaled s.ssthresh s.smss, 0, 0, none, 0, 0⟩

abbrev cubic (s : Cubic) : Snapshot :=
  ⟨phase s.phase, scaledToBytes s.cwnd s.smss, scaledToBytes s.ssthresh s.smss, s.dupacks,
    s.recover, s.west, s.cwnd, s.ssthresh, s.wmax, s.prior, encodedEpoch s.epoch, s.srtt, s.k⟩

theorem phase_entry (x y : ℕ) : phase (entry x y) =
    if x ≥ y then .congestionAvoidance else .slowStart := by
  unfold entry
  by_cases h : x < y
  · rw [ite_eq_left h, ite_eq_right (not_le.mpr h)]; rfl
  · rw [ite_eq_right h, ite_eq_left (le_of_not_gt h)]; rfl

theorem reno_initial (m : ℕ) : initialSnapshot .reno m = reno (Reno.initial m) := by
  simp only [reno, Reno.initial, initialSnapshot, phase_entry, initialSsthresh,
    show saturatingMul 2 m = sat (2 * m) by rfl]

theorem cubic_initial {m : ℕ} (hm : m ≤ word) :
    initialSnapshot .cubic m = cubic (Cubic.initial m) := by
  have b : scaledToBytes seg m = m := by
    change min (seg * m / seg) word = m
    rw [Nat.mul_div_cancel_left _ (by decide : 0 < seg), min_eq_left hm]
  simp only [cubic, Cubic.initial, initialSnapshot, phase_entry, initialSsthresh,
    show bytesToScaled 65535 m = toSeg 65535 m by rfl, show scale = seg by rfl, b]
  rfl

theorem reno_new (s : Reno) (r : Row) (a sample flight ack : ℕ) (ece : Bool)
    (h : s.phase = .recovery → s.smss ≤ s.ssthresh) :
    renoExpected (row { r with mssBytes := s.smss, before := reno s }
      (.progress a sample flight ack ece)) = .ok (reno (s.newAck a ack)) := by
  have c : ∀ l b, saturatingAdd l b = sat (l + b) := fun _ _ => rfl
  cases hp : s.phase
  · simp only [row, renoExpected, requireSome, pure_bind, reno, onProgress, Reno.newAck, hp,
      phase, c, pass]
    split_ifs <;> rfl
  · simp only [row, renoExpected, requireSome, pure_bind, reno, onProgress, Reno.newAck, hp,
      phase, c, pass, credit]
    rfl
  · have ht := max_eq_left (h hp)
    simp only [row, renoExpected, requireSome, pure_bind, reno, onProgress, Reno.newAck, hp,
      phase, pass, fullAck, bne_iff_ne, Bool.and_eq_true, decide_eq_true_eq, debit, full, ht]
    split_ifs <;> rfl

theorem reno_dup (s : Reno) (r : Row) (flight high : ℕ) :
    renoExpected (row { r with mssBytes := s.smss, before := reno s }
      (.duplicate flight high)) = .ok (reno (s.dupAck flight high).1) := by
  cases hp : s.phase <;>
    simp [row, renoExpected, requireSome, reno, Reno.dupAck, hp, phase, enterRecovery,
      show saturatingSucc s.dupacks = sat (s.dupacks + 1) by rfl] <;>
    (first | rfl | (split_ifs <;> rfl))

theorem expiry_windows (p : TcpSpec.Phase) (recover flight high cwnd threshold one prior : ℕ)
    (bytes cut : ℕ → ℕ) :
    expiryWindows (phase p) recover flight high cwnd threshold one prior bytes cut =
      timeoutWindows p recover flight high cwnd threshold one prior bytes cut := by
  cases p <;> simp [expiryWindows, timeoutWindows, phase, lossFlight] <;>
    split_ifs <;> simp_all

theorem reno_loss (s : Reno) (r : Row) (flight high : ℕ) (hm : 0 < s.smss) :
    renoExpected (row { r with mssBytes := s.smss, before := reno s }
      (.expiry flight high)) = .ok (reno (s.timeout flight high)) := by
  simp only [row, renoExpected, requireSome, pure_bind, reno, Reno.timeout, convert_self hm,
    expiry_windows]
  rfl

end TcpProof.Guard
