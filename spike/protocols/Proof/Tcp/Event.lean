import Proof.Tcp.Snapshot
import Proof.Roce.Check

namespace TcpProof

open Aeneas Aeneas.Std Result RustTcp RustTcp.tcp LeanGuard.Days.TcpEventLog

/-- Fill the actual transition inputs, keeping all other log metadata
    and the candidate after-state free. -/
def newRow (r : Row) (s : TcpCongestionControl) (n t sample flight ack : U64) : Row :=
  { r with
    kind := .newAck, algorithm := algorithm s, before := view s, mssBytes := mss s,
    timeNs := t.val, ackedBytes := some n.val, rttNs := some sample.val,
    flightBytes := flight.val, acknowledgment := some ack.val, recoveryHighInput := none }

def lossRow (r : Row) (kind : Kind) (s : TcpCongestionControl) (flight t high : U64) : Row :=
  { r with
    kind, algorithm := algorithm s, before := view s, mssBytes := mss s,
    timeNs := t.val, ackedBytes := none, rttNs := none, flightBytes := flight.val,
    acknowledgment := none, recoveryHighInput := some high.val }

/-- Compose the host's explicit high-sequence assignment with the private
    algorithm update. The boolean remains observable to the caller. -/
def duplicate (s : TcpCongestionControl) (flight t high : U64) :
    Result (Bool × TcpCongestionControl) := do
  let (send, next) ← s.on_duplicate_ack flight t
  if send then
    let next ← next.set_recovery_high_sequence high
    ok (true, next)
  else ok (false, next)

def timeout (s : TcpCongestionControl) (flight t high : U64) : Result TcpCongestionControl := do
  let next ← s.on_timeout flight t
  next.set_recovery_high_sequence high

theorem set_high (s : TcpCongestionControl) (high : U64) :
    ∃ x, s.set_recovery_high_sequence high = ok x ∧
      view x = {view s with recoveryHigh := high.val} ∧ mss x = mss s ∧
      algorithm x = algorithm s := by
  cases s <;> exact ⟨_, rfl, rfl, rfl, rfl⟩

theorem loss_is_fast (s : TcpCongestionControl) (flight t : U64) :
    s.on_loss flight t = s.on_fast_retransmit flight t := by rfl

theorem phase_test (p : TcpPhase) :
    TcpPhase.Insts.CoreCmpPartialEqTcpPhase.eq p .FastRecovery =
      ok (decide (phase p = .fastRecovery)) := by cases p <;> rfl

theorem succ_val (x : U64) :
    (core.num.U64.saturating_add x 1#u64).val = saturatingSucc x.val := by
  rw [sat_add]
  rfl

theorem bne_zero (x : U64) : (x != 0#u64) = (x.val != 0) := by
  apply Bool.eq_iff_iff.mpr
  simp only [bne_iff_ne, ne_eq, UScalar.eq_equiv, show (0#u64).val = 0 from rfl]

theorem completes (high ack : U64) (s : Snapshot) (matching : s.recoveryHigh = high.val) :
    fullAck s ack.val = ((high != 0#u64) && decide (ack >= high)) := by
  simp only [fullAck, matching, bne_zero, ge_iff_le, UScalar.le_equiv]

def advanced (high ack : U64) : U64 :=
  if high != 0#u64 then if ack > high then 0#u64 else high else high

theorem advanced_val (high ack : U64) :
    (advanced high ack).val = if ack.val > high.val then 0 else high.val := by
  simp only [advanced, bne_iff_ne, ne_eq, UScalar.eq_equiv, gt_iff_lt, UScalar.lt_equiv,
    show (0#u64).val = 0 from rfl]
  split_ifs <;> first | rfl | omega

end TcpProof
