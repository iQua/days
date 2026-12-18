import Proof.Tcp.Event

namespace TcpProof

open Aeneas Aeneas.Std Result RustTcp RustTcp.tcp LeanGuard.Days.TcpEventLog

def increment : TcpCongestionControl → TcpCongestionControl
  | .Reno s => .Reno { s with duplicate_acks := core.num.U64.saturating_add s.duplicate_acks 1#u64 }
  | .Cubic s => .Cubic { s with duplicate_acks := core.num.U64.saturating_add s.duplicate_acks 1#u64 }

def trigger (s : TcpCongestionControl) : Bool :=
  enterRecovery (view s) (saturatingSucc (view s).duplicateAcks)

theorem increment_view (s : TcpCongestionControl) :
    view (increment s) =
      {view s with duplicateAcks := saturatingSucc (view s).duplicateAcks} := by
  cases s <;> simp only [increment, view, reno, cubic, succ_val]

/-- Rust tests the current phase before the duplicate count. LeanGuard tests
    the conjunction for entering recovery first. This also compares the
    retransmission signal, which is not a column of the checker. -/
theorem duplicate_dispatch (s : TcpCongestionControl) (flight t high : U64) :
    duplicate s flight t high =
      if trigger s then do
        let x ← (increment s).on_fast_retransmit flight t
        let y ← x.set_recovery_high_sequence high
        ok (true, y)
      else if (view s).phase = .fastRecovery then do
        let y ← (increment s).on_more_duplicate_ack
        ok (false, y)
      else ok (false, increment s) := by
  cases s <;> rename_i x <;>
    simp only [duplicate, TcpCongestionControl.on_duplicate_ack, lift, bind_ok,
      TcpCongestionControl.phase, phase_test, decide_eq_true_eq, TcpCongestionControl.recovery_high_sequence,
      trigger, enterRecovery, view, reno, cubic, increment, UScalar.eq_equiv,
      show (3#u64).val = 3 from rfl, show (0#u64).val = 0 from rfl,
      Bool.and_eq_true, bne_iff_ne, beq_iff_eq]
  all_goals
    by_cases h : saturatingSucc x.duplicate_acks.val = 3 <;>
      split_ifs <;> simp_all [Aeneas.Std.bind_assoc, succ_val]

theorem reno_dispatch (s next : TcpReno) (n t sample flight ack : U64)
    (run : s.on_new_ack n ack = ok next) :
    (TcpCongestionControl.Reno s).on_new_ack n t sample flight ack =
      ok (.Reno {next with recovery_high_sequence := advanced next.recovery_high_sequence ack}) := by
  simp only [TcpCongestionControl.on_new_ack, run, bind_ok,
    TcpCongestionControl.recovery_high_sequence, advanced]
  split_ifs <;> rfl

theorem cubic_dispatch (s next : TcpCubic) (n t sample flight ack : U64)
    (run : s.on_new_ack n t sample ack = ok next) :
    (TcpCongestionControl.Cubic s).on_new_ack n t sample flight ack =
      ok (.Cubic {next with recovery_high_sequence := advanced next.recovery_high_sequence ack}) := by
  simp only [TcpCongestionControl.on_new_ack, run, bind_ok,
    TcpCongestionControl.recovery_high_sequence, advanced]
  split_ifs <;> rfl

end TcpProof
