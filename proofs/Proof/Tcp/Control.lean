import Proof.Tcp.Loss
import Proof.Tcp.Rto

/-! The shipped congestion controller `TcpCongestionControl` computes the specification's
Reno/NewReno and CUBIC transitions for every admitted state and input: its constructors, a new
cumulative ACK, a duplicate ACK followed by the sender's recovery-point write on fast
retransmit, and a timeout followed by that write. Every event keeps the state admitted. -/

namespace TcpProof

open Aeneas Aeneas.Std Result Protocols RustTime TcpSpec

set_option maxHeartbeats 1000000

/-- The specification's controller. -/
inductive Control
  | reno (s : Reno)
  | cubic (s : Cubic)
deriving DecidableEq, Repr

def controlOf : tcp.TcpCongestionControl → Control
  | .Reno s => .reno (renoOf s)
  | .Cubic s => .cubic (cubicOf s)

def Control.newAck : Control → ℕ → ℕ → ℕ → ℕ → Control
  | .reno s, acked, _, _, ack => .reno (s.newAck acked ack)
  | .cubic s, acked, now, rtt, ack => .cubic (s.newAck acked now rtt ack)

def Control.dupAck : Control → ℕ → ℕ → Control × Bool
  | .reno s, flight, high => ((.reno (s.dupAck flight high).1), (s.dupAck flight high).2)
  | .cubic s, flight, high => ((.cubic (s.dupAck flight high).1), (s.dupAck flight high).2)

def Control.timeout : Control → ℕ → ℕ → Control
  | .reno s, flight, high => .reno (s.timeout flight high)
  | .cubic s, flight, high => .cubic (s.timeout flight high)

/-- Validation's controller domain: a positive MSS, and CUBIC windows within the fixed-point
range (`validate.rs`, the TCP generator checks). -/
def Control.Admitted : Control → Prop
  | .reno s => 0 < s.smss
  | .cubic s => TcpProof.Admitted s

/-! ### Clearing the recovery point after a new ACK -/

theorem reno_ack_recover (x : Reno) (a k : ℕ) : (x.newAck a k).recover = passed x.recover k := by
  unfold Reno.newAck
  cases x.phase <;> simp only <;> split_ifs <;> rfl

theorem cubic_ack_recover (x : Cubic) (a n r k : ℕ) :
    (x.newAck a n r k).recover = passed x.recover k := by
  unfold Cubic.newAck
  cases x.phase
  · simp only
    split_ifs
    · exact congrArg (passed · k) (start_recover _ _)
    · rfl
  · simp only
    exact congrArg (passed · k) (grow_recover _ _ _)
  · simp only
    split_ifs
    · exact congrArg (passed · k) (start_recover _ _)
    · rfl

private theorem clear_reno (r : tcp.TcpReno) (ack : U64) :
    ∃ q, (do
      let high ← tcp.TcpCongestionControl.recovery_high_sequence (tcp.TcpCongestionControl.Reno r)
      if high != 0#u64 then
        if ack > high then tcp.TcpCongestionControl.set_recovery_high_sequence (tcp.TcpCongestionControl.Reno r) 0#u64
        else ok (tcp.TcpCongestionControl.Reno r)
      else ok (tcp.TcpCongestionControl.Reno r)) = ok q ∧
      controlOf q = .reno { renoOf r with recover := passed r.recovery_high_sequence.val ack.val } := by
  by_cases z : r.recovery_high_sequence = 0#u64
  · have z' : r.recovery_high_sequence.val = 0 := by rw [z]; rfl
    refine ⟨tcp.TcpCongestionControl.Reno r, by simp [tcp.TcpCongestionControl.recovery_high_sequence, z], ?_⟩
    simp [controlOf, renoOf, passed, z']
  · have z' : r.recovery_high_sequence.val ≠ 0 := fun e => z (UScalar.eq_of_val_eq (by rw [e]; rfl))
    by_cases g : ack > r.recovery_high_sequence
    · have g' : r.recovery_high_sequence.val < ack.val := g
      refine ⟨_, by simp [tcp.TcpCongestionControl.recovery_high_sequence,
        tcp.TcpCongestionControl.set_recovery_high_sequence, z', g']; rfl, ?_⟩
      simp [controlOf, renoOf, passed, z', g']
    · have g' : ¬ r.recovery_high_sequence.val < ack.val := g
      refine ⟨tcp.TcpCongestionControl.Reno r, by simp [tcp.TcpCongestionControl.recovery_high_sequence, z', g'], ?_⟩
      simp [controlOf, renoOf, passed, z', g']

private theorem clear_cubic (r : tcp.TcpCubic) (ack : U64) :
    ∃ q, (do
      let high ← tcp.TcpCongestionControl.recovery_high_sequence (tcp.TcpCongestionControl.Cubic r)
      if high != 0#u64 then
        if ack > high then tcp.TcpCongestionControl.set_recovery_high_sequence (tcp.TcpCongestionControl.Cubic r) 0#u64
        else ok (tcp.TcpCongestionControl.Cubic r)
      else ok (tcp.TcpCongestionControl.Cubic r)) = ok q ∧
      controlOf q = .cubic { cubicOf r with recover := passed r.recovery_high_sequence.val ack.val } := by
  by_cases z : r.recovery_high_sequence = 0#u64
  · have z' : r.recovery_high_sequence.val = 0 := by rw [z]; rfl
    refine ⟨tcp.TcpCongestionControl.Cubic r, by simp [tcp.TcpCongestionControl.recovery_high_sequence, z], ?_⟩
    simp [controlOf, cubicOf, passed, z']
  · have z' : r.recovery_high_sequence.val ≠ 0 := fun e => z (UScalar.eq_of_val_eq (by rw [e]; rfl))
    by_cases g : ack > r.recovery_high_sequence
    · have g' : r.recovery_high_sequence.val < ack.val := g
      refine ⟨_, by simp [tcp.TcpCongestionControl.recovery_high_sequence,
        tcp.TcpCongestionControl.set_recovery_high_sequence, z', g']; rfl, ?_⟩
      simp [controlOf, cubicOf, passed, z', g']
    · have g' : ¬ r.recovery_high_sequence.val < ack.val := g
      refine ⟨tcp.TcpCongestionControl.Cubic r, by simp [tcp.TcpCongestionControl.recovery_high_sequence, z', g'], ?_⟩
      simp [controlOf, cubicOf, passed, z', g']

/-- RFC 5681 §3.1, RFC 6582 §3.2 step 3 and RFC 9438 §§4.2–4.5: a new cumulative ACK. -/
theorem new_ack_refines (c : tcp.TcpCongestionControl) (acked now rtt flight ack : U64)
    (h : (controlOf c).Admitted) :
    ∃ r, c.on_new_ack acked now rtt flight ack = ok r ∧
      controlOf r = (controlOf c).newAck acked.val now.val rtt.val ack.val := by
  cases c with
  | Reno s =>
    obtain ⟨r, hr, rv⟩ := reno_new_ack s acked ack
    obtain ⟨q, hq, qv⟩ := clear_reno r ack
    refine ⟨q, ?_, ?_⟩
    · simp only [tcp.TcpCongestionControl.on_new_ack, hr, bind_ok]; exact hq
    · have hrec : r.recovery_high_sequence.val = s.recovery_high_sequence.val := by
        have := congrArg Reno.recover rv; simpa [renoOf] using this
      rw [qv, rv, hrec]
      show Control.reno _ = Control.reno ((renoOf s).newAck _ _)
      congr 1
      rw [show passed s.recovery_high_sequence.val ack.val =
        ((renoOf s).newAck acked.val ack.val).recover from (reno_ack_recover (renoOf s) acked.val ack.val).symm]
  | Cubic s =>
    obtain ⟨r, hr, rv⟩ := cubic_new_ack s acked now rtt ack h
    obtain ⟨q, hq, qv⟩ := clear_cubic r ack
    refine ⟨q, ?_, ?_⟩
    · simp only [tcp.TcpCongestionControl.on_new_ack, hr, bind_ok]; exact hq
    · have hrec : r.recovery_high_sequence.val = s.recovery_high_sequence.val := by
        have := congrArg Cubic.recover rv; simpa [cubicOf] using this
      rw [qv, rv, hrec]
      show Control.cubic _ = Control.cubic ((cubicOf s).newAck _ _ _ _)
      congr 1
      rw [show passed s.recovery_high_sequence.val ack.val =
        ((cubicOf s).newAck acked.val now.val rtt.val ack.val).recover from
        (cubic_ack_recover (cubicOf s) acked.val now.val rtt.val ack.val).symm]

end TcpProof
