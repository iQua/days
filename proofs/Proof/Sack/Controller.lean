import Proof.Tcp.Domain
import Proof.Tcp.Allowance
import Proof.Sack.Keep

/-! The TCP controllers and SACK share one extraction. The only extra step before
the timeout is to leave an uninflated recovery without changing the window. -/

namespace SackProof
open Aeneas Aeneas.Std Result Protocols RustTime TcpSpec TcpProof

abbrev Ctl := tcp.TcpCongestionControl

def controlOf : Ctl → SackSpec.Control
  | .Reno s => .reno (renoOf s)
  | .Cubic s => .cubic (cubicOf s)
  | .Dctcp r w => .dctcp ⟨renoOf r, windowOf w⟩

/-- The states that validation accepts. -/
def Ready : SackSpec.Control → Prop
  | .reno s => 0 < s.smss
  | .cubic s => TcpProof.Admitted s
  | .dctcp s => 0 < s.reno.smss ∧ s.window.alpha ≤ Dctcp.scale

/-- The window in the unit of the controller. -/
def withWindow (c : SackSpec.Control) (w : ℕ) : SackSpec.Control :=
  match c with
  | .reno s => .reno { s with cwnd := w }
  | .cubic s => .cubic { s with cwnd := w }
  | .dctcp s => .dctcp { s with reno := { s.reno with cwnd := w } }

namespace Controller

private theorem scale_def : seg = 1000000000 := rfl
private theorem word_def : word = 2 ^ 64 - 1 := rfl
attribute [local irreducible] maxWindow seg word

/-- The controllers of the two specifications are the same. -/
def same : TcpProof.Control → SackSpec.Control
  | .reno s => .reno s
  | .cubic s => .cubic s
  | .dctcp s => .dctcp s

theorem same_of (c : Ctl) : same (TcpProof.controlOf c) = controlOf c := by cases c <;> rfl
theorem ready_of (c : TcpProof.Control) : Ready (same c) ↔ c.Admitted := by cases c <;> exact Iff.rfl

theorem reno_smss (s : Reno) (a k : ℕ) : (s.newAck a k).smss = s.smss := by
  unfold Reno.newAck; cases s.phase <;> simp only <;> split_ifs <;> rfl

theorem progress_smss (s : Dctcp.State) (a k n : ℕ) (e : Bool) : (Dctcp.progress s a k n e).reno.smss = s.reno.smss := by
  simp only [Dctcp.progress]; split_ifs <;> first | rfl | exact reno_smss _ _ _

theorem window (c : Ctl) (m : U64) (h : Ready (controlOf c)) :
    ∃ w, tcp.TcpCongestionControl.cwnd_bytes c m = ok w ∧ w.val = (controlOf c).window := by
  cases c with
  | Reno s => exact ⟨_, rfl, rfl⟩
  | Dctcp s w => exact ⟨_, rfl, rfl⟩
  | Cubic s =>
    obtain ⟨n, hn, nv⟩ := TcpProof.Host.scaled s.cwnd_scaled s.mss_bytes h.mss
    refine ⟨n, hn, ?_⟩
    rw [nv]
    show LeanGuard.Days.TcpEventLog.scaledToBytes _ _ = min (s.cwnd_scaled.val * s.mss_bytes.val / seg) word
    rw [scale_def, word_def]; rfl

theorem grow (c : Ctl) (acked now sample flight ack : U64) (ece : Bool) (h : Ready (controlOf c)) :
    ∃ r, tcp.TcpCongestionControl.on_ack c acked now sample flight ack ece = ok r ∧
      controlOf r = (controlOf c).newAck acked.val ack.val (sat (ack.val + (flight.val - acked.val))) now.val sample.val ece ∧
      Ready (controlOf r) := by
  have a := (ready_of _).mp (same_of c ▸ h)
  obtain ⟨r, hr, rv⟩ := new_ack_refines c acked now sample flight ack ece a
  have e : controlOf r = (controlOf c).newAck acked.val ack.val (sat (ack.val + (flight.val - acked.val))) now.val sample.val ece := by
    rw [← same_of r, rv]; cases c <;> rfl
  refine ⟨r, hr, e, ?_⟩
  rw [e]
  cases c with
  | Reno s => show 0 < (Reno.newAck _ _ _).smss; rw [reno_smss]; exact h
  | Cubic s => exact cubic_newAck_admitted h _ _ _ _
  | Dctcp s w =>
    refine ⟨?_, ?_⟩
    · show 0 < (Dctcp.progress _ _ _ _ _).reno.smss; rw [progress_smss]; exact h.1
    · show (Dctcp.progress _ _ _ _ _).window.alpha ≤ _
      rw [dctcp_progress_window]; exact dctcp_alpha h.2 _ _ _ _

/-- The third duplicate ACK cuts by the same bounded flight. SACK sets the window
to the threshold afterwards, discarding the inflation in this result. -/
theorem cut (c : Ctl) (flight now : U64) (h : Ready (controlOf c)) :
    ∃ r w, tcp.TcpCongestionControl.on_fast_retransmit c flight now = ok r ∧
      controlOf r = withWindow ((controlOf c).enter flight.val (controlOf c).recover false) w := by
  cases c with
  | Reno s =>
    obtain ⟨r, hr, rv⟩ := reno_fast_retransmit s flight
    refine ⟨.Reno r, (renoOf r).cwnd, by simp only [tcp.TcpCongestionControl.on_fast_retransmit, hr, bind_ok], ?_⟩
    simp only [controlOf, withWindow, SackSpec.Control.enter, SackSpec.Control.enterReno, rv]; rfl
  | Dctcp s w =>
    obtain ⟨r, hr, rv⟩ := reno_fast_retransmit s flight
    refine ⟨.Dctcp r w, (renoOf r).cwnd, by simp only [tcp.TcpCongestionControl.on_fast_retransmit, hr, bind_ok], ?_⟩
    simp only [controlOf, withWindow, SackSpec.Control.enter, SackSpec.Control.enterReno, rv]; rfl
  | Cubic s =>
    obtain ⟨r, hr, rv⟩ := fast_retransmit_eq s flight h
    refine ⟨.Cubic r, (cubicOf r).cwnd, by simp only [tcp.TcpCongestionControl.on_fast_retransmit, hr, bind_ok], ?_⟩
    simp only [controlOf, withWindow, SackSpec.Control.enter, SackSpec.Control.enterCubic, rv]; rfl

/-- Leaving recovery changes only the phase. In particular an earlier timer's
slow start and CUBIC's prior window survive this step. -/
theorem leave (c : Ctl) (h : Ready (controlOf c)) :
    ∃ q, sack.leave_recovery c = ok q ∧ (TcpProof.controlOf q).Admitted ∧
      ∀ f k, same ((TcpProof.controlOf q).timeout f k) =
        (controlOf c).timeout f k (fun _ new => new) := by
  let next : tcp.TcpPhase → tcp.TcpPhase
    | .FastRecovery => .CongestionAvoidance
    | p => p
  have phase (p : tcp.TcpPhase) : phaseOf (next p) = SackSpec.Control.leaveRecovery (phaseOf p) := by
    cases p <;> rfl
  cases c with
  | Reno s =>
    refine ⟨.Reno { s with phase := next s.phase }, ?_, h, ?_⟩
    · cases hp : s.phase <;> simp [sack.leave_recovery, hp, next]
    · simp only [TcpProof.controlOf, controlOf, renoOf, phase]; intros; rfl
  | Dctcp s w =>
    refine ⟨.Dctcp { s with phase := next s.phase } w, ?_, h, ?_⟩
    · cases hp : s.phase <;> simp [sack.leave_recovery, hp, next]
    · simp only [TcpProof.controlOf, controlOf, renoOf, phase]; intros; rfl
  | Cubic s =>
    have h : Admitted (cubicOf s) := h
    refine ⟨.Cubic { s with phase := next s.phase }, ?_,
      ⟨h.mss, h.floor, h.cwnd, h.ssthresh, h.west, h.wmax, h.prior⟩, ?_⟩
    · cases hp : s.phase <;> simp [sack.leave_recovery, hp, next]
    · simp only [TcpProof.controlOf, controlOf, cubicOf, phase]; intros; rfl

theorem expire (c : Ctl) (flight now high : U64) (h : Ready (controlOf c)) :
    ∃ q r r', sack.leave_recovery c = ok q ∧ q.on_timeout flight now high = ok r ∧
      r.set_recovery_high_sequence high = ok r' ∧
      controlOf r' = (controlOf c).timeout flight.val high.val (fun _ new => new) ∧ Ready (controlOf r') := by
  obtain ⟨q, hq, a, eq⟩ := leave c h
  obtain ⟨r, r', h1, h2, rv⟩ := timeout_refines q flight now high a
  refine ⟨q, r, r', hq, h1, h2, ?_, ?_⟩
  · rw [← same_of r', rv, eq]
  rw [← same_of r', rv, ready_of]
  cases q with
  | Reno s | Dctcp s _ => exact a
  | Cubic s => exact cubic_timeout_admitted a _ _

theorem estimate (srtt var sample : U64) : ∃ rto s v, tcp.update_rto_ns srtt var sample = ok (rto, s, v) ∧
    (⟨s.val, v.val⟩ : Estimator) = (⟨srtt.val, var.val⟩ : Estimator).sample sample.val ∧
    rto.val = ((⟨srtt.val, var.val⟩ : Estimator).sample sample.val).rto := rto_refines srtt var sample

end Controller
end SackProof
