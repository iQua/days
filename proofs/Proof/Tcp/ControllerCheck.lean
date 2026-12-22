import Proof.Tcp.Domain

/-! # The validator's check of a congestion controller

`validate::tcp::controller` and the comparison of the segment sizes give the domain
`Control.Valid` that the proofs of the controller need. The estimate of a DCTCP sender
is checked by `validate::tcp::dctcp`. -/

namespace TcpProof

open Aeneas Aeneas.Std Result RustTime TcpSpec

theorem control_mss (c : tcp.TcpCongestionControl) :
    ∃ m, validate.tcp.control_mss c = ok m ∧ m.val = (controlOf c).smss := by
  cases c <;> exact ⟨_, rfl, rfl⟩

/-- A check that did not refuse. -/
private theorem past {α : Type} {c : Prop} [Decidable c] {a b : Result α} {v : α} (run : (if c then a else b) = ok v)
    (refuses : a ≠ ok v) : ¬c ∧ b = ok v := by
  split at run
  · exact absurd run refuses
  · exact ⟨‹_›, run⟩

/-- **A controller that passes the check is in the domain of the proofs.** -/
theorem controller_valid {s : image.TcpGenerator} (run : validate.tcp.controller s = ok (.Ok ()))
    (size : validate.tcp.control_mss s.control = ok s.mss_bytes) (positive : 0 < s.mss_bytes.val)
    (window : ∀ r w, s.control = .Dctcp r w → w.alpha.val ≤ Dctcp.scale) :
    (controlOf s.control).Valid s.mss_bytes.val s.next_sequence.val := by
  obtain ⟨m, is, mss⟩ := control_mss s.control
  have same := (by simpa using · : ok m = ok s.mss_bytes → m = s.mss_bytes) (is.symm.trans size); subst same
  have positive : 0 < (controlOf s.control).smss := mss ▸ positive
  obtain ⟨top, limit, topVal⟩ := max_window
  unfold validate.tcp.controller tcp.TcpCongestionControl.phase tcp.TcpCongestionControl.recovery_high_sequence at run
  rw [limit] at run
  refine ⟨?_, mss.symm, ?_⟩
  · cases kind : s.control with
    | Reno r => rw [kind] at positive; exact positive
    | Dctcp r w => rw [kind] at positive; exact ⟨positive, window r w kind⟩
    | Cubic c =>
      rw [kind] at positive run
      have low := scale_val
      have tail : ∀ {e}, (if c.cwnd_scaled < tcp.CUBIC_WINDOW_SCALE then ok (.Err e)
          else if c.cwnd_scaled > top then ok (.Err e)
          else if c.ssthresh_scaled > top then ok (.Err e)
          else if c.w_est_scaled > top then ok (.Err e)
          else if c.w_max_scaled > top then ok (.Err e)
          else if c.w_last_max_scaled > top then ok (.Err e)
          else ok (.Ok ()) : Result (core.result.Result Unit validate.tcp.ControllerRefusal)) = ok (.Ok ()) →
          Admitted (cubicOf c) := by
        intro e run
        obtain ⟨a, run⟩ := past run (by simp)
        obtain ⟨b, run⟩ := past run (by simp)
        obtain ⟨c', run⟩ := past run (by simp)
        obtain ⟨d, run⟩ := past run (by simp)
        obtain ⟨e', run⟩ := past run (by simp)
        obtain ⟨f, run⟩ := past run (by simp)
        simp only [gt_iff_lt, UScalar.lt_equiv, not_lt, topVal, low] at a b c' d e' f
        exact ⟨positive, a, b, c', d, e', f⟩
      cases phase : c.phase with
      | FastRecovery =>
        simp only [phase, bind_ok, ↓reduceIte] at run
        obtain ⟨_, run⟩ := past run (by simp)
        obtain ⟨_, run⟩ := past run (by simp)
        exact tail run
      | _ => simp only [phase, bind_ok, Bool.false_eq_true, ↓reduceIte] at run; exact tail run
  · intro recovery
    cases kind : s.control with
    | _ x =>
      rw [kind] at run recovery
      have phase : x.phase = .FastRecovery := (phase_eq_iff _ _).mp recovery
      simp only [phase, bind_ok, ↓reduceIte] at run
      obtain ⟨_, run⟩ := past run (by simp)
      obtain ⟨bound, _⟩ := past run (by simp)
      have bound : x.recovery_high_sequence.val ≤ s.next_sequence.val := by simpa [UScalar.lt_equiv] using bound
      exact bound

end TcpProof
