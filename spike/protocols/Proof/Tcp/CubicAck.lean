import Proof.Tcp.Srtt

namespace TcpProof

open Aeneas Aeneas.Std Result RustTcp RustTcp.tcp LeanGuard.Shared
open LeanGuard.Days.TcpEventLog

def slowWindow (s : TcpCubic) (n : U64) : Nat :=
  min (s.cwnd_scaled.val + min scale (bytesToScaled n.val s.mss_bytes.val)) maxCubicWindow

/-- Check only quantities used by the current branch. The validation envelope
    and the reachable fast recovery bound imply all of these conditions. -/
def AckDomain (s : TcpCubic) (n ack : U64) : Prop :=
  match s.phase with
  | .SlowStart =>
    s.cwnd_scaled.val + min scale (bytesToScaled n.val s.mss_bytes.val) ≤ maxU64 ∧
    (slowWindow s n ≥ s.ssthresh_scaled.val → s.w_max_scaled.val ≤ maxCubicWindow)
  | .CongestionAvoidance =>
    scale ≤ s.cwnd_scaled.val ∧ s.cwnd_scaled.val ≤ maxCubicWindow ∧
    (s.epoch_start_ns = core.num.U64.MAX → s.w_max_scaled.val ≤ maxCubicWindow)
  | .FastRecovery =>
    fullAck (cubic s) ack.val = true →
      scale ≤ s.ssthresh_scaled.val ∧ s.ssthresh_scaled.val ≤ maxCubicWindow ∧
      s.w_max_scaled.val ≤ maxCubicWindow

theorem cubic_new_ack (r : Row) (s : TcpCubic) (n t sample flight ack : U64)
    (hm : 0 < s.mss_bytes.val) (domain : AckDomain s n ack) :
    ∃ x, (TcpCongestionControl.Cubic s).on_new_ack n t sample flight ack = ok (.Cubic x) ∧
      x.mss_bytes = s.mss_bytes ∧
      (checkCubic (newRow r (.Cubic s) n t sample flight ack) = .ok () ↔
        (0 < n.val ∧ 0 < sample.val) ∧ r.after = cubic x) := by
  obtain ⟨z, hz, zv⟩ := srtt_refines s.srtt_ns sample
  obtain ⟨a, ha, av⟩ := bytes_refines n s.mss_bytes
  rw [max_eq_left hm] at av
  let b := {s with duplicate_acks := 0#u64, srtt_ns := z}
  let row := newRow r (.Cubic s) n t sample flight ack
  have progress : {(onProgress (cubic s) ack.val) with
        srttNs := updatedSrtt (cubic s).srttNs sample.val} = project b ack := by
    simp only [project, b, onProgress, cubic, advanced_val, zv]
    rfl
  cases hp : s.phase <;> simp only [AckDomain, hp] at domain
  case CongestionAvoidance =>
    obtain ⟨x, hx, mx, check⟩ := update_refines b t a ack domain.1 domain.2.1 domain.2.2 hp
    have step : s.on_new_ack n t sample ack = ok x := by
      simp only [TcpCubic.on_new_ack, hz, ha, hp, lift, bind_ok]
      simpa only [b, hp] using hx
    refine ⟨_, cubic_dispatch s x n t sample flight ack step, mx, ?_⟩
    have tag : (cubic s).phase = .congestionAvoidance := by simp [cubic, hp, phase]
    simp only [checkCubic, newRow, requireSome, pure_bind, view, mss, tag,
      RoceProof.require_iff, Bool.and_eq_true, decide_eq_true_eq, progress, ← av]
    apply and_congr_right
    intro _
    have result := check row "CUBIC congestion-avoidance transition mismatch" rfl
    simpa only [row, newRow, view, mss, nextWindow, pure_bind, project, b, cubic,
      onProgress, zv, advanced_val, show (0#u64).val = 0 from rfl] using! result
  case SlowStart =>
    have room : s.cwnd_scaled.val + min scale a.val ≤ maxU64 := by rw [av]; exact domain.1
    obtain ⟨sum, hs, sv⟩ := slow_increment s.cwnd_scaled a room
    rw [av] at sv
    let w := core.cmp.impls.OrdU64.min sum 2000000000000000#u64
    change w.val = slowWindow s n at sv
    have tag : (cubic s).phase = .slowStart := by simp [cubic, hp, phase]
    have slow : min ((cubic s).cwndScaled + min scale (bytesToScaled n.val s.mss_bytes.val))
        maxCubicWindow = w.val := sv.symm
    have test : w ≥ s.ssthresh_scaled ↔ slowWindow s n ≥ s.ssthresh_scaled.val := by
      rw [ge_iff_le, UScalar.le_equiv, sv]
    by_cases enter : w ≥ s.ssthresh_scaled
    · let next := {b with cwnd_scaled := w, phase := TcpPhase.CongestionAvoidance}
      obtain ⟨x, start, _, mx, _, check⟩ := epoch_refines next t ack (domain.2 (test.mp enter)) rfl
      have step : s.on_new_ack n t sample ack = ok x := by
        simp only [TcpCubic.on_new_ack, hz, ha, hp, hs, lift, bind_ok, scale_max]
        rw [ite_eq_left enter]
        exact start
      refine ⟨_, cubic_dispatch s x n t sample flight ack step, mx, ?_⟩
      have condition : w.val ≥ (cubic s).ssthreshScaled := by
        rw [ge_iff_le, UScalar.le_equiv] at enter
        exact enter
      simp only [checkCubic, newRow, requireSome, pure_bind, view, mss, tag,
        RoceProof.require_iff, Bool.and_eq_true, decide_eq_true_eq, progress, slow,
        condition, ite_true]
      apply and_congr_right
      intro _
      exact (check row rfl).check id rfl "CUBIC slow-start transition mismatch"
    · let next := {b with cwnd_scaled := w}
      have step : s.on_new_ack n t sample ack = ok next := by
        simp only [TcpCubic.on_new_ack, hz, ha, hp, hs, lift, bind_ok, scale_max]
        rw [ite_eq_right enter]
        simp only [next, b, hp]
        rfl
      refine ⟨_, cubic_dispatch s next n t sample flight ack step, rfl, ?_⟩
      have condition : ¬w.val ≥ (cubic s).ssthreshScaled := by
        simp only [ge_iff_le, UScalar.le_equiv] at enter
        exact enter
      simp only [checkCubic, newRow, requireSome, pure_bind, view, mss, tag,
        RoceProof.require_iff, Bool.and_eq_true, decide_eq_true_eq, progress, slow,
        condition, ite_false, RoceProof.require_last_iff]
      apply and_congr_right
      intro _
      rfl
  case FastRecovery =>
    have tag : (cubic s).phase = .fastRecovery := by simp [cubic, hp, phase]
    have full := completes s.recovery_high_sequence ack (cubic s) rfl
    by_cases done : fullAck (cubic s) ack.val = true
    · have both := Bool.and_eq_true_iff.mp (full.symm.trans done)
      obtain ⟨lo, hi, peak⟩ := domain done
      obtain ⟨w, exit, wv⟩ := cubic_exit b
      rw [max_eq_right lo, min_eq_right hi] at wv
      let next := {b with cwnd_scaled := w, phase := TcpPhase.CongestionAvoidance}
      obtain ⟨x, start, _, mx, _, check⟩ := epoch_refines next t ack peak rfl
      have step : s.on_new_ack n t sample ack = ok x := by
        simp only [b, hp] at exit
        simp only [TcpCubic.on_new_ack, hz, ha, hp, lift, bind_ok, both.1, ite_true,
          ite_eq_left (of_decide_eq_true both.2), exit]
        exact start
      refine ⟨_, cubic_dispatch s x n t sample flight ack step, mx, ?_⟩
      simp only [checkCubic, newRow, requireSome, pure_bind, view, mss, tag,
        RoceProof.require_iff, Bool.and_eq_true, decide_eq_true_eq, progress, done, ite_true]
      apply and_congr_right
      intro _
      have valid := (check row rfl).check id rfl "CUBIC recovery ACK transition mismatch"
      simpa only [row, newRow, view, mss, setCubicWindow, project, next, b, cubic, wv, id]
        using! valid
    · obtain ⟨w, hw, wv⟩ := partial_window_refines s.cwnd_scaled a CUBIC_WINDOW_SCALE
      rw [scale_val, av] at wv
      let next := {b with cwnd_scaled := w}
      have step : s.on_new_ack n t sample ack = ok next := by
        have notFull := done
        simp only [full, Bool.and_eq_true, decide_eq_true_eq] at notFull
        simp only [TcpCubic.on_new_ack, hz, ha, hp, lift, bind_ok, hw, next, b]
        split_ifs <;> first | rfl | exact absurd ⟨by assumption, by assumption⟩ notFull
      refine ⟨_, cubic_dispatch s next n t sample flight ack step, rfl, ?_⟩
      simp only [checkCubic, newRow, requireSome, pure_bind, view, mss, tag,
        RoceProof.require_iff, Bool.and_eq_true, decide_eq_true_eq, progress, done,
        Bool.false_eq_true, ite_false, RoceProof.require_last_iff]
      apply and_congr_right
      intro _
      simp only [setCubicWindow, project, next, cubic, b, wv]

end TcpProof
