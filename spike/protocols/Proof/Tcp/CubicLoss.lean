import Proof.Tcp.Dispatch
import Proof.Tcp.CubicMath

namespace TcpProof

open Aeneas Aeneas.Std Result Protocols RustTcp RustTcp.tcp LeanGuard.Shared
open LeanGuard.Days.TcpEventLog

theorem scaled_cap (n m : U64) :
    ∃ x, bytes_to_scaled n m = ok x ∧
      x.val = min (bytesToScaled n.val (max m.val 1)) maxCubicWindow := by
  obtain ⟨w, hw, wv⟩ := bytes_refines n m
  simp only [bytes_to_scaled, hw, scale_max, bind_ok]
  exact ⟨_, rfl, by rw [core.cmp.impls.OrdU64.min_val, wv]; rfl⟩

def threshold (m flight : Nat) : Nat :=
  max (min (bytesToScaled flight m) maxCubicWindow * 7 / 10) (2 * scale)

theorem threshold_bounds (m flight : Nat) :
    2 * scale ≤ threshold m flight ∧ threshold m flight ≤ maxCubicWindow := by
  unfold threshold maxCubicWindow scale
  omega

theorem reduce_refines (s : TcpCubic) (flight : U64) :
    ∃ x, s.reduce flight = ok {s with
      ssthresh_scaled := x, w_last_max_scaled := s.cwnd_scaled, w_est_scaled := 0#u64,
      epoch_start_ns := core.num.U64.MAX, k_ns := 0#u64} ∧
      x.val = threshold (max s.mss_bytes.val 1) flight.val := by
  obtain ⟨f, hf, fv⟩ := scaled_cap flight s.mss_bytes
  obtain ⟨w, hw, wv⟩ := ratio_refines f 7#u64 10#u64 (by decide)
  have small : f.val * 7 / 10 ≤ maxU64 := by
    have := U64.le_max f
    unfold maxU64
    omega
  change w.val = saturatingU64 (f.val * 7 / 10) at wv
  rw [saturatingU64, min_eq_left small, fv] at wv
  have two : (2#u64 * CUBIC_WINDOW_SCALE) = ok 2000000000#u64 := by
    unfold CUBIC_WINDOW_SCALE
    rfl
  simp only [TcpCubic.reduce, hf, hw, two, lift, bind_ok]
  exact ⟨_, rfl, by rw [core.cmp.impls.OrdU64.max_val, wv]; rfl⟩

theorem convergence (w peak : U64) :
    ∃ x, (if w < peak then mul_ratio w 17#u64 20#u64 else ok w) = ok x ∧
      x.val = if w.val < peak.val then w.val * 17 / 20 else w.val := by
  simp only [UScalar.lt_equiv]
  by_cases h : w.val < peak.val
  · obtain ⟨x, hx, xv⟩ := ratio_refines w 17#u64 20#u64 (by decide)
    rw [ite_eq_left h, ite_eq_left h]
    change x.val = saturatingU64 (w.val * 17 / 20) at xv
    refine ⟨x, hx, ?_⟩
    rw [xv, saturatingU64, maxU64, min_eq_left (by have := U64.le_max w; omega)]
  · rw [ite_eq_right h, ite_eq_right h]
    exact ⟨_, rfl, rfl⟩

theorem cubic_fast (s : TcpCubic) (flight : U64) :
    ∃ w x peak, s.on_fast_retransmit flight = ok {s with
      cwnd_scaled := w, ssthresh_scaled := x, phase := .FastRecovery, w_max_scaled := peak,
      w_last_max_scaled := s.cwnd_scaled, w_est_scaled := 0#u64,
      epoch_start_ns := core.num.U64.MAX, k_ns := 0#u64} ∧
      x.val = threshold (max s.mss_bytes.val 1) flight.val ∧
      w.val = min (x.val + 3 * scale) maxCubicWindow ∧
      peak.val = if s.cwnd_scaled.val < s.w_max_scaled.val then
        s.cwnd_scaled.val * 17 / 20 else s.cwnd_scaled.val := by
  obtain ⟨x, hx, xv⟩ := reduce_refines s flight
  obtain ⟨peak, hp, pv⟩ := convergence s.cwnd_scaled s.w_max_scaled
  have three : (3#u64 * CUBIC_WINDOW_SCALE) = ok 3000000000#u64 := by
    unfold CUBIC_WINDOW_SCALE
    rfl
  have fits : x.val + (3000000000#u64).val ≤ U64.max := by
    rw [U64.max_eq]
    have bound := (threshold_bounds (max s.mss_bytes.val 1) flight.val).2
    change _ + 3000000000 ≤ _
    unfold maxCubicWindow scale at bound
    omega
  obtain ⟨z, hz, zv⟩ := success (U64.add_spec fits)
  simp only [TcpCubic.on_fast_retransmit, hx, hp, three, hz, scale_max, lift, bind_ok]
  refine ⟨_, x, peak, rfl, xv, ?_, pv⟩
  rw [core.cmp.impls.OrdU64.min_val, zv]
  rfl

theorem cubic_timeout (r : Row) (s : TcpCubic) (flight t high : U64) (hm : 0 < s.mss_bytes.val) :
    ∃ x, timeout (.Cubic s) flight t high = ok (.Cubic x) ∧ x.mss_bytes = s.mss_bytes ∧
      (checkCubic (lossRow r .timeout (.Cubic s) flight t high) = .ok () ↔ r.after = cubic x) := by
  obtain ⟨d, hd, dv⟩ := reduce_refines s flight
  rw [max_eq_left hm] at dv
  simp only [timeout, TcpCongestionControl.on_timeout, TcpCubic.on_timeout, hd, bind_ok,
    TcpCongestionControl.set_recovery_high_sequence]
  refine ⟨_, rfl, rfl, ?_⟩
  simp only [checkCubic, lossRow, requireSome, pure_bind, mss, view, cubic, cubicThreshold,
    setCubicWindow, RoceProof.require_last_iff, scale_val, dv]
  exact decide_eq_true_iff

theorem cubic_duplicate (r : Row) (s : TcpCubic) (flight t high : U64)
    (hm : trigger (.Cubic s) = true → 0 < s.mss_bytes.val)
    (fit : s.phase = .FastRecovery → s.cwnd_scaled.val + scale ≤ maxU64) :
    ∃ x, duplicate (.Cubic s) flight t high = ok (trigger (.Cubic s), .Cubic x) ∧
      x.mss_bytes = s.mss_bytes ∧
      (checkCubic (lossRow r .duplicateAck (.Cubic s) flight t high) = .ok () ↔ r.after = cubic x) := by
  rw [duplicate_dispatch]
  cases start : trigger (.Cubic s)
  case true =>
    have pos := hm start
    let b := {s with duplicate_acks := core.num.U64.saturating_add s.duplicate_acks 1#u64}
    obtain ⟨w, x, peak, run, xv, wv, pv⟩ := cubic_fast b flight
    dsimp only [b] at run xv pv
    rw [max_eq_left pos] at xv
    simp only [ite_true, increment, TcpCongestionControl.on_fast_retransmit, run, bind_ok,
      TcpCongestionControl.set_recovery_high_sequence]
    refine ⟨_, rfl, rfl, ?_⟩
    simp only [trigger, view, cubic] at start
    simp only [checkCubic, lossRow, requireSome, pure_bind, mss, view, cubic, start, ite_true,
      cubicThreshold, setCubicWindow, RoceProof.require_last_iff,
      succ_val, wv, xv, pv]
    exact decide_eq_true_iff
  case false =>
    simp only [trigger, view, cubic] at start
    simp only [checkCubic, lossRow, requireSome, pure_bind, mss, view, cubic, start,
      Bool.false_eq_true, ite_false]
    by_cases fast : phase s.phase = .fastRecovery
    · have actual : s.phase = .FastRecovery := by cases h : s.phase <;> simp_all [phase]
      have room : s.cwnd_scaled.val + CUBIC_WINDOW_SCALE.val ≤ U64.max := by
        rw [scale_val, U64.max_eq]
        exact fit actual
      obtain ⟨z, hz, zv⟩ := success (U64.add_spec room)
      rw [scale_val] at zv
      simp only [fast, ite_true, increment, TcpCongestionControl.on_more_duplicate_ack,
        TcpCubic.on_more_duplicate_ack, phase_test, decide_true, hz, scale_max, lift, bind_ok]
      refine ⟨_, rfl, rfl, ?_⟩
      simp only [setCubicWindow, RoceProof.require_last_iff,
        core.cmp.impls.OrdU64.min_val, zv, succ_val, fast]
      exact decide_eq_true_iff
    · simp only [fast, ite_false, increment]
      refine ⟨_, rfl, rfl, ?_⟩
      simp only [RoceProof.require_last_iff, succ_val]
      exact decide_eq_true_iff

end TcpProof
