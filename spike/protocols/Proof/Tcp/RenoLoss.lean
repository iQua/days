import Proof.Tcp.Dispatch

namespace TcpProof

open Aeneas Aeneas.Std Result Protocols RustTcp RustTcp.tcp LeanGuard.Shared
open LeanGuard.Days.TcpEventLog

def RenoBound (s : TcpReno) : Prop :=
  s.phase = .FastRecovery → s.mss_bytes.val ≤ s.ssthresh_bytes.val

theorem reno_bound_initial (raw : U64) :
    ∃ s, TcpCongestionControl.reno raw = ok (.Reno s) ∧ RenoBound s := by
  obtain ⟨s, run, _, start⟩ := reno_initial raw
  refine ⟨s, run, ?_⟩
  intro h
  have p := congrArg Snapshot.phase start
  simp only [reno, h, phase, initialSnapshot] at p
  split at p <;> contradiction

private theorem halves (m flight : U64) :
    ∃ d q, RustTcp.core.num.U64.saturating_mul m 2#u64 = ok d ∧
      flight / 2#u64 = ok q ∧ (core.cmp.impls.OrdU64.max q d).val =
        max (flight.val / 2) (saturatingMul 2 m.val) ∧
      m.val ≤ (core.cmp.impls.OrdU64.max q d).val := by
  obtain ⟨d, hd, dv⟩ := sat_mul m 2#u64
  obtain ⟨q, hq, qv⟩ := success (U64.div_spec flight (y := 2#u64) (by decide))
  change d.val = saturatingMul m.val 2 at dv
  change q.val = flight.val / 2 at qv
  refine ⟨d, q, hd, hq, ?_, ?_⟩
  · rw [core.cmp.impls.OrdU64.max_val, qv, dv, saturatingMul, saturatingMul, Nat.mul_comm m.val]
  · rw [core.cmp.impls.OrdU64.max_val, dv, saturatingMul, saturatingU64, maxU64]
    have := U64.le_max m
    omega

theorem reno_timeout (r : Row) (s : TcpReno) (flight t high : U64) (hm : 0 < s.mss_bytes.val) :
    ∃ x, timeout (.Reno s) flight t high = ok (.Reno x) ∧ x.mss_bytes = s.mss_bytes ∧
      RenoBound x ∧
      renoExpected (lossRow r .timeout (.Reno s) flight t high) = .ok (reno x) := by
  obtain ⟨d, q, hd, hq, threshold, _⟩ := halves s.mss_bytes flight
  simp only [timeout, TcpCongestionControl.on_timeout, TcpReno.on_timeout,
    hd, hq, lift, bind_ok, TcpCongestionControl.set_recovery_high_sequence]
  refine ⟨_, rfl, rfl, fun h => by contradiction, ?_⟩
  have one : bytesToScaled s.mss_bytes.val s.mss_bytes.val = scale := by
    rw [bytesToScaled, Nat.mul_div_cancel_left _ hm, saturatingU64, min_eq_left (by decide)]
  simp only [renoExpected, lossRow, requireSome, pure_bind, mss, view, reno, threshold, one]
  rfl

theorem reno_duplicate (r : Row) (s : TcpReno) (flight t high : U64) :
    ∃ x, duplicate (.Reno s) flight t high = ok (trigger (.Reno s), .Reno x) ∧
      x.mss_bytes = s.mss_bytes ∧ (RenoBound s → RenoBound x) ∧
      renoExpected (lossRow r .duplicateAck (.Reno s) flight t high) = .ok (reno x) := by
  rw [duplicate_dispatch]
  cases start : trigger (.Reno s) <;>
    simp only [trigger, view, reno] at start <;>
    simp only [renoExpected, lossRow, requireSome, pure_bind, mss, view, reno, start,
      Bool.false_eq_true, ite_false, ite_true]
  case true =>
    obtain ⟨d, q, hd, hq, threshold, bound⟩ := halves s.mss_bytes flight
    obtain ⟨z, hz, zv⟩ := sat_mul s.mss_bytes 3#u64
    have infl : z.val = saturatingMul 3 s.mss_bytes.val := by
      rw [zv, saturatingMul, saturatingMul, Nat.mul_comm]
      rfl
    simp only [increment, TcpCongestionControl.on_fast_retransmit, TcpReno.on_fast_retransmit,
      lift, hd, hq, hz, bind_ok, TcpCongestionControl.set_recovery_high_sequence]
    refine ⟨_, rfl, rfl, fun _ _ => bound, ?_⟩
    simp only [sat_add, threshold, infl]
    rfl
  case false =>
    by_cases fast : phase s.phase = .fastRecovery
    · simp only [fast, ite_true]
      simp only [increment, TcpCongestionControl.on_more_duplicate_ack, TcpReno.on_more_duplicate_ack,
        phase_test, fast, decide_true, ite_true, lift, bind_ok]
      refine ⟨_, rfl, rfl, fun h => h, ?_⟩
      simp only [sat_add, fast]
      rfl
    · simp only [fast, ite_false]
      refine ⟨_, rfl, rfl, fun h => h, ?_⟩
      simp only [succ_val]
      rfl

end TcpProof
