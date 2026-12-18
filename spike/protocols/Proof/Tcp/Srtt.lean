import Proof.Tcp.Update
import Proof.Tcp.CubicLoss

namespace TcpProof

open Aeneas Aeneas.Std Result Protocols RustTcp RustTcp.tcp LeanGuard.Days.TcpEventLog

theorem srtt_refines (before rtt : U64) :
    let sample := core.cmp.impls.OrdU64.max rtt 1#u64
    ∃ z, (if before = 0#u64 then ok sample else do
      let p ← core.convert.num.FromU128U64.from before * 7#u128
      let n ← p + core.convert.num.FromU128U64.from sample
      let q ← n / 8#u128
      ok (UScalar.cast .U64 q)) = ok z ∧
      z.val = updatedSrtt before.val rtt.val := by
  intro sample
  have sample_val : sample.val = max rtt.val 1 := by
    unfold sample
    rw [core.cmp.impls.OrdU64.max_val]
    rfl
  simp only [UScalar.eq_equiv, show (0#u64).val = 0 from rfl, updatedSrtt]
  by_cases zero : before.val = 0
  · simp only [ite_eq_left zero]
    exact ⟨sample, rfl, sample_val⟩
  have u := U64.le_max before
  have v := U64.le_max sample
  have prod : (core.convert.num.FromU128U64.from before).val * (7#u128).val ≤ U128.max := by
    rw [core.convert.num.FromU128U64.from_val_eq, U128.max_eq]
    change before.val * 7 ≤ _
    omega
  obtain ⟨p, hp, pv⟩ := success (U128.mul_spec prod)
  rw [core.convert.num.FromU128U64.from_val_eq] at pv
  change p.val = before.val * 7 at pv
  have fits : p.val + (core.convert.num.FromU128U64.from sample).val ≤ U128.max := by
    rw [core.convert.num.FromU128U64.from_val_eq, U128.max_eq]
    omega
  obtain ⟨n, hn, nv⟩ := success (U128.add_spec fits)
  obtain ⟨q, hq, qv⟩ := success (U128.div_spec n (y := 8#u128) (by decide))
  rw [core.convert.num.FromU128U64.from_val_eq] at nv
  change q.val = n.val / 8 at qv
  simp only [ite_eq_right zero, hp, hn, hq, bind_ok]
  refine ⟨_, rfl, ?_⟩
  rw [UScalar.cast_val_eq, UScalarTy.U64_numBits_eq, Nat.mod_eq_of_lt (by omega),
    saturatingU64, maxU64, ← sample_val]
  omega

theorem slow_increment (w acked : U64)
    (room : w.val + min scale acked.val ≤ maxU64) :
    ∃ sum, w + core.cmp.impls.OrdU64.min acked CUBIC_WINDOW_SCALE = ok sum ∧
      (core.cmp.impls.OrdU64.min sum 2000000000000000#u64).val =
        min (w.val + min scale acked.val) maxCubicWindow := by
  have h : w.val + (core.cmp.impls.OrdU64.min acked CUBIC_WINDOW_SCALE).val ≤ U64.max := by
    rw [core.cmp.impls.OrdU64.min_val, scale_val, min_comm, U64.max_eq]
    exact room
  obtain ⟨sum, hs, sv⟩ := success (U64.add_spec h)
  refine ⟨sum, hs, ?_⟩
  rw [core.cmp.impls.OrdU64.min_val, sv, core.cmp.impls.OrdU64.min_val, scale_val, min_comm acked.val]
  rfl

theorem cubic_exit (s : TcpCubic) :
    ∃ w, s.on_recovery_exit = ok {s with
      cwnd_scaled := w, phase := .CongestionAvoidance, duplicate_acks := 0#u64} ∧
      w.val = min maxCubicWindow (max scale s.ssthresh_scaled.val) := by
  obtain ⟨w, hw, wv⟩ := clamp s.ssthresh_scaled CUBIC_WINDOW_SCALE 2000000000000000#u64
    (by rw [scale_val]; decide)
  simp only [TcpCubic.on_recovery_exit, scale_max, hw, bind_ok]
  rw [scale_val] at wv
  exact ⟨_, rfl, wv⟩

end TcpProof
