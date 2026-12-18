import Proof.Tcp.Epoch

namespace TcpProof

open Aeneas Aeneas.Std Result Protocols RustTcp RustTcp.tcp LeanGuard.Days.TcpEventLog

private theorem friendly_ratio (window acked num den : U64)
    (lo : scale ≤ window.val) (hi : window.val ≤ maxCubicWindow)
    (numer : num.val ≤ 9) (pos : 0 < den.val) (denom : den.val ≤ 17) :
    ∃ p q g, num * CUBIC_WINDOW_SCALE = ok p ∧ den * window = ok q ∧
      mul_ratio acked p q = ok g ∧
      g.val = saturatingU64 (acked.val * scale * num.val / (window.val * den.val)) := by
  have hp : num.val * CUBIC_WINDOW_SCALE.val ≤ U64.max := by
    rw [scale_val, U64.max_eq]
    exact (Nat.mul_le_mul_right scale numer).trans (by decide)
  have hq : den.val * window.val ≤ U64.max := by
    rw [U64.max_eq]
    exact (Nat.mul_le_mul denom hi).trans (by unfold maxCubicWindow scale; decide)
  obtain ⟨p, ep, pv⟩ := success (U64.mul_spec hp)
  obtain ⟨q, eq, qv⟩ := success (U64.mul_spec hq)
  obtain ⟨g, eg, gv⟩ := ratio_refines acked p q (by
    rw [qv]
    exact (Nat.mul_pos pos ((by decide : 0 < scale).trans_le lo)).ne')
  rw [pv, qv, scale_val, Nat.mul_comm den.val, Nat.mul_comm num.val, ← Nat.mul_assoc] at gv
  exact ⟨p, q, g, ep, eq, eg, gv⟩

theorem friendly_refines (s : TcpCubic) (acked ack : U64)
    (lo : scale ≤ s.cwnd_scaled.val) (hi : s.cwnd_scaled.val ≤ maxCubicWindow) :
    ∃ num den p q g,
      (if s.w_est_scaled < s.w_last_max_scaled then ok (9#u64, 17#u64)
        else ok (1#u64, 1#u64)) = ok (num, den) ∧
      num * CUBIC_WINDOW_SCALE = ok p ∧ den * s.cwnd_scaled = ok q ∧
      mul_ratio acked p q = ok g ∧
      (core.cmp.impls.OrdU64.min (core.num.U64.saturating_add s.w_est_scaled g)
        2000000000000000#u64).val = tcpFriendlyWindow (project s ack) acked.val := by
  have limited (est g : Nat) :
      min (saturatingAdd est (saturatingU64 g)) maxCubicWindow =
        min maxCubicWindow (est + g) := by
    unfold saturatingAdd saturatingU64 maxCubicWindow scale maxU64
    omega
  have view (b : Snapshot) (x : Nat) :
      tcpFriendlyWindow b x =
        if b.caCredit < b.wLastMaxScaled then
          min maxCubicWindow (b.caCredit + x * scale * 9 / (max b.cwndScaled scale * 17))
        else min maxCubicWindow (b.caCredit + x * scale * 1 / (max b.cwndScaled scale * 1)) := by
    by_cases h : b.caCredit < b.wLastMaxScaled <;> simp [tcpFriendlyWindow, h]
  simp only [UScalar.lt_equiv, view, project, cubic, max_eq_left lo]
  by_cases below : s.w_est_scaled.val < s.w_last_max_scaled.val
  · obtain ⟨p, q, g, hp, hq, hg, gv⟩ := friendly_ratio s.cwnd_scaled acked 9#u64 17#u64 lo hi
      (by decide) (by decide) (by decide)
    simp only [ite_eq_left below]
    refine ⟨_, _, p, q, g, rfl, hp, hq, hg, ?_⟩
    rw [core.cmp.impls.OrdU64.min_val, sat_add, gv]
    exact limited _ _
  · obtain ⟨p, q, g, hp, hq, hg, gv⟩ := friendly_ratio s.cwnd_scaled acked 1#u64 1#u64 lo hi
      (by decide) (by decide) (by decide)
    simp only [ite_eq_right below]
    refine ⟨_, _, p, q, g, rfl, hp, hq, hg, ?_⟩
    rw [core.cmp.impls.OrdU64.min_val, sat_add, gv]
    exact limited _ _

theorem ack_step_refines (w raw : U64)
    (lo : scale ≤ w.val) (hi : w.val ≤ maxCubicWindow) :
    ∃ half top target gap inc x, w / 2#u64 = ok half ∧ w + half = ok top ∧
      core.cmp.impls.OrdU64.clamp raw w top = ok target ∧ target - w = ok gap ∧
      mul_ratio gap CUBIC_WINDOW_SCALE w = ok inc ∧ w + inc = ok x ∧
      (core.cmp.impls.OrdU64.min x 2000000000000000#u64).val = cubicAckStep w.val raw.val := by
  obtain ⟨half, hh, hv⟩ := success (U64.div_spec w (y := 2#u64) (by decide))
  change half.val = w.val / 2 at hv
  have fit : w.val + half.val ≤ U64.max := by
    rw [U64.max_eq]
    unfold maxCubicWindow scale at hi
    omega
  obtain ⟨top, ht, tv⟩ := success (U64.add_spec fit)
  obtain ⟨target, hb, bv⟩ := clamp raw w top (by omega)
  obtain ⟨gap, hd, dv, _⟩ := success (U64.sub_spec (show w.val ≤ target.val by omega))
  obtain ⟨inc, hg, gv⟩ := ratio_refines gap CUBIC_WINDOW_SCALE w
    (ne_of_gt (lt_of_lt_of_le (by decide : 0 < scale) lo))
  have small : gap.val * scale / w.val ≤ scale :=
    Nat.div_le_of_le_mul (Nat.mul_le_mul_right scale (by omega))
  have cap : scale ≤ maxU64 := by decide
  rw [scale_val, saturatingU64, min_eq_left (small.trans cap)] at gv
  have room : w.val + inc.val ≤ U64.max := by
    rw [U64.max_eq]
    exact (Nat.add_le_add hi (gv ▸ small)).trans (by unfold maxCubicWindow scale; decide)
  obtain ⟨x, hx, xv⟩ := success (U64.add_spec room)
  refine ⟨half, top, target, gap, inc, x, hh, ht, hb, hd, hg, hx, ?_⟩
  rw [core.cmp.impls.OrdU64.min_val, xv, gv, dv, bv, tv, hv, cubicAckStep, max_eq_left lo, min_comm]
  rfl

end TcpProof
