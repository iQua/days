import Proof.Tcp.Basic

namespace TcpProof

open Aeneas Aeneas.Std Result Protocols RustTcp RustTcp.tcp LeanGuard.Days.TcpEventLog

def divisor : Nat := 2500000000000000000
def limit : Nat := 2 ^ 38

def IsFloor (r k : Nat) : Prop := k ^ 3 ≤ r ∧ r < (k + 1) ^ 3

/-- Keep the actual search sentinel explicit even outside the CUBIC domain. -/
def SearchResult (r k : Nat) : Prop :=
  k < limit ∧ k ^ 3 ≤ r ∧ (r < (k + 1) ^ 3 ∨ k + 1 = limit)

private theorem cube (m : U64) (bound : m.val < limit) :
    ∃ z, RustTcp.core.num.U128.pow (core.convert.num.FromU128U64.from m) 3#u32 =
      ok z ∧ z.val = m.val ^ 3 := by
  have h : UScalar.check_bounds .U128 (m.val ^ 3) = true := by
    rw [UScalar.check_bounds_eq_inBounds, UScalar.inBounds, UScalarTy.U128_numBits_eq]
    exact (Nat.pow_le_pow_left bound.le 3).trans_lt (by unfold limit; decide +kernel)
  simp only [RustTcp.core.num.U128.pow, UScalar.tryMk, UScalar.tryMkOpt,
    core.convert.num.FromU128U64.from_val_eq, show (3#u32).val = 3 from rfl, dite_eq_left h]
  exact ⟨_, rfl, UScalar.ofNatCore_val_eq _⟩

private theorem search (r : U128) (lo hi : U64)
    (interval : lo.val < hi.val) (cap : hi.val ≤ limit)
    (left : lo.val ^ 3 ≤ r.val) (right : r.val < hi.val ^ 3 ∨ hi.val = limit) :
    ∃ z, cubic_k_ns_loop r lo hi = ok z ∧ SearchResult r.val z.val := by
  rw [cubic_k_ns_loop.eq_1]
  have hcap : hi.val ≤ U64.max := by rw [U64.max_eq]; exact U64.le_max _
  have hsucc : lo.val + (1#u64).val ≤ U64.max :=
    (show lo.val + 1 ≤ hi.val from interval).trans hcap
  obtain ⟨succ, hs, sv⟩ := success (U64.add_spec hsucc)
  change succ.val = lo.val + 1 at sv
  simp only [hs, bind_ok, UScalar.lt_equiv, sv]
  by_cases another : lo.val + 1 < hi.val
  case neg =>
    rw [ite_eq_right another]
    have eq : hi.val = lo.val + 1 := by omega
    exact ⟨lo, rfl, interval.trans_le cap, left, eq ▸ right⟩
  rw [ite_eq_left another]
  obtain ⟨dist, hd, dv, _⟩ := success (U64.sub_spec interval.le)
  obtain ⟨half, hh, hv⟩ := success (U64.div_spec dist (y := 2#u64) (by decide))
  change half.val = dist.val / 2 at hv
  have sum : lo.val + half.val ≤ U64.max := by omega
  obtain ⟨mid, hm, mv⟩ := success (U64.add_spec sum)
  have below : lo.val < mid.val := by omega
  have above : mid.val < hi.val := by omega
  obtain ⟨p, hp, pv⟩ := cube mid (above.trans_le cap)
  simp only [hd, hh, hm, hp, lift, bind_ok, UScalar.le_equiv, pv]
  split
  · rename_i h
    exact search r mid hi above cap h right
  · rename_i h
    exact search r lo mid below (above.le.trans cap) left (Or.inl (Nat.lt_of_not_ge h))
termination_by hi.val - lo.val
decreasing_by all_goals omega

theorem k_exact (gap : U64) :
    ∃ k, cubic_k_ns gap = ok k ∧ SearchResult (gap.val * divisor) k.val := by
  rw [cubic_k_ns]
  by_cases zero : gap = 0#u64
  · subst gap
    rw [ite_eq_left rfl]
    exact ⟨_, rfl, by change SearchResult 0 0; unfold SearchResult limit; decide +kernel⟩
  rw [ite_eq_right zero]
  have hmul : (core.convert.num.FromU128U64.from gap).val * CUBIC_DIVISOR.val ≤ U128.max := by
    rw [core.convert.num.FromU128U64.from_val_eq]
    apply mul_fits <;> rw [U64.max_eq]
    · exact U64.le_max gap
    · unfold CUBIC_DIVISOR; decide
  obtain ⟨rad, hr, rv⟩ := success (U128.mul_spec hmul)
  rw [core.convert.num.FromU128U64.from_val_eq] at rv
  unfold CUBIC_DIVISOR at rv
  change rad.val = gap.val * divisor at rv
  have shift : (1#u64 <<< 38#i32) = ok 274877906944#u64 := by rfl
  simp only [lift, hr, shift, bind_ok]
  rw [← rv]
  exact search rad 0#u64 274877906944#u64 (by decide) (le_refl _) (Nat.zero_le _) (Or.inr rfl)

theorem k_refines (gap : U64) (fits : gap.val * divisor < limit ^ 3) :
    ∃ k, cubic_k_ns gap = ok k ∧ IsFloor (gap.val * divisor) k.val := by
  obtain ⟨k, hk, _, left, right⟩ := k_exact gap
  exact ⟨k, hk, left, right.elim id (fun h => h.symm ▸ fits)⟩

theorem floor_unique {r x y : Nat} (hx : IsFloor r x) (hy : IsFloor r y) : x = y := by
  by_contra ne
  rcases lt_or_gt_of_ne ne with h | h
  · exact (Nat.not_le_of_gt hx.2) ((Nat.pow_le_pow_left h 3).trans hy.1)
  · exact (Nat.not_le_of_gt hy.2) ((Nat.pow_le_pow_left h 3).trans hx.1)

/-- The fixed upper sentinel is exactly the limit of the search, even
    for raw gaps beyond the range of a validated CUBIC window. -/
theorem k_floor_iff (gap k : U64) (run : cubic_k_ns gap = ok k) :
    IsFloor (gap.val * divisor) k.val ↔ gap.val * divisor < limit ^ 3 := by
  obtain ⟨x, hx, small, left, right⟩ := k_exact gap
  rw [run] at hx
  have eq : k = x := Result.ok_injective hx
  subst x
  exact ⟨fun h => h.2.trans_le (Nat.pow_le_pow_left small 3),
    fun h => ⟨left, right.elim id (fun e => e.symm ▸ h)⟩⟩

theorem k_window_bound (n : Nat) (h : n ≤ maxCubicWindow) :
    n * divisor < limit ^ 3 := by
  exact (Nat.mul_le_mul_right divisor h).trans_lt
    (by unfold divisor maxCubicWindow scale limit; decide +kernel)

private theorem sat_cube (x : U128) :
    ∃ z, RustTcp.core.num.U128.saturating_pow x 3#u32 = ok z ∧
      z.val = min (x.val ^ 3) U128.max := by
  simp only [RustTcp.core.num.U128.saturating_pow, RustTcp.core.num.U128.checked_pow,
    show (3#u32).val = 3 from rfl, bind_ok, UScalar.tryMkOpt]
  by_cases h : UScalar.check_bounds .U128 (x.val ^ 3) = true
  · rw [dite_eq_left h]
    rw [UScalar.check_bounds_eq_inBounds, UScalar.inBounds, UScalarTy.U128_numBits_eq] at h
    exact ⟨_, rfl, (UScalar.ofNatCore_val_eq _).trans
      (min_eq_left (by rw [U128.max_eq]; omega)).symm⟩
  · rw [dite_eq_right h]
    rw [UScalar.check_bounds_eq_inBounds, UScalar.inBounds, UScalarTy.U128_numBits_eq] at h
    refine ⟨_, rfl, ?_⟩
    rw [U128.max_eq, min_eq_right (by omega)]
    rfl

/-- If the cube overflowed, the saturated numerator already yields more
    than a u64 after division. The final u64 clamp absorbs either case. -/
private theorem magnitude (n : Nat) :
    saturatingU64 (min n U128.max / divisor) =
      saturatingU64 (n * 2 / 5000000000000000000) := by
  have same : n * 2 / 5000000000000000000 = n / divisor :=
    Nat.mul_div_mul_right n divisor (by decide : 0 < 2)
  rw [same]
  by_cases le : n ≤ U128.max
  · rw [min_eq_left le]
  · have big : maxU64 ≤ U128.max / divisor := by
      rw [U128.max_eq]
      unfold maxU64 divisor
      decide +kernel
    have le' := Nat.le_of_not_ge le
    rw [min_eq_right le', saturatingU64, saturatingU64, min_eq_right big,
      min_eq_right (big.trans (Nat.div_le_div_right le'))]

theorem cubic_window_refines (peak k elapsed : U64) :
    ∃ w, cubic_window_scaled peak k elapsed = ok w ∧
      w.val = cubicWindow peak.val k.val elapsed.val := by
  obtain ⟨d, hd, dv⟩ : ∃ d, RustTcp.core.num.U64.abs_diff elapsed k = ok d ∧
      d.val = max elapsed.val k.val - min elapsed.val k.val := TcpRtoProof.deviation _ _
  obtain ⟨z, hz, zv⟩ := sat_cube (core.convert.num.FromU128U64.from d)
  obtain ⟨q, hq, qv⟩ := success (U128.div_spec z (y := CUBIC_DIVISOR)
    (by unfold CUBIC_DIVISOR; decide))
  let m := UScalar.cast .U64 (core.cmp.impls.OrdU128.min q
    (core.convert.num.FromU128U64.from core.num.U64.MAX))
  have mv : m.val = saturatingU64 (d.val ^ 3 * 2 / 5000000000000000000) := by
    rw [← magnitude]
    dsimp only [m]
    rw [narrow, qv, zv, core.convert.num.FromU128U64.from_val_eq]
    unfold CUBIC_DIVISOR
    rfl
  simp only [cubic_window_scaled, lift, bind_ok, hd, hz, hq, UScalar.lt_equiv, scale_max]
  by_cases earlier : elapsed.val < k.val
  · rw [ite_eq_left earlier]
    refine ⟨_, rfl, ?_⟩
    rw [core.cmp.impls.OrdU64.max_val, sat_sub, scale_val, mv, dv,
      max_eq_right earlier.le, min_eq_left earlier.le, max_comm]
    simp [cubicWindow, earlier]
  · rw [ite_eq_right earlier]
    obtain ⟨w, hw, wv⟩ := clamp (core.num.U64.saturating_add peak m) CUBIC_WINDOW_SCALE
      2000000000000000#u64 (by rw [scale_val]; decide)
    refine ⟨w, hw, ?_⟩
    have late := Nat.le_of_not_gt earlier
    rw [wv, scale_val, sat_add, mv, dv, max_eq_left late, min_eq_right late]
    simp only [cubicWindow, ite_eq_right earlier]
    rfl

end TcpProof
