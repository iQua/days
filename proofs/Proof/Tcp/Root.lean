import Proof.Tcp.Arith

/-! RFC 9438 Figure 2: the shipped binary search returns the floor cube root `cbrt` of the
spec for every gap within the window limit, and `cubic_window_scaled` is `wCubic`. -/

namespace TcpProof

open Aeneas Aeneas.Std Result Protocols RustTime TcpSpec

set_option maxHeartbeats 400000

/-- The floor cube root is characterized by its two inequalities. -/
theorem cbrt_eq {r k : ℕ} (lo : k ^ 3 ≤ r) (hi : r < (k + 1) ^ 3) : cbrt r = k := by
  unfold cbrt
  rw [Nat.findGreatest_eq_iff]
  refine ⟨?_, fun _ => lo, ?_⟩
  · rcases Nat.eq_zero_or_pos k with h | h
    · omega
    · calc k ≤ k ^ 3 := by
            calc k = k ^ 1 := (pow_one k).symm
              _ ≤ k ^ 3 := Nat.pow_le_pow_right h (by norm_num)
        _ ≤ r := lo
  · intro j hj _ hp
    have : (k + 1) ^ 3 ≤ j ^ 3 := Nat.pow_le_pow_left hj 3
    omega

private theorem cube_lt {a b : ℕ} (h : a < b) : a ^ 3 < b ^ 3 :=
  Nat.pow_lt_pow_left h (by norm_num)

private theorem cast_wide (x : U64) : (core.convert.num.FromU128U64.from x).val = x.val :=
  core.convert.num.FromU128U64.from_val_eq x

theorem k_loop (r : U128) (hr : r.val < 2 ^ 114) :
    ∀ n (lo hi : U64), hi.val - lo.val = n → lo.val ^ 3 ≤ r.val → r.val < hi.val ^ 3 →
      lo.val < hi.val → hi.val ≤ 2 ^ 38 →
      ∃ k, tcp.cubic_k_ns_loop r lo hi = ok k ∧ k.val ^ 3 ≤ r.val ∧ r.val < (k.val + 1) ^ 3 := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro lo hi hn hlo hhi hlt hh
  rw [tcp.cubic_k_ns_loop.eq_1]
  obtain ⟨i, hi', iv⟩ := success (U64.add_spec (x := lo) (y := 1#u64) (by scalar_tac))
  have one : (1#u64).val = 1 := rfl
  rw [one] at iv
  simp only [hi', bind_ok]
  by_cases c : i < hi
  · have c' : lo.val + 1 < hi.val := by have := c; simp only [UScalar.lt_equiv] at this; omega
    simp only [c, ite_true]
    obtain ⟨i1, h1, v1, _⟩ := success (U64.sub_spec (x := hi) (y := lo) (by omega))
    obtain ⟨i2, h2, v2⟩ := success (U64.div_spec i1 (y := 2#u64) (by decide))
    have two : (2#u64).val = 2 := rfl
    rw [two] at v2
    obtain ⟨m, hm, mv⟩ := success (U64.add_spec (x := lo) (y := i2) (by
      rw [v2, v1, U64.max_eq]; omega))
    have mlo : lo.val < m.val := by rw [mv, v2, v1]; omega
    have mhi : m.val < hi.val := by rw [mv, v2, v1]; omega
    obtain ⟨sq, hsq, sqv⟩ := success (U128.mul_spec (x := core.convert.num.FromU128U64.from m)
      (y := core.convert.num.FromU128U64.from m) (by
        rw [cast_wide, U128.max_eq]
        have : m.val * m.val < 2 ^ 38 * 2 ^ 38 := Nat.mul_lt_mul'' (by omega) (by omega)
        omega))
    obtain ⟨cu, hcu, cuv⟩ := success (U128.mul_spec (x := sq)
      (y := core.convert.num.FromU128U64.from m) (by
        rw [cast_wide, sqv, cast_wide, U128.max_eq]
        have : m.val * m.val * m.val < 2 ^ 38 * 2 ^ 38 * 2 ^ 38 :=
          Nat.mul_lt_mul'' (Nat.mul_lt_mul'' (by omega) (by omega)) (by omega)
        omega))
    rw [sqv, cast_wide] at cuv
    have cube : cu.val = m.val ^ 3 := by rw [cuv]; ring
    simp only [h1, h2, hm, lift, bind_ok, hsq, hcu]
    by_cases le : cu ≤ r
    · have le' : m.val ^ 3 ≤ r.val := by rw [← cube]; exact le
      simp only [le, ite_true]
      exact ih (hi.val - m.val) (by omega) m hi rfl le' hhi mhi hh
    · have gt : r.val < m.val ^ 3 := by
        rw [← cube]; have := le; simp only [UScalar.le_equiv, not_le] at this; exact this
      simp only [le, ite_false]
      exact ih (m.val - lo.val) (by omega) lo m rfl hlo gt mlo (by omega)
  · have c' : hi.val = lo.val + 1 := by
      have := c; simp only [UScalar.lt_equiv, not_lt] at this; omega
    simp only [c, ite_false]
    exact ⟨lo, rfl, hlo, by rw [← c']; exact hhi⟩

theorem shift_38 : (1#u64 <<< 38#i32 : Result U64) = ok 274877906944#u64 := by
  rfl

/-- RFC 9438 Figure 2, the shipped root: `K = cbrt (gap / C)` for every admitted gap. -/
theorem k_eq (gap : U64) (h : gap.val ≤ maxWindow) :
    ∃ k, tcp.cubic_k_ns gap = ok k ∧ k.val = cbrt (gap.val * 2500000000000000000) := by
  unfold tcp.cubic_k_ns
  by_cases z : gap = 0#u64
  · refine ⟨0#u64, by simp [z], ?_⟩
    have : gap.val = 0 := by rw [z]; rfl
    rw [this]; symm; exact cbrt_eq (by simp) (by simp)
  · simp only [z, ite_false]
    obtain ⟨rd, hrd, rdv⟩ := success (U128.mul_spec (x := core.convert.num.FromU128U64.from gap)
      (y := tcp.CUBIC_DIVISOR) (by
        rw [cast_wide, divisor_val, U128.max_eq]; simp only [maxWindow, seg] at h; omega))
    rw [cast_wide, divisor_val] at rdv
    have small : rd.val < 2 ^ 114 := by rw [rdv]; simp only [maxWindow, seg] at h; omega
    have pos : 0 < gap.val := by
      rcases Nat.eq_zero_or_pos gap.val with e | e
      · exact absurd (UScalar.eq_of_val_eq (by rw [e]; rfl)) z
      · exact e
    have h38 : (274877906944#u64).val = 2 ^ 38 := rfl
    have h0 : (0#u64).val = 0 := rfl
    obtain ⟨k, hk, lo, hi⟩ := k_loop rd small _ 0#u64 274877906944#u64 rfl (by rw [h0]; simp)
      (by rw [h38]; omega) (by rw [h0, h38]; norm_num) (by rw [h38])
    refine ⟨k, ?_, ?_⟩
    · simp only [lift, bind_ok, hrd, shift_38, hk]
    · rw [← rdv]; exact (cbrt_eq lo hi).symm

/-- The cube saturates at `2^128 - 1` in the shipped code; capped at a word, its quotient by
`1 / C` agrees with the exact quotient capped at a word. -/
private theorem capped (d : ℕ) (hd : d ≤ 2 ^ 64 - 1) :
    min ((if 2 ^ 128 - 1 < d * d * d then 2 ^ 128 - 1 else d * d * d) / 2500000000000000000)
        (2 ^ 64 - 1) = min (d ^ 3 / 2500000000000000000) (2 ^ 64 - 1) := by
  have e : d ^ 3 = d * d * d := by ring
  split_ifs with h
  · have a : (2 ^ 128 - 1) / 2500000000000000000 ≥ 2 ^ 64 - 1 := by norm_num
    have b : d ^ 3 / 2500000000000000000 ≥ 2 ^ 64 - 1 := by
      rw [e]; exact le_trans a (Nat.div_le_div_right h.le)
    omega
  · rw [e]

theorem window_eq (w k t : U64) :
    ∃ r, tcp.cubic_window_scaled w k t = ok r ∧ r.val = wCubic w.val k.val t.val := by
  obtain ⟨d, hd, dv⟩ := distance_eq t k
  have dle := u64_le d
  rw [word_eq] at dle
  obtain ⟨sq, hsq, sqv⟩ := success (U128.mul_spec (x := core.convert.num.FromU128U64.from d)
    (y := core.convert.num.FromU128U64.from d) (by
      rw [cast_wide, U128.max_eq]
      have := Nat.mul_le_mul dle dle
      omega))
  rw [cast_wide] at sqv
  have hc := U128.checked_mul_bv_spec sq (core.convert.num.FromU128U64.from d)
  rw [cast_wide, sqv, U128.max_eq] at hc
  have hw := u64_le w
  rw [word_eq] at hw
  have dist : d.val = if t.val < k.val then k.val - t.val else t.val - k.val := by
    rw [dv]; split_ifs <;> omega
  obtain ⟨W, hW, Wv⟩ := max_window
  unfold tcp.cubic_window_scaled
  simp only [hd, lift, bind_ok, hsq]
  refine bind_exists (fun cube : U128 => cube.val =
      if 2 ^ 128 - 1 < d.val * d.val * d.val then 2 ^ 128 - 1 else d.val * d.val * d.val) _ ?_ ?_
  · split
    · next e => rw [e] at hc; exact ⟨_, rfl, by rw [u128_max_val, if_pos (by omega)]⟩
    · next c e => rw [e] at hc; exact ⟨c, rfl, by rw [hc.2.1, if_neg (by omega)]⟩
  intro cube cv
  obtain ⟨mg, hmg, mgv⟩ := success (U128.div_spec cube (y := tcp.CUBIC_DIVISOR) (by
    rw [divisor_val]; norm_num))
  rw [divisor_val, cv] at mgv
  have m1 : (UScalar.cast .U64 (core.cmp.impls.OrdU128.min mg
      (core.convert.num.FromU128U64.from core.num.U64.MAX))).val =
      min (d.val ^ 3 / 2500000000000000000) (2 ^ 64 - 1) := by
    rw [UScalar.cast_val_mod_pow_of_inBounds_eq]
    · rw [core.cmp.impls.OrdU128.min_val, cast_wide, u64_max_val, word_eq, mgv]
      exact capped d.val dle
    · rw [core.cmp.impls.OrdU128.min_val, cast_wide, u64_max_val, word_eq]; simp
  simp only [hmg, bind_ok]
  generalize hM : d.val ^ 3 / 2500000000000000000 = M at m1
  have wc : wCubic w.val k.val t.val =
      if t.val < k.val then max seg (w.val - M) else max seg (min maxWindow (sat (w.val + M))) := by
    rw [wCubic]; simp only [← dist, hM]
  rw [wc]
  by_cases lt : t < k
  · have lt' : t.val < k.val := lt
    refine ⟨_, by simp only [lt, ite_true]; rfl, ?_⟩
    rw [core.cmp.impls.OrdU64.max_val, sat_sub_val, m1, scale_val, if_pos lt']
    omega
  · have ge : ¬ t.val < k.val := lt
    obtain ⟨c, hc', cv'⟩ := clamp_eq (core.num.U64.saturating_add w (UScalar.cast .U64
      (core.cmp.impls.OrdU128.min mg (core.convert.num.FromU128U64.from core.num.U64.MAX))))
      tcp.CUBIC_WINDOW_SCALE W (by rw [scale_val, Wv]; simp [seg, maxWindow])
    refine ⟨c, by simp only [lt, ite_false, hW, bind_ok, hc'], ?_⟩
    rw [cv', sat_add_val, m1, scale_val, Wv, if_neg ge]
    simp only [sat, word_eq]
    have : seg ≤ maxWindow := by simp [seg, maxWindow]
    omega

end TcpProof
