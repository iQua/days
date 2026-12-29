import Proof.Hpcc.Spec
import Proof.Time.Funs
import Proof.Words

/-!
# HPCC pure arithmetic refinement

Refines all pure arithmetic, wire-size, window, rate, pacing, Q32.32 restoring
division, single-link utilization, EWMA smoothing, and window-update functions
in `days_executor::hpcc` against `HpccSpec`.
-/

namespace HpccProof

open Aeneas Aeneas.Std Result RustTime

/-! ### Abstraction maps from extracted Rust values to `HpccSpec` -/

def cfgOf (c : hpcc.HpccConfig) : HpccSpec.Config where
  baseRttNs := c.base_rtt_ns.val
  targetPpm := c.target_ppm.val
  aiBytes := c.ai_bytes.val
  maxStage := c.max_stage.val
  minRateBps := c.min_rate_bps.val
  maxRateBps := c.max_rate_bps.val
  intBytesPerHop := c.int_bytes_per_hop.val

def hopOf (h : hpcc.HpccIntHop) : HpccSpec.IntHop where
  qlenBytes := h.qlen_bytes.val
  tsNs := h.ts_ns.val
  txBytes := h.tx_bytes.val

def sampleOf (s : hpcc.HpccLinkSample) : HpccSpec.LinkSample where
  linkId := s.link_id.val
  rateBps := s.rate_bps.val
  hop := hopOf s.hop

def histEntryOf (e : hpcc.HpccHistoryEntry) : HpccSpec.HistoryEntry where
  linkId := e.link_id.val
  hop := hopOf e.hop

def stateOf (s : hpcc.HpccControlState) (h : List hpcc.HpccHistoryEntry) : HpccSpec.State where
  windowBytes := s.window_bytes.val
  referenceWindowBytes := s.reference_window_bytes.val
  currentRateBps := s.current_rate_bps.val
  lastUpdateSeq := s.last_update_seq.val
  smoothedUQ32 := s.smoothed_u_q32.val
  incStage := s.inc_stage.val
  history := h.map histEntryOf

/-! ### Explicit-argument Aeneas scalar wrappers -/

theorem u128_mul (x y : U128) (h : x.val * y.val ≤ U128.max) :
    ∃ z, x * y = ok z ∧ z.val = x.val * y.val :=
  Protocols.success (U128.mul_spec (x := x) (y := y) h)

theorem u128_div (x y : U128) (h : y.val ≠ 0) :
    ∃ z, x / y = ok z ∧ z.val = x.val / y.val :=
  Protocols.success (U128.div_spec x (y := y) h)

theorem u128_rem (x y : U128) (h : y.val ≠ 0) :
    ∃ z, x % y = ok z ∧ z.val = x.val % y.val :=
  Protocols.success (U128.rem_spec x (y := y) h)

theorem u128_add (x y : U128) (h : x.val + y.val ≤ U128.max) :
    ∃ z, x + y = ok z ∧ z.val = x.val + y.val :=
  Protocols.success (U128.add_spec (x := x) (y := y) h)

theorem u128_sub (x y : U128) (h : y.val ≤ x.val) :
    ∃ z, x - y = ok z ∧ z.val = x.val - y.val := by
  obtain ⟨z, hz, hzv, _⟩ := Protocols.success (U128.sub_spec (x := x) (y := y) h)
  exact ⟨z, hz, hzv⟩

theorem u64_add (x y : U64) (h : x.val + y.val ≤ U64.max) :
    ∃ z, x + y = ok z ∧ z.val = x.val + y.val :=
  Protocols.success (U64.add_spec (x := x) (y := y) h)

theorem u64_sub (x y : U64) (h : y.val ≤ x.val) :
    ∃ z, x - y = ok z ∧ z.val = x.val - y.val := by
  obtain ⟨z, hz, hzv, _⟩ := Protocols.success (U64.sub_spec (x := x) (y := y) h)
  exact ⟨z, hz, hzv⟩

theorem u64_div (x y : U64) (h : y.val ≠ 0) :
    ∃ z, x / y = ok z ∧ z.val = x.val / y.val :=
  Protocols.success (U64.div_spec x (y := y) h)

theorem u64_rem (x y : U64) (h : y.val ≠ 0) :
    ∃ z, x % y = ok z ∧ z.val = x.val % y.val :=
  Protocols.success (U64.rem_spec x (y := y) h)

theorem u32_add (x y : U32) (h : x.val + y.val ≤ U32.max) :
    ∃ z, x + y = ok z ∧ z.val = x.val + y.val :=
  Protocols.success (U32.add_spec (x := x) (y := y) h)

theorem usize_add (x y : Usize) (h : x.val + y.val ≤ Usize.max) :
    ∃ z, x + y = ok z ∧ z.val = x.val + y.val :=
  Protocols.success (Usize.add_spec (x := x) (y := y) h)

theorem usize_sub (x y : Usize) (h : y.val ≤ x.val) :
    ∃ z, x - y = ok z ∧ z.val = x.val - y.val := by
  obtain ⟨z, hz, hzv, _⟩ := Protocols.success (Usize.sub_spec (x := x) (y := y) h)
  exact ⟨z, hz, hzv⟩

theorem u64_div_ceil (x y : U64) (hy : 0 < y.val) :
    ∃ z, core.num.U64.div_ceil x y = ok z ∧ z.val = (x.val + y.val - 1) / y.val := by
  obtain ⟨z, hz, hlo, hhi⟩ := Protocols.success (core.num.U64.div_ceil.spec_bounds x y (by omega))
  refine ⟨z, hz, ?_⟩
  cases hx : x.val with
  | zero =>
    rw [hx] at hlo hhi
    have hz0 : z.val = 0 := by
      by_contra hne
      have : y.val ≤ z.val * y.val := Nat.le_mul_of_pos_left y.val (by omega)
      omega
    rw [hz0, Nat.zero_add, Nat.div_eq_of_lt (by omega)]
  | succ a =>
    rw [hx] at hlo hhi
    have h1 : z.val * y.val ≤ a + 1 + y.val - 1 := by omega
    have h2 : a + 1 + y.val - 1 < (z.val + 1) * y.val := by
      rw [Nat.add_mul, Nat.one_mul]; omega
    exact (Nat.div_eq_of_lt_le h1 h2).symm

/-! ### Basic scalar and constant lemmas -/

theorem q32_one_eq : hpcc.Q32_ONE = ok 4294967296#u64 := by
  unfold hpcc.Q32_ONE
  obtain ⟨r, hr, hrv, _⟩ := Protocols.success (U64.ShiftLeft_IScalar_spec 1#u64 32#i32
    (by decide) (by decide))
  rw [hr]
  congr 1
  exact UScalar.eq_of_val_eq (by rw [hrv, U64.size_eq]; decide)

theorem q32_one_val : (4294967296#u64).val = HpccSpec.q32One := by
  decide

theorem bits_per_byte_ns_val : hpcc.BITS_PER_BYTE_NS.val = HpccSpec.bitsPerByteNs := by
  unfold hpcc.BITS_PER_BYTE_NS HpccSpec.bitsPerByteNs
  decide

theorem ppm_scale_val : hpcc.PPM_SCALE.val = HpccSpec.ppmScale := by
  unfold hpcc.PPM_SCALE HpccSpec.ppmScale
  decide

theorem u64_val_le (x : U64) : x.val ≤ HpccSpec.maxU64 := by
  have := U64.le_max x; simp only [HpccSpec.maxU64]; omega

theorem u32_val_le (x : U32) : x.val ≤ HpccSpec.maxU32 := by
  have := U32.le_max x; simp only [HpccSpec.maxU32]; omega

theorem u128_val_le (x : U128) : x.val ≤ HpccSpec.maxU128 := by
  have := U128.le_max x; simp only [HpccSpec.maxU128]; omega

theorem cast_u128_u64 (x : U64) : (UScalar.cast .U128 x).val = x.val := by
  have hx := U64.le_max x
  rw [UScalar.cast_val_eq, UScalarTy.U128_numBits_eq, Nat.mod_eq_of_lt]
  omega

theorem cast_u128_u32 (x : U32) : (UScalar.cast .U128 x).val = x.val := by
  have hx := U32.le_max x
  rw [UScalar.cast_val_eq, UScalarTy.U128_numBits_eq, Nat.mod_eq_of_lt]
  omega

theorem cast_u64_u32 (x : U32) : (UScalar.cast .U64 x).val = x.val := by
  have hx := U32.le_max x
  rw [UScalar.cast_val_eq, UScalarTy.U64_numBits_eq, Nat.mod_eq_of_lt]
  omega

theorem cast_u64_u128 {x : U128} (hx : x.val ≤ HpccSpec.maxU64) :
    (UScalar.cast .U64 x).val = x.val := by
  rw [UScalar.cast_val_eq, UScalarTy.U64_numBits_eq, Nat.mod_eq_of_lt]
  simp only [HpccSpec.maxU64] at hx
  omega

theorem u64_mul_fits_u128 (a b : U64) : a.val * b.val ≤ U128.max := by
  have ha := u64_val_le a
  have hb := u64_val_le b
  have h := Nat.mul_le_mul ha hb
  rw [U128.max_eq]
  have hm : HpccSpec.maxU64 * HpccSpec.maxU64 ≤ 2 ^ 128 - 1 := by decide
  exact Nat.le_trans h hm

theorem u64_max_val : core.num.U64.MAX.val = HpccSpec.maxU64 := by
  decide

theorem u128_max_val : core.num.U128.MAX.val = HpccSpec.maxU128 := by
  decide

theorem u64_saturating_sub_val (a b : U64) :
    (core.num.U64.saturating_sub a b).val = a.val - b.val := by
  have ha := U64.le_max a
  simp only [core.num.U64.saturating_sub, UScalar.saturating_sub, UScalar.val,
    BitVec.toNat_ofNat, UScalarTy.U64_numBits_eq, Nat.zero_max]
  exact Nat.mod_eq_of_lt (by omega)

/-! ### Bitwise OR helpers for shift-assemble -/

theorem nat_lor_mul_two_one (x : Nat) : (2 * x) ||| 1 = 2 * x + 1 := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_lor]
  cases i with
  | zero =>
    simp [Nat.testBit_zero]
  | succ k =>
    simp only [Nat.testBit_succ]
    have h1 : 2 * x / 2 = x := by omega
    have h2 : (1 : Nat) / 2 = 0 := by decide
    have h3 : (2 * x + 1) / 2 = x := by omega
    rw [h1, h2, h3, Nat.zero_testBit, Bool.or_false]

theorem nat_lor_shift32 (hi lo : Nat) (hlo : lo < 2 ^ 32) :
    (hi * 2 ^ 32) ||| lo = hi * 2 ^ 32 + lo := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_lor, Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq,
    Nat.testBit_eq_decide_div_mod_eq]
  by_cases h : i < 32
  · have hpow : 2 ^ 32 = 2 ^ (32 - i) * 2 ^ i := by
      rw [← Nat.pow_add, Nat.sub_add_cancel (by omega)]
    have hpos : 0 < 2 ^ i := Nat.pow_pos (by omega)
    have hdiv1 : hi * 2 ^ 32 / 2 ^ i = hi * 2 ^ (32 - i) := by
      rw [hpow, ← Nat.mul_assoc, Nat.mul_div_cancel _ hpos]
    have hdiv2 : (hi * 2 ^ 32 + lo) / 2 ^ i = hi * 2 ^ (32 - i) + lo / 2 ^ i := by
      rw [hpow, ← Nat.mul_assoc, Nat.add_comm, Nat.add_mul_div_right _ _ hpos, Nat.add_comm]
    have heven : 2 ∣ hi * 2 ^ (32 - i) := by
      obtain ⟨k, hk⟩ : ∃ k, 32 - i = k + 1 := ⟨32 - i - 1, by omega⟩
      rw [hk, Nat.pow_succ]
      exact ⟨hi * 2 ^ k, by ring⟩
    obtain ⟨m, hm⟩ := heven
    rw [hdiv1, hdiv2, hm]
    simp [show (2 * m) % 2 = 0 by omega, show (2 * m + lo / 2 ^ i) % 2 = (lo / 2 ^ i) % 2 by omega]
  · have hge : 32 ≤ i := by omega
    have hpow : 2 ^ i = 2 ^ (i - 32) * 2 ^ 32 := by
      rw [← Nat.pow_add, Nat.sub_add_cancel hge]
    have hlo_lt : lo < 2 ^ i := lt_of_lt_of_le hlo (Nat.pow_le_pow_right (by omega) hge)
    have hlo_div : lo / 2 ^ i = 0 := Nat.div_eq_of_lt hlo_lt
    have hdiv_eq : (hi * 2 ^ 32 + lo) / 2 ^ i = hi * 2 ^ 32 / 2 ^ i := by
      have hpos32 : 0 < 2 ^ 32 := by decide
      have hposd : 0 < 2 ^ (i - 32) := Nat.pow_pos (by omega)
      rw [hpow, Nat.mul_comm (2 ^ (i - 32)), ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul]
      rw [Nat.add_comm (hi * 2 ^ 32), Nat.add_mul_div_right _ _ hpos32, Nat.div_eq_of_lt hlo,
        Nat.zero_add, Nat.mul_div_cancel _ hpos32]
    rw [hlo_div, hdiv_eq]
    simp

/-! ### `target_q32`, `window_max_checked`, `window_max`, `window_min`, `clamp_window`, `rate_from_window` -/

theorem target_q32_refines (c : hpcc.HpccConfig) :
    ∃ r, hpcc.target_q32 c = ok r ∧ r.val = HpccSpec.targetQ32 (cfgOf c) := by
  have hppm := U32.le_max c.target_ppm
  have hm_fit : c.target_ppm.val * HpccSpec.q32One ≤ U128.max := by
    rw [U128.max_eq]; simp only [HpccSpec.q32One]; omega
  obtain ⟨m, hm, hmv⟩ := u128_mul (UScalar.cast .U128 c.target_ppm)
    (UScalar.cast .U128 4294967296#u64)
    (by rw [cast_u128_u32, cast_u128_u64, q32_one_val]; exact hm_fit)
  rw [cast_u128_u32, cast_u128_u64, q32_one_val] at hmv
  obtain ⟨q, hq, hqv⟩ := u128_div m (UScalar.cast .U128 hpcc.PPM_SCALE)
    (by rw [cast_u128_u64, ppm_scale_val]; simp [HpccSpec.ppmScale])
  rw [hmv, cast_u128_u64, ppm_scale_val] at hqv
  have hq_fits : q.val ≤ HpccSpec.maxU64 := by
    rw [hqv]; simp only [HpccSpec.q32One, HpccSpec.ppmScale, HpccSpec.maxU64]; omega
  refine ⟨UScalar.cast .U64 q, ?_, ?_⟩
  · simp only [hpcc.target_q32, q32_one_eq, lift, bind_ok, hm, hq]
  · rw [cast_u64_u128 hq_fits, hqv]; rfl

theorem window_max_checked_refines (c : hpcc.HpccConfig) :
    ∃ o, hpcc.window_max_checked c = ok o ∧
      o.map (·.val) =
        if 0 < HpccSpec.windowMax (cfgOf c) ∧ HpccSpec.windowMax (cfgOf c) ≤ HpccSpec.maxU64
        then some (HpccSpec.windowMax (cfgOf c)) else none := by
  obtain ⟨m, hm, hmv⟩ := u128_mul (UScalar.cast .U128 c.max_rate_bps)
    (UScalar.cast .U128 c.base_rtt_ns)
    (by rw [cast_u128_u64, cast_u128_u64]; exact u64_mul_fits_u128 _ _)
  rw [cast_u128_u64, cast_u128_u64] at hmv
  obtain ⟨raw, hraw, hrawv⟩ := u128_div m (UScalar.cast .U128 hpcc.BITS_PER_BYTE_NS)
    (by rw [cast_u128_u64, bits_per_byte_ns_val]; simp [HpccSpec.bitsPerByteNs])
  rw [hmv, cast_u128_u64, bits_per_byte_ns_val] at hrawv
  have hspec : raw.val = HpccSpec.windowMax (cfgOf c) := hrawv
  have hmax : (UScalar.cast .U128 core.num.U64.MAX).val = HpccSpec.maxU64 := by
    rw [cast_u128_u64, u64_max_val]
  by_cases h0 : raw = 0#u128
  · refine ⟨none, ?_, ?_⟩
    · simp only [hpcc.window_max_checked, lift, bind_ok, hm, hraw, h0, ↓reduceIte]
    · have : HpccSpec.windowMax (cfgOf c) = 0 := by rw [← hspec, h0]; rfl
      simp [this]
  · have h0v : 0 < raw.val := by
      have hne : raw.val ≠ 0 := fun h => h0 ((UScalar.eq_equiv _ _).mpr h)
      omega
    by_cases hbig : raw > UScalar.cast .U128 core.num.U64.MAX
    · refine ⟨none, ?_, ?_⟩
      · simp only [hpcc.window_max_checked, lift, bind_ok, hm, hraw, h0, ↓reduceIte, hbig]
      · have hgt : raw.val > HpccSpec.maxU64 := by
          rw [← hmax]; exact (UScalar.lt_equiv _ _).mp hbig
        simp [show ¬(0 < HpccSpec.windowMax (cfgOf c) ∧ HpccSpec.windowMax (cfgOf c) ≤ HpccSpec.maxU64) by omega]
    · have hle : raw.val ≤ HpccSpec.maxU64 := by
        have : ¬((UScalar.cast .U128 core.num.U64.MAX).val < raw.val) :=
          fun h => hbig ((UScalar.lt_equiv _ _).mpr h)
        omega
      refine ⟨some (UScalar.cast .U64 raw), ?_, ?_⟩
      · simp only [hpcc.window_max_checked, lift, bind_ok, hm, hraw, h0, ↓reduceIte, hbig]
      · simp only [Option.map_some, cast_u64_u128 hle, hspec]
        simp [show 0 < HpccSpec.windowMax (cfgOf c) ∧ HpccSpec.windowMax (cfgOf c) ≤ HpccSpec.maxU64 by omega]

theorem window_max_refines (c : hpcc.HpccConfig)
    (hfit : HpccSpec.windowMax (cfgOf c) ≤ HpccSpec.maxU64) :
    ∃ r, hpcc.window_max c = ok r ∧ r.val = HpccSpec.windowMax (cfgOf c) := by
  obtain ⟨m, hm, hmv⟩ := u128_mul (UScalar.cast .U128 c.max_rate_bps)
    (UScalar.cast .U128 c.base_rtt_ns)
    (by rw [cast_u128_u64, cast_u128_u64]; exact u64_mul_fits_u128 _ _)
  rw [cast_u128_u64, cast_u128_u64] at hmv
  obtain ⟨raw, hraw, hrawv⟩ := u128_div m (UScalar.cast .U128 hpcc.BITS_PER_BYTE_NS)
    (by rw [cast_u128_u64, bits_per_byte_ns_val]; simp [HpccSpec.bitsPerByteNs])
  rw [hmv, cast_u128_u64, bits_per_byte_ns_val] at hrawv
  have hmax : (UScalar.cast .U128 core.num.U64.MAX).val = HpccSpec.maxU64 := by
    rw [cast_u128_u64, u64_max_val]
  have hnbig : ¬(raw > UScalar.cast .U128 core.num.U64.MAX) := by
    intro hgt
    have := (UScalar.lt_equiv _ _).mp hgt
    rw [hmax, hrawv] at this
    exact Nat.not_lt.mpr hfit this
  refine ⟨UScalar.cast .U64 raw, ?_, ?_⟩
  · simp only [hpcc.window_max, lift, bind_ok, hm, hraw, hnbig, ↓reduceIte]
  · rw [cast_u64_u128 (by rw [hrawv]; exact hfit), hrawv]; rfl

theorem window_min_refines (c : hpcc.HpccConfig)
    (hvalid : HpccSpec.validConfig (cfgOf c) = true) :
    ∃ r, hpcc.window_min c = ok r ∧ r.val = HpccSpec.windowMin (cfgOf c) := by
  have hle_max : HpccSpec.windowMin (cfgOf c) ≤ HpccSpec.windowMax (cfgOf c) :=
    HpccSpec.windowMin_le_windowMax hvalid
  have hwmax_fit : HpccSpec.windowMax (cfgOf c) ≤ HpccSpec.maxU64 := by
    simp only [HpccSpec.validConfig, Bool.and_eq_true, decide_eq_true_eq] at hvalid; omega
  obtain ⟨m, hm, hmv⟩ := u128_mul (UScalar.cast .U128 c.min_rate_bps)
    (UScalar.cast .U128 c.base_rtt_ns)
    (by rw [cast_u128_u64, cast_u128_u64]; exact u64_mul_fits_u128 _ _)
  rw [cast_u128_u64, cast_u128_u64] at hmv
  obtain ⟨raw, hraw, hrawv⟩ := u128_div m (UScalar.cast .U128 hpcc.BITS_PER_BYTE_NS)
    (by rw [cast_u128_u64, bits_per_byte_ns_val]; simp [HpccSpec.bitsPerByteNs])
  rw [hmv, cast_u128_u64, bits_per_byte_ns_val] at hrawv
  have hraw_le : raw.val ≤ HpccSpec.maxU64 := by
    have : raw.val ≤ HpccSpec.windowMin (cfgOf c) := by
      simp only [HpccSpec.windowMin, cfgOf, ← hrawv]; omega
    omega
  by_cases h0 : raw = 0#u128
  · refine ⟨1#u64, ?_, ?_⟩
    · simp only [hpcc.window_min, lift, bind_ok, hm, hraw, h0, ↓reduceIte]
    · have : c.min_rate_bps.val * c.base_rtt_ns.val / HpccSpec.bitsPerByteNs = 0 := by
        rw [← hrawv, h0]; rfl
      simp [HpccSpec.windowMin, cfgOf, this]
  · have hmax : (UScalar.cast .U128 core.num.U64.MAX).val = HpccSpec.maxU64 := by
      rw [cast_u128_u64, u64_max_val]
    have hnbig : ¬(raw > UScalar.cast .U128 core.num.U64.MAX) := by
      intro hgt; have := (UScalar.lt_equiv _ _).mp hgt; omega
    have hpos : 1 ≤ raw.val := by
      have hne : raw.val ≠ 0 := fun h => h0 ((UScalar.eq_equiv _ _).mpr h); omega
    refine ⟨UScalar.cast .U64 raw, ?_, ?_⟩
    · simp only [hpcc.window_min, lift, bind_ok, hm, hraw, h0, ↓reduceIte, hnbig]
    · rw [cast_u64_u128 hraw_le]
      simp only [HpccSpec.windowMin, cfgOf, ← hrawv]; omega

theorem clamp_window_u128_refines (c : hpcc.HpccConfig) (cand : U128)
    (hvalid : HpccSpec.validConfig (cfgOf c) = true) :
    ∃ r, hpcc.clamp_window_u128 c cand = ok r ∧
      r.val = HpccSpec.clampWindow (cfgOf c) cand.val := by
  have hwmax_fit : HpccSpec.windowMax (cfgOf c) ≤ HpccSpec.maxU64 := by
    simp only [HpccSpec.validConfig, Bool.and_eq_true, decide_eq_true_eq] at hvalid; omega
  have hle_mm := HpccSpec.windowMin_le_windowMax hvalid
  obtain ⟨wmin, hwmin, hwminv⟩ := window_min_refines c hvalid
  obtain ⟨wmax, hwmax, hwmaxv⟩ := window_max_refines c hwmax_fit
  by_cases h1 : cand ≤ UScalar.cast .U128 wmin
  · refine ⟨wmin, ?_, ?_⟩
    · simp only [hpcc.clamp_window_u128, hwmin, hwmax, lift, bind_ok, h1, ↓reduceIte]
    · have hc : cand.val ≤ HpccSpec.windowMin (cfgOf c) := by
        rw [← hwminv, ← cast_u128_u64 wmin]; exact (UScalar.le_equiv _ _).mp h1
      simp only [HpccSpec.clampWindow, hwminv]; omega
  · by_cases h2 : cand ≥ UScalar.cast .U128 wmax
    · refine ⟨wmax, ?_, ?_⟩
      · simp only [hpcc.clamp_window_u128, hwmin, hwmax, lift, bind_ok, h1, h2, ↓reduceIte]
      · have hc : HpccSpec.windowMax (cfgOf c) ≤ cand.val := by
          rw [← hwmaxv, ← cast_u128_u64 wmax]; exact (UScalar.le_equiv _ _).mp h2
        simp only [HpccSpec.clampWindow, hwmaxv]; omega
    · have hc1 : HpccSpec.windowMin (cfgOf c) < cand.val := by
        have : ¬(cand.val ≤ (UScalar.cast .U128 wmin).val) :=
          fun h => h1 ((UScalar.le_equiv _ _).mpr h)
        rw [cast_u128_u64, hwminv] at this; omega
      have hc2 : cand.val < HpccSpec.windowMax (cfgOf c) := by
        have : ¬((UScalar.cast .U128 wmax).val ≤ cand.val) :=
          fun h => h2 ((UScalar.le_equiv _ _).mpr h)
        rw [cast_u128_u64, hwmaxv] at this; omega
      refine ⟨UScalar.cast .U64 cand, ?_, ?_⟩
      · simp only [hpcc.clamp_window_u128, hwmin, hwmax, lift, bind_ok, h1, h2, ↓reduceIte]
      · rw [cast_u64_u128 (by omega)]
        simp only [HpccSpec.clampWindow]; omega

theorem clamp_window_refines (c : hpcc.HpccConfig) (cand : U64)
    (hvalid : HpccSpec.validConfig (cfgOf c) = true) :
    ∃ r, hpcc.clamp_window c cand = ok r ∧
      r.val = HpccSpec.clampWindow (cfgOf c) cand.val := by
  obtain ⟨r, hr, hrv⟩ := clamp_window_u128_refines c (UScalar.cast .U128 cand) hvalid
  refine ⟨r, ?_, ?_⟩
  · simp only [hpcc.clamp_window, lift, bind_ok, hr]
  · rwa [cast_u128_u64] at hrv

theorem rate_from_window_refines (c : hpcc.HpccConfig) (w : U64)
    (hvalid : HpccSpec.validConfig (cfgOf c) = true) :
    ∃ r, hpcc.rate_from_window c w = ok r ∧
      r.val = HpccSpec.rateFromWindow (cfgOf c) w.val := by
  have hcfg : 0 < c.base_rtt_ns.val ∧ c.min_rate_bps.val ≤ c.max_rate_bps.val := by
    simp only [HpccSpec.validConfig, Bool.and_eq_true, decide_eq_true_eq] at hvalid
    simp only [cfgOf] at hvalid
    omega
  have hrtt_ne : c.base_rtt_ns ≠ 0#u64 := by
    intro h; have : c.base_rtt_ns.val = 0 := by rw [h]; rfl
    omega
  obtain ⟨m, hm, hmv⟩ := u128_mul (UScalar.cast .U128 w)
    (UScalar.cast .U128 hpcc.BITS_PER_BYTE_NS)
    (by rw [cast_u128_u64, cast_u128_u64]; exact u64_mul_fits_u128 _ _)
  rw [cast_u128_u64, cast_u128_u64, bits_per_byte_ns_val] at hmv
  obtain ⟨raw, hraw, hrawv⟩ := u128_div m (UScalar.cast .U128 c.base_rtt_ns)
    (by rw [cast_u128_u64]; omega)
  rw [hmv, cast_u128_u64] at hrawv
  by_cases h1 : raw ≤ UScalar.cast .U128 c.min_rate_bps
  · refine ⟨c.min_rate_bps, ?_, ?_⟩
    · simp only [hpcc.rate_from_window, hrtt_ne, ↓reduceIte, lift, bind_ok, hm, hraw, h1]
    · have hle : raw.val ≤ c.min_rate_bps.val := by
        rw [← cast_u128_u64 c.min_rate_bps]; exact (UScalar.le_equiv _ _).mp h1
      simp only [HpccSpec.rateFromWindow, cfgOf, ← hrawv]; omega
  · by_cases h2 : raw ≥ UScalar.cast .U128 c.max_rate_bps
    · refine ⟨c.max_rate_bps, ?_, ?_⟩
      · simp only [hpcc.rate_from_window, hrtt_ne, ↓reduceIte, lift, bind_ok, hm, hraw, h1, h2]
      · have hge : c.max_rate_bps.val ≤ raw.val := by
          rw [← cast_u128_u64 c.max_rate_bps]; exact (UScalar.le_equiv _ _).mp h2
        simp only [HpccSpec.rateFromWindow, cfgOf, ← hrawv]; omega
    · have hc1 : c.min_rate_bps.val < raw.val := by
        have : ¬(raw.val ≤ (UScalar.cast .U128 c.min_rate_bps).val) :=
          fun h => h1 ((UScalar.le_equiv _ _).mpr h)
        rw [cast_u128_u64] at this; omega
      have hc2 : raw.val < c.max_rate_bps.val := by
        have : ¬((UScalar.cast .U128 c.max_rate_bps).val ≤ raw.val) :=
          fun h => h2 ((UScalar.le_equiv _ _).mpr h)
        rw [cast_u128_u64] at this; omega
      have hmax_fit := u64_val_le c.max_rate_bps
      refine ⟨UScalar.cast .U64 raw, ?_, ?_⟩
      · simp only [hpcc.rate_from_window, hrtt_ne, ↓reduceIte, lift, bind_ok, hm, hraw, h1, h2]
      · rw [cast_u64_u128 (by omega)]
        simp only [HpccSpec.rateFromWindow, cfgOf, ← hrawv]; omega

theorem valid_config_refines (c : hpcc.HpccConfig) :
    hpcc.valid_config c = ok (HpccSpec.validConfig (cfgOf c)) := by
  have hb1 := u64_val_le c.base_rtt_ns
  have hb2 := u64_val_le c.ai_bytes
  have hb3 := u32_val_le c.max_stage
  have hb4 := u64_val_le c.max_rate_bps
  have hb5 := u64_val_le c.int_bytes_per_hop
  obtain ⟨o, ho, hov⟩ := window_max_checked_refines c
  have his : core.option.Option.is_some o =
      decide (0 < HpccSpec.windowMax (cfgOf c) ∧ HpccSpec.windowMax (cfgOf c) ≤ HpccSpec.maxU64) := by
    cases o with
    | none =>
      simp only [Option.map_none] at hov
      by_cases h : 0 < HpccSpec.windowMax (cfgOf c) ∧ HpccSpec.windowMax (cfgOf c) ≤ HpccSpec.maxU64
      · simp [h] at hov
      · simp [core.option.Option.is_some, h]
    | some v =>
      simp only [Option.map_some] at hov
      by_cases h : 0 < HpccSpec.windowMax (cfgOf c) ∧ HpccSpec.windowMax (cfgOf c) ≤ HpccSpec.maxU64
      · simp [core.option.Option.is_some, h]
      · simp [h] at hov
  unfold hpcc.valid_config HpccSpec.validConfig
  simp only [lift, bind_ok, ho, his, gt_iff_lt, UScalar.lt_equiv, UScalar.le_equiv,
    cast_u64_u32, ppm_scale_val]
  have h0_64 : (0#u64).val = 0 := rfl
  have h0_32 : (0#u32).val = 0 := rfl
  simp only [h0_64, h0_32]
  change (if 0 < c.base_rtt_ns.val then if 0 < c.target_ppm.val then if c.target_ppm.val ≤ HpccSpec.ppmScale
      then if 0 < c.ai_bytes.val then if 0 < c.max_stage.val then if 0 < c.min_rate_bps.val
      then if c.min_rate_bps.val ≤ c.max_rate_bps.val
      then ok (decide (0 < HpccSpec.windowMax (cfgOf c) ∧ HpccSpec.windowMax (cfgOf c) ≤ HpccSpec.maxU64))
      else ok false else ok false else ok false else ok false else ok false else ok false else ok false) =
    ok (decide (0 < c.base_rtt_ns.val) && decide (c.base_rtt_ns.val ≤ HpccSpec.maxU64) &&
      decide (0 < c.target_ppm.val) && decide (c.target_ppm.val ≤ HpccSpec.ppmScale) &&
      decide (0 < c.ai_bytes.val) && decide (c.ai_bytes.val ≤ HpccSpec.maxU64) &&
      decide (0 < c.max_stage.val) && decide (c.max_stage.val ≤ HpccSpec.maxU32) &&
      decide (0 < c.min_rate_bps.val) && decide (c.min_rate_bps.val ≤ c.max_rate_bps.val) &&
      decide (c.max_rate_bps.val ≤ HpccSpec.maxU64) && decide (c.int_bytes_per_hop.val ≤ HpccSpec.maxU64) &&
      decide (0 < HpccSpec.windowMax (cfgOf c)) && decide (HpccSpec.windowMax (cfgOf c) ≤ HpccSpec.maxU64))
  simp only [hb1, hb2, hb3, hb4, hb5, decide_true, Bool.and_true]
  by_cases h1 : 0 < c.base_rtt_ns.val <;>
  by_cases h2 : 0 < c.target_ppm.val <;>
  by_cases h3 : c.target_ppm.val ≤ HpccSpec.ppmScale <;>
  by_cases h4 : 0 < c.ai_bytes.val <;>
  by_cases h5 : 0 < c.max_stage.val <;>
  by_cases h6 : 0 < c.min_rate_bps.val <;>
  by_cases h7 : c.min_rate_bps.val ≤ c.max_rate_bps.val <;>
  by_cases h8 : 0 < HpccSpec.windowMax (cfgOf c) <;>
  by_cases h9 : HpccSpec.windowMax (cfgOf c) ≤ HpccSpec.maxU64 <;>
  simp [h1, h2, h3, h4, h5, h6, h7, h8, h9]

/-! ### Wire size, pacing interval, window bound, payload size, and ACK reachability -/

theorem int_wire_bytes_refines (c : hpcc.HpccConfig) (hops : U64) :
    ∃ o, hpcc.int_wire_bytes c hops = ok o ∧
      o.map (·.val) = HpccSpec.intWireBytes (cfgOf c) hops.val := by
  have h := U64.checked_mul_bv_spec hops c.int_bytes_per_hop
  refine ⟨U64.checked_mul hops c.int_bytes_per_hop, rfl, ?_⟩
  cases e : U64.checked_mul hops c.int_bytes_per_hop <;> rw [e] at h
  · simp only [U64.max_eq] at h
    have hgt : hops.val * c.int_bytes_per_hop.val > HpccSpec.maxU64 := by
      simp only [HpccSpec.maxU64]; omega
    simp [HpccSpec.intWireBytes, cfgOf, show ¬(hops.val * c.int_bytes_per_hop.val ≤ HpccSpec.maxU64) by omega]
  · rename_i v
    obtain ⟨hle, hv, _⟩ := h
    rw [U64.max_eq] at hle
    have hle' : hops.val * c.int_bytes_per_hop.val ≤ HpccSpec.maxU64 := by
      simp only [HpccSpec.maxU64]; omega
    simp [HpccSpec.intWireBytes, cfgOf, hle', hv]

theorem data_wire_bytes_refines (c : hpcc.HpccConfig) (hops payload : U64) :
    ∃ o, hpcc.data_wire_bytes c hops payload = ok o ∧
      o.map (·.val) = HpccSpec.dataWireBytes (cfgOf c) hops.val payload.val := by
  obtain ⟨oh, hoh, hohv⟩ := int_wire_bytes_refines c hops
  unfold hpcc.data_wire_bytes HpccSpec.dataWireBytes
  simp only [hoh, bind_ok]
  cases oh with
  | none =>
    simp only [Option.map_none] at hohv
    rw [← hohv]; exact ⟨none, rfl, rfl⟩
  | some overhead =>
    simp only [Option.map_some] at hohv
    rw [← hohv]
    have h := U64.checked_add_bv_spec payload overhead
    refine ⟨U64.checked_add payload overhead, rfl, ?_⟩
    cases e : U64.checked_add payload overhead <;> rw [e] at h
    · simp only [U64.max_eq] at h
      have hgt : payload.val + overhead.val > HpccSpec.maxU64 := by
        simp only [HpccSpec.maxU64]; omega
      simp [show ¬(payload.val + overhead.val ≤ HpccSpec.maxU64) by omega]
    · rename_i v
      obtain ⟨hle, hv, _⟩ := h
      rw [U64.max_eq] at hle
      have hle' : payload.val + overhead.val ≤ HpccSpec.maxU64 := by
        simp only [HpccSpec.maxU64]; omega
      simp [hle', hv]

theorem feedback_wire_bytes_refines (c : hpcc.HpccConfig) (hops ack_size : U64) :
    ∃ o, hpcc.feedback_wire_bytes c hops ack_size = ok o ∧
      o.map (·.val) = HpccSpec.feedbackWireBytes (cfgOf c) hops.val ack_size.val := by
  obtain ⟨oh, hoh, hohv⟩ := int_wire_bytes_refines c hops
  unfold hpcc.feedback_wire_bytes HpccSpec.feedbackWireBytes
  simp only [hoh, bind_ok]
  cases oh with
  | none =>
    simp only [Option.map_none] at hohv
    rw [← hohv]; exact ⟨none, rfl, rfl⟩
  | some overhead =>
    simp only [Option.map_some] at hohv
    rw [← hohv]
    have h := U64.checked_add_bv_spec ack_size overhead
    refine ⟨U64.checked_add ack_size overhead, rfl, ?_⟩
    cases e : U64.checked_add ack_size overhead <;> rw [e] at h
    · simp only [U64.max_eq] at h
      have hgt : ack_size.val + overhead.val > HpccSpec.maxU64 := by
        simp only [HpccSpec.maxU64]; omega
      simp [show ¬(ack_size.val + overhead.val ≤ HpccSpec.maxU64) by omega]
    · rename_i v
      obtain ⟨hle, hv, _⟩ := h
      rw [U64.max_eq] at hle
      have hle' : ack_size.val + overhead.val ≤ HpccSpec.maxU64 := by
        simp only [HpccSpec.maxU64]; omega
      simp [hle', hv]

theorem pacing_interval_ns_refines (wire_mtu max_rate : U64) :
    ∃ o, hpcc.pacing_interval_ns wire_mtu max_rate = ok o ∧
      o.map (·.val) = HpccSpec.pacingIntervalNs wire_mtu.val max_rate.val := by
  by_cases h0 : wire_mtu = 0#u64
  · refine ⟨none, by simp [hpcc.pacing_interval_ns, h0], ?_⟩
    have : wire_mtu.val = 0 := by rw [h0]; rfl
    simp [HpccSpec.pacingIntervalNs, this]
  · by_cases h1 : max_rate = 0#u64
    · refine ⟨none, by simp [hpcc.pacing_interval_ns, h0, h1], ?_⟩
      have : max_rate.val = 0 := by rw [h1]; rfl
      simp [HpccSpec.pacingIntervalNs, this]
    · have hw : wire_mtu.val ≠ 0 := fun h => h0 ((UScalar.eq_equiv _ _).mpr h)
      have hr : max_rate.val ≠ 0 := fun h => h1 ((UScalar.eq_equiv _ _).mpr h)
      have hwm := U64.le_max wire_mtu
      have hrm := U64.le_max max_rate
      obtain ⟨num, hnum, hnumv⟩ := u128_mul (UScalar.cast .U128 wire_mtu)
        (UScalar.cast .U128 hpcc.BITS_PER_BYTE_NS)
        (by rw [cast_u128_u64, cast_u128_u64]; exact u64_mul_fits_u128 _ _)
      rw [cast_u128_u64, cast_u128_u64, bits_per_byte_ns_val] at hnumv
      have hadd_fit : num.val + (UScalar.cast .U128 max_rate).val ≤ U128.max := by
        rw [hnumv, cast_u128_u64, U128.max_eq]; simp only [HpccSpec.bitsPerByteNs]; omega
      obtain ⟨s, hs, hsv⟩ := u128_add num (UScalar.cast .U128 max_rate) hadd_fit
      rw [hnumv, cast_u128_u64] at hsv
      obtain ⟨d, hd, hdv⟩ := u128_sub s 1#u128 (by rw [hsv, show (1#u128).val = 1 from rfl]; omega)
      rw [hsv, show (1#u128).val = 1 from rfl] at hdv
      obtain ⟨per, hper, hperv⟩ := u128_div d (UScalar.cast .U128 max_rate)
        (by rw [cast_u128_u64]; omega)
      rw [hdv, cast_u128_u64] at hperv
      have hmax : (UScalar.cast .U128 core.num.U64.MAX).val = HpccSpec.maxU64 := by
        rw [cast_u128_u64, u64_max_val]
      by_cases hbig : per > UScalar.cast .U128 core.num.U64.MAX
      · refine ⟨none, ?_, ?_⟩
        · simp only [hpcc.pacing_interval_ns, hpcc.paced_packet_cost, h0, h1, ↓reduceIte, lift, bind_ok,
            hnum, hs, hd, hper, hbig]
        · have hgt : per.val > HpccSpec.maxU64 := by
            rw [← hmax]; exact (UScalar.lt_equiv _ _).mp hbig
          simp only [Option.map_none, HpccSpec.pacingIntervalNs, hw, hr, or_self, ↓reduceIte]
          rw [← hperv]
          simp [show ¬(per.val ≤ HpccSpec.maxU64) by omega]
      · have hle : per.val ≤ HpccSpec.maxU64 := by
          have : ¬((UScalar.cast .U128 core.num.U64.MAX).val < per.val) :=
            fun h => hbig ((UScalar.lt_equiv _ _).mpr h)
          omega
        refine ⟨some (UScalar.cast .U64 per), ?_, ?_⟩
        · simp only [hpcc.pacing_interval_ns, hpcc.paced_packet_cost, h0, h1, ↓reduceIte, lift, bind_ok,
            hnum, hs, hd, hper, hbig]
        · simp only [Option.map_some, cast_u64_u128 hle, HpccSpec.pacingIntervalNs,
            hw, hr, or_self, ↓reduceIte]
          rw [← hperv]
          simp [hle]

theorem window_bound_refines (next_psn snd_una window_bytes : U64) :
    hpcc.window_bound next_psn snd_una window_bytes =
      ok (HpccSpec.windowBound next_psn.val snd_una.val window_bytes.val) := by
  simp only [hpcc.window_bound, HpccSpec.windowBound, lift, bind_ok,
    ge_iff_le, UScalar.le_equiv, u64_saturating_sub_val]

theorem packet_payload_bytes_refines (mtu total psn : U64) :
    ∃ r, hpcc.packet_payload_bytes mtu total psn = ok r ∧
      r.val = HpccSpec.packetPayloadBytes mtu.val total.val psn.val := by
  unfold hpcc.packet_payload_bytes HpccSpec.packetPayloadBytes
  simp only [lift, bind_ok, UScalar.lt_equiv, u64_saturating_sub_val]
  by_cases h : total.val - psn.val < mtu.val
  · refine ⟨core.num.U64.saturating_sub total psn, by simp [h], ?_⟩
    rw [u64_saturating_sub_val]; omega
  · refine ⟨mtu, by simp [h], by omega⟩

theorem can_reach_acks_refines (c : hpcc.HpccConfig) (mtu total rto ack_every : U64)
    (hvalid : HpccSpec.validConfig (cfgOf c) = true)
    (hmtu : 0 < mtu.val) (hack : 0 < ack_every.val) :
    hpcc.can_reach_acks c mtu total rto ack_every =
      ok (HpccSpec.canReachAcks (cfgOf c) mtu.val total.val rto.val ack_every.val) := by
  unfold hpcc.can_reach_acks HpccSpec.canReachAcks
  by_cases hrto : rto = 0#u64
  · have hrv : rto.val = 0 := by rw [hrto]; rfl
    have hrto_b : (rto != 0#u64) = false := by simp [hrto]
    by_cases ha1 : ack_every = 1#u64
    · have hav : ack_every.val = 1 := by rw [ha1]; rfl
      simp [hrto_b, ha1, hrv]
    · have hav : ack_every.val ≠ 1 := fun h => ha1 ((UScalar.eq_equiv _ _).mpr h)
      have hmtu0 : mtu ≠ 0#u64 := by
        intro h; have : mtu.val = 0 := by rw [h]; rfl
        omega
      have hack0 : ack_every ≠ 0#u64 := by
        intro h; have : ack_every.val = 0 := by rw [h]; rfl
        omega
      obtain ⟨pkts, hpkts, hpktsv⟩ := u64_div_ceil total mtu hmtu
      obtain ⟨wmin, hwmin, hwminv⟩ := window_min_refines c hvalid
      obtain ⟨mreach, hmreach, hmreachv⟩ := u64_div_ceil wmin mtu hmtu
      rw [hwminv] at hmreachv
      have ha1_b : (ack_every.val == 1) = false := beq_false_of_ne hav
      simp only [hrto_b, Bool.false_eq_true, ha1, hmtu0, hack0, ↓reduceIte, hpkts, hwmin, hmreach,
        bind_ok, hrv, ha1_b, ne_eq, not_true_eq_false, decide_false, Bool.false_or]
      by_cases hlt : ack_every < pkts
      · have hltv : ack_every.val < pkts.val := (UScalar.lt_equiv _ _).mp hlt
        simp only [hlt, ↓reduceIte, bind_ok, ge_iff_le, UScalar.le_equiv, hmreachv]
        rw [show min ack_every.val ((total.val + mtu.val - 1) / mtu.val) = ack_every.val by omega]
      · have hgev : pkts.val ≤ ack_every.val := by
          have := (UScalar.lt_equiv ack_every pkts).not.mp hlt; omega
        simp only [hlt, ↓reduceIte, bind_ok, ge_iff_le, UScalar.le_equiv, hmreachv, hpktsv]
        rw [show min ack_every.val ((total.val + mtu.val - 1) / mtu.val) = (total.val + mtu.val - 1) / mtu.val by omega]
  · have hrv : rto.val ≠ 0 := fun h => hrto ((UScalar.eq_equiv _ _).mpr h)
    have hrto_b : (rto != 0#u64) = true := by simp [hrto]
    simp [hrto_b, hrv]

/-! ### Exact 32-bit restoring division loop (`mul_div_floor_q32`) -/

private theorem mul_div_floor_q32_loop_spec :
    ∀ (k : Nat) (denom rem : U128) (frac : U64) (bit : U32),
      k ≤ 32 →
      bit.val + k = 32 →
      0 < denom.val →
      rem.val < denom.val →
      frac.val < 2 ^ bit.val →
      ∃ res, hpcc.mul_div_floor_q32_loop denom rem frac bit = ok res ∧
        res.val = frac.val * 2 ^ k + (rem.val * 2 ^ k) / denom.val ∧
        res.val < 2 ^ 32 := by
  intro k
  induction k with
  | zero =>
    intro denom rem frac bit _ hbit hden hrem hfrac
    have hnb : ¬(bit < 32#u32) := by
      intro hlt; have := (UScalar.lt_equiv _ _).mp hlt
      rw [show (32#u32).val = 32 from rfl] at this; omega
    refine ⟨frac, ?_, ?_, ?_⟩
    · unfold hpcc.mul_div_floor_q32_loop; simp [hnb]
    · simp [Nat.div_eq_of_lt hrem]
    · have : bit.val = 32 := by omega
      rwa [this] at hfrac
  | succ k ih =>
    intro denom rem frac bit hk hbit hden hrem hfrac
    have hlt32 : bit < 32#u32 := by
      apply (UScalar.lt_equiv _ _).mpr
      rw [show (32#u32).val = 32 from rfl]; omega
    obtain ⟨hi, hhi, hhiv, _⟩ := Protocols.success (U128.ShiftRight_IScalar_spec rem 127#i32
      (by decide) (by decide))
    rw [show (127#i32).toNat = 127 from rfl, Nat.shiftRight_eq_div_pow] at hhiv
    obtain ⟨doubled, hdoub, hdoubv, _⟩ := Protocols.success (U128.ShiftLeft_IScalar_spec rem 1#i32
      (by decide) (by decide))
    rw [show (1#i32).toNat = 1 from rfl, Nat.shiftLeft_eq, U128.size_eq] at hdoubv
    obtain ⟨frac1, hfrac1, hfrac1v, _⟩ := Protocols.success (U64.ShiftLeft_IScalar_spec frac 1#i32
      (by decide) (by decide))
    rw [show (1#i32).toNat = 1 from rfl, Nat.shiftLeft_eq, U64.size_eq] at hfrac1v
    have hfrac_lt31 : frac.val < 2 ^ 31 := by
      have hp : 2 ^ bit.val ≤ 2 ^ 31 := Nat.pow_le_pow_right (by omega) (by omega)
      omega
    have hfrac1_eq : frac1.val = 2 * frac.val := by
      rw [hfrac1v, Nat.mod_eq_of_lt (by omega)]; ring
    have hfrac_pow : frac.val * 2 + 1 < 2 ^ (bit.val + 1) := by
      have : 2 ^ (bit.val + 1) = 2 ^ bit.val * 2 := Nat.pow_succ _ _
      omega
    obtain ⟨bit1, hbit1, hbit1v⟩ := u32_add bit 1#u32 (by
      rw [show (1#u32).val = 1 from rfl, U32.max_eq]; omega)
    rw [show (1#u32).val = 1 from rfl] at hbit1v
    have hrem_bound : rem.val < 2 ^ 128 := by have := U128.le_max rem; omega
    have hden_bound : denom.val < 2 ^ 128 := by have := U128.le_max denom; omega
    have hstep :
        ∃ rem1 frac2,
          (if hi != 0#u128 then do
            let i1 ← core.num.U128.MAX - denom
            let i2 ← doubled + i1
            let rem2 ← i2 + 1#u128
            let frac3 ← lift (frac1 ||| 1#u64)
            ok (rem2, frac3)
           else if doubled >= denom then do
            let rem2 ← doubled - denom
            let frac3 ← lift (frac1 ||| 1#u64)
            ok (rem2, frac3)
           else ok (doubled, frac1)) = ok (rem1, frac2) ∧
          rem1.val = (2 * rem.val) % denom.val ∧
          frac2.val = 2 * frac.val + (2 * rem.val) / denom.val := by
      by_cases hhi0 : hi = 0#u128
      · have hhi_b : (hi != 0#u128) = false := by simp [hhi0]
        have hhi_zero : hi.val = 0 := by rw [hhi0]; rfl
        have hrem_lt : rem.val < 2 ^ 127 := by
          rw [hhiv] at hhi_zero
          by_contra hge
          push Not at hge
          have : 1 ≤ rem.val / 2 ^ 127 := Nat.div_pos hge (by positivity)
          omega
        have hdoub_eq : doubled.val = 2 * rem.val := by
          rw [hdoubv, Nat.mod_eq_of_lt (by omega)]; ring
        by_cases hge : doubled ≥ denom
        · have h2r_ge : denom.val ≤ 2 * rem.val := by
            rw [← hdoub_eq]; exact (UScalar.le_equiv _ _).mp hge
          obtain ⟨rem2, hrem2, hrem2v⟩ := u128_sub doubled denom (by omega)
          rw [hdoub_eq] at hrem2v
          have hdiv1 : (2 * rem.val) / denom.val = 1 := by
            rw [show 2 * rem.val = (2 * rem.val - denom.val) + denom.val by omega,
              Nat.add_div_right _ hden, Nat.div_eq_of_lt (by omega)]
          have hmod1 : (2 * rem.val) % denom.val = 2 * rem.val - denom.val := by
            conv_lhs => rw [show 2 * rem.val = (2 * rem.val - denom.val) + denom.val by omega]
            rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
          refine ⟨rem2, frac1 ||| 1#u64, ?_, by rw [hmod1, hrem2v], ?_⟩
          · simp only [hhi_b, Bool.false_eq_true, hge, ↓reduceIte, hrem2, lift, bind_ok]
          · rw [UScalar.val_or, hfrac1_eq, show (1#u64).val = 1 from rfl, nat_lor_mul_two_one, hdiv1]
        · have h2r_lt : 2 * rem.val < denom.val := by
            have : ¬(denom.val ≤ doubled.val) := fun h => hge ((UScalar.le_equiv _ _).mpr h)
            omega
          refine ⟨doubled, frac1, ?_, ?_, ?_⟩
          · simp only [hhi_b, Bool.false_eq_true, hge, ↓reduceIte]
          · rw [hdoub_eq, Nat.mod_eq_of_lt h2r_lt]
          · rw [hfrac1_eq, Nat.div_eq_of_lt h2r_lt, Nat.add_zero]
      · have hhi_b : (hi != 0#u128) = true := by simp [hhi0]
        have hhi_pos : hi.val ≠ 0 := fun hz => hhi0 ((UScalar.eq_equiv _ _).mpr hz)
        have hrem_ge : 2 ^ 127 ≤ rem.val := by
          rw [hhiv] at hhi_pos
          by_contra hlt; push Not at hlt
          exact hhi_pos (Nat.div_eq_of_lt hlt)
        have hdoub_eq : doubled.val = 2 * rem.val - 2 ^ 128 := by
          rw [hdoubv]
          have hpow128 : (340282366920938463463374607431768211456 : Nat) = 2 ^ 128 := by decide
          rw [hpow128]
          have h1 : rem.val * 2 ^ 1 = (2 * rem.val - 2 ^ 128) + 2 ^ 128 := by omega
          rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        obtain ⟨i1, hi1, hi1v⟩ := u128_sub core.num.U128.MAX denom (by
          rw [u128_max_val]; simp only [HpccSpec.maxU128]; omega)
        rw [u128_max_val] at hi1v
        obtain ⟨i2, hi2, hi2v⟩ := u128_add doubled i1 (by
          rw [hdoub_eq, hi1v, U128.max_eq]; simp only [HpccSpec.maxU128]; omega)
        rw [hdoub_eq, hi1v] at hi2v
        obtain ⟨rem2, hrem2, hrem2v⟩ := u128_add i2 1#u128 (by
          rw [hi2v, show (1#u128).val = 1 from rfl, U128.max_eq]; simp only [HpccSpec.maxU128]; omega)
        rw [hi2v, show (1#u128).val = 1 from rfl] at hrem2v
        have hrem2_eq : rem2.val = 2 * rem.val - denom.val := by
          simp only [HpccSpec.maxU128] at hrem2v; omega
        have hdiv1 : (2 * rem.val) / denom.val = 1 := by
          rw [show 2 * rem.val = (2 * rem.val - denom.val) + denom.val by omega,
            Nat.add_div_right _ hden, Nat.div_eq_of_lt (by omega)]
        have hmod1 : (2 * rem.val) % denom.val = 2 * rem.val - denom.val := by
          conv_lhs => rw [show 2 * rem.val = (2 * rem.val - denom.val) + denom.val by omega]
          rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        refine ⟨rem2, frac1 ||| 1#u64, ?_, by rw [hmod1, hrem2_eq], ?_⟩
        · simp only [hhi_b, ↓reduceIte, hi1, hi2, hrem2, lift, bind_ok]
        · rw [UScalar.val_or, hfrac1_eq, show (1#u64).val = 1 from rfl, nat_lor_mul_two_one, hdiv1]
    obtain ⟨rem1, frac2, hbranch, hrem1v, hfrac2v⟩ := hstep
    have hq_le1 : (2 * rem.val) / denom.val ≤ 1 := by
      have hlt2 : (2 * rem.val) / denom.val < 2 := (Nat.div_lt_iff_lt_mul hden).mpr (by omega)
      omega
    have hrem1_lt : rem1.val < denom.val := by rw [hrem1v]; exact Nat.mod_lt _ hden
    have hfrac2_lt : frac2.val < 2 ^ bit1.val := by rw [hbit1v, hfrac2v]; omega
    obtain ⟨res, hres, hresv, hres_lt⟩ := ih denom rem1 frac2 bit1
      (by omega) (by omega) hden hrem1_lt hfrac2_lt
    refine ⟨res, ?_, ?_, hres_lt⟩
    · unfold hpcc.mul_div_floor_q32_loop
      simp only [hlt32, ↓reduceIte, hhi, hdoub, hfrac1, hbranch, hbit1, bind_ok]
      exact hres
    · rw [hresv, hfrac2v, hrem1v]
      have hdecomp : 2 * rem.val = (2 * rem.val) / denom.val * denom.val + (2 * rem.val) % denom.val := by
        have := Nat.div_add_mod (2 * rem.val) denom.val
        rw [Nat.mul_comm] at this; omega
      have hnum : rem.val * 2 ^ (k + 1) =
          (2 * rem.val) / denom.val * 2 ^ k * denom.val + ((2 * rem.val) % denom.val) * 2 ^ k := by
        calc rem.val * 2 ^ (k + 1)
            = (2 * rem.val) * 2 ^ k := by rw [Nat.pow_succ]; ring
          _ = ((2 * rem.val) / denom.val * denom.val + (2 * rem.val) % denom.val) * 2 ^ k := by
              rw [← hdecomp]
          _ = (2 * rem.val) / denom.val * 2 ^ k * denom.val + ((2 * rem.val) % denom.val) * 2 ^ k := by
              ring
      rw [hnum, Nat.add_comm ((2 * rem.val) / denom.val * 2 ^ k * denom.val),
        Nat.add_mul_div_right _ _ hden, Nat.pow_succ]
      ring

theorem mul_div_floor_q32_refines (bytes denom_a denom_b : U64) :
    ∃ o, hpcc.mul_div_floor_q32 bytes denom_a denom_b = ok o ∧
      o.map (·.val) = HpccSpec.mulDivFloorQ32 bytes.val denom_a.val denom_b.val := by
  by_cases ha : denom_a = 0#u64
  · refine ⟨none, by simp [hpcc.mul_div_floor_q32, ha], ?_⟩
    have : denom_a.val = 0 := by rw [ha]; rfl
    simp [HpccSpec.mulDivFloorQ32, this]
  · by_cases hb : denom_b = 0#u64
    · refine ⟨none, by simp [hpcc.mul_div_floor_q32, ha, hb], ?_⟩
      have : denom_b.val = 0 := by rw [hb]; rfl
      simp [HpccSpec.mulDivFloorQ32, this]
    · have hav : 0 < denom_a.val := by
        have : denom_a.val ≠ 0 := fun h => ha ((UScalar.eq_equiv _ _).mpr h); omega
      have hbv : 0 < denom_b.val := by
        have : denom_b.val ≠ 0 := fun h => hb ((UScalar.eq_equiv _ _).mpr h); omega
      have hden_pos : 0 < denom_a.val * denom_b.val := Nat.mul_pos hav hbv
      obtain ⟨denom, hden, hdenv⟩ := u128_mul (UScalar.cast .U128 denom_a)
        (UScalar.cast .U128 denom_b)
        (by rw [cast_u128_u64, cast_u128_u64]; exact u64_mul_fits_u128 _ _)
      rw [cast_u128_u64, cast_u128_u64] at hdenv
      obtain ⟨prod, hprod, hprodv⟩ := u128_mul (UScalar.cast .U128 bytes)
        (UScalar.cast .U128 hpcc.BITS_PER_BYTE_NS)
        (by rw [cast_u128_u64, cast_u128_u64]; exact u64_mul_fits_u128 _ _)
      rw [cast_u128_u64, cast_u128_u64, bits_per_byte_ns_val] at hprodv
      obtain ⟨ip, hip, hipv⟩ := u128_div prod denom (by omega)
      have hq_decomp : prod.val * HpccSpec.q32One / denom.val =
          ip.val * 2 ^ 32 + (prod.val % denom.val) * 2 ^ 32 / denom.val := by
        have hdm : prod.val = ip.val * denom.val + prod.val % denom.val := by
          rw [hipv, Nat.mul_comm]; exact (Nat.div_add_mod prod.val denom.val).symm
        have hmul : prod.val * HpccSpec.q32One =
            (prod.val % denom.val) * 2 ^ 32 + ip.val * 2 ^ 32 * denom.val := by
          simp only [HpccSpec.q32One]
          calc prod.val * 2 ^ 32
              = (ip.val * denom.val + prod.val % denom.val) * 2 ^ 32 := by rw [← hdm]
            _ = (prod.val % denom.val) * 2 ^ 32 + ip.val * 2 ^ 32 * denom.val := by ring
        rw [hmul, Nat.add_mul_div_right _ _ (by omega)]
        ring
      have hrem_div_lt : (prod.val % denom.val) * 2 ^ 32 / denom.val < 2 ^ 32 := by
        apply (Nat.div_lt_iff_lt_mul (by omega)).mpr
        have hmlt : prod.val % denom.val < denom.val := Nat.mod_lt _ (by omega)
        have := Nat.mul_lt_mul_of_pos_right hmlt (show 0 < 2 ^ 32 by decide)
        omega
      have hq32_cast : (UScalar.cast .U128 4294967296#u64).val = 2 ^ 32 := by
        rw [cast_u128_u64]; decide
      by_cases hbig : ip ≥ UScalar.cast .U128 4294967296#u64
      · have hip_ge : 2 ^ 32 ≤ ip.val := by
          rw [← hq32_cast]; exact (UScalar.le_equiv _ _).mp hbig
        refine ⟨none, ?_, ?_⟩
        · simp only [hpcc.mul_div_floor_q32, ha, hb, ↓reduceIte, lift, bind_ok,
            hden, hprod, hip, q32_one_eq, hbig]
        · simp only [Option.map_none, HpccSpec.mulDivFloorQ32,
            show denom_a.val * denom_b.val ≠ 0 by omega, ↓reduceIte]
          rw [← hdenv, ← hprodv, hq_decomp]
          have hgt : HpccSpec.maxU64 < ip.val * 2 ^ 32 + (prod.val % denom.val) * 2 ^ 32 / denom.val := by
            calc HpccSpec.maxU64
                < 2 ^ 32 * 2 ^ 32 := by decide
              _ ≤ ip.val * 2 ^ 32 := Nat.mul_le_mul_right _ hip_ge
              _ ≤ ip.val * 2 ^ 32 + (prod.val % denom.val) * 2 ^ 32 / denom.val := Nat.le_add_right _ _
          simp only [show ¬(ip.val * 2 ^ 32 + (prod.val % denom.val) * 2 ^ 32 / denom.val ≤ HpccSpec.maxU64) by omega,
            ↓reduceIte]
      · have hip_lt : ip.val < 2 ^ 32 := by
          have : ¬((UScalar.cast .U128 4294967296#u64).val ≤ ip.val) :=
            fun h => hbig ((UScalar.le_equiv _ _).mpr h)
          omega
        obtain ⟨rem, hrem, hremv⟩ := u128_rem prod denom (by omega)
        have hrem_lt : rem.val < denom.val := by rw [hremv]; exact Nat.mod_lt _ (by omega)
        obtain ⟨frac, hfrac, hfracv, hfrac_lt⟩ := mul_div_floor_q32_loop_spec 32 denom rem 0#u64 0#u32
          (by omega) (by decide) (by omega) hrem_lt (by decide)
        rw [show (0#u64).val = 0 from rfl, Nat.zero_mul, Nat.zero_add, hremv] at hfracv
        have hip_fit : ip.val ≤ HpccSpec.maxU64 := by simp only [HpccSpec.maxU64]; omega
        obtain ⟨hi, hhi, hhiv, _⟩ := Protocols.success (U64.ShiftLeft_IScalar_spec
          (UScalar.cast .U64 ip) 32#i32 (by decide) (by decide))
        rw [show (32#i32).toNat = 32 from rfl, Nat.shiftLeft_eq, U64.size_eq,
          cast_u64_u128 hip_fit] at hhiv
        have hhi_eq : hi.val = ip.val * 2 ^ 32 := by
          rw [hhiv, Nat.mod_eq_of_lt]
          calc ip.val * 2 ^ 32
              < 2 ^ 32 * 2 ^ 32 := Nat.mul_lt_mul_of_pos_right hip_lt (by decide)
            _ = 18446744073709551616 := by decide
        have hfit_q : ip.val * 2 ^ 32 + (prod.val % denom.val) * 2 ^ 32 / denom.val ≤ HpccSpec.maxU64 := by
          have hip_le : ip.val ≤ 2 ^ 32 - 1 := by omega
          have h1 : ip.val * 2 ^ 32 ≤ (2 ^ 32 - 1) * 2 ^ 32 := Nat.mul_le_mul_right _ hip_le
          have h2 : (prod.val % denom.val) * 2 ^ 32 / denom.val ≤ 2 ^ 32 - 1 := by omega
          have h3 : (2 ^ 32 - 1 : Nat) * 2 ^ 32 + (2 ^ 32 - 1) = HpccSpec.maxU64 := by
            unfold HpccSpec.maxU64; norm_num
          calc ip.val * 2 ^ 32 + (prod.val % denom.val) * 2 ^ 32 / denom.val
              ≤ (2 ^ 32 - 1) * 2 ^ 32 + (2 ^ 32 - 1) := Nat.add_le_add h1 h2
            _ = HpccSpec.maxU64 := h3
        refine ⟨some (hi ||| frac), ?_, ?_⟩
        · simp only [hpcc.mul_div_floor_q32, ha, hb, ↓reduceIte, lift, bind_ok,
            hden, hprod, hip, q32_one_eq, hbig, hrem, hfrac, hhi]
        · simp only [Option.map_some, UScalar.val_or, hhi_eq,
            HpccSpec.mulDivFloorQ32, show denom_a.val * denom_b.val ≠ 0 by omega, ↓reduceIte]
          rw [nat_lor_shift32 ip.val frac.val hfrac_lt, hfracv, ← hdenv, ← hprodv, hq_decomp]
          simp only [hfit_q, ↓reduceIte]

/-! ### `link_util_q32`, `ewma_q32`, and `compute_wind` -/

theorem link_util_q32_refines (base_rtt : U64) (prev curr : hpcc.HpccIntHop) (rate : U64) :
    ∃ o, hpcc.link_util_q32 base_rtt prev curr rate = ok o ∧
      o.map (·.val) = HpccSpec.linkUtilQ32 base_rtt.val (hopOf prev) (hopOf curr) rate.val := by
  by_cases hts : curr.ts_ns ≤ prev.ts_ns
  · have htsv : curr.ts_ns.val ≤ prev.ts_ns.val := (UScalar.le_equiv _ _).mp hts
    refine ⟨none, by simp [hpcc.link_util_q32, hts], ?_⟩
    simp [HpccSpec.linkUtilQ32, hopOf, htsv]
  · have htsv : prev.ts_ns.val < curr.ts_ns.val := by
      have := (UScalar.le_equiv curr.ts_ns prev.ts_ns).not.mp hts; omega
    by_cases htx : curr.tx_bytes < prev.tx_bytes
    · have htxv : curr.tx_bytes.val < prev.tx_bytes.val := (UScalar.lt_equiv _ _).mp htx
      refine ⟨none, by simp [hpcc.link_util_q32, hts, htx], ?_⟩
      simp [HpccSpec.linkUtilQ32, hopOf, htxv]
    · have htxv : prev.tx_bytes.val ≤ curr.tx_bytes.val := by
        have := (UScalar.lt_equiv curr.tx_bytes prev.tx_bytes).not.mp htx; omega
      obtain ⟨dt, hdt, hdtv⟩ := u64_sub curr.ts_ns prev.ts_ns (by omega)
      obtain ⟨dtx, hdtx, hdtxv⟩ := u64_sub curr.tx_bytes prev.tx_bytes (by omega)
      let q_min : U64 := if curr.qlen_bytes < prev.qlen_bytes then curr.qlen_bytes else prev.qlen_bytes
      have hqmin_val : q_min.val = min curr.qlen_bytes.val prev.qlen_bytes.val := by
        simp only [q_min]
        by_cases hq : curr.qlen_bytes < prev.qlen_bytes
        · have hqv := (UScalar.lt_equiv _ _).mp hq
          simp [hq, Nat.min_eq_left (Nat.le_of_lt hqv)]
        · have hqv : prev.qlen_bytes.val ≤ curr.qlen_bytes.val := by
            have := (UScalar.lt_equiv curr.qlen_bytes prev.qlen_bytes).not.mp hq; omega
          simp [hq, Nat.min_eq_right hqv]
      have hqmin_ok :
          (if curr.qlen_bytes < prev.qlen_bytes then ok curr.qlen_bytes else ok prev.qlen_bytes) =
            ok q_min := by
        simp only [q_min]; split <;> rfl
      obtain ⟨oq, hoq, hoqv⟩ := mul_div_floor_q32_refines q_min rate base_rtt
      rw [hqmin_val] at hoqv
      obtain ⟨otx, hotx, hotxv⟩ := mul_div_floor_q32_refines dtx rate dt
      rw [hdtxv, hdtv] at hotxv
      have hguard : ¬(curr.ts_ns.val ≤ prev.ts_ns.val ∨ curr.tx_bytes.val < prev.tx_bytes.val) := by
        omega
      unfold hpcc.link_util_q32 HpccSpec.linkUtilQ32
      simp only [hts, htx, ↓reduceIte, hdt, hdtx, hqmin_ok, hoq, bind_ok, hopOf, hguard]
      cases oq with
      | none =>
        simp only [Option.map_none] at hoqv
        rw [← hoqv]; exact ⟨none, rfl, rfl⟩
      | some q_term =>
        simp only [Option.map_some] at hoqv
        rw [← hoqv]
        simp only [hotx, bind_ok]
        cases otx with
        | none =>
          simp only [Option.map_none] at hotxv
          rw [← hotxv]; exact ⟨none, rfl, rfl⟩
        | some tx_term =>
          simp only [Option.map_some] at hotxv
          rw [← hotxv]
          have hadd := U64.checked_add_bv_spec q_term tx_term
          refine ⟨U64.checked_add q_term tx_term, rfl, ?_⟩
          cases e : U64.checked_add q_term tx_term <;> rw [e] at hadd
          · simp only [U64.max_eq] at hadd
            have hgt : q_term.val + tx_term.val > HpccSpec.maxU64 := by
              simp only [HpccSpec.maxU64]; omega
            simp [show ¬(q_term.val + tx_term.val ≤ HpccSpec.maxU64) by omega]
          · rename_i sum
            obtain ⟨hle, hsumv, _⟩ := hadd
            rw [U64.max_eq] at hle
            have hle' : q_term.val + tx_term.val ≤ HpccSpec.maxU64 := by
              simp only [HpccSpec.maxU64]; omega
            simp [hle', hsumv]

theorem ewma_q32_refines (base_rtt prev_u u_max dt : U64) (hrtt : 0 < base_rtt.val) :
    ∃ r, hpcc.ewma_q32 base_rtt prev_u u_max dt = ok r ∧
      r.val = HpccSpec.ewmaQ32 base_rtt.val prev_u.val u_max.val dt.val := by
  have hrtt_ne : base_rtt ≠ 0#u64 := by
    intro h; have : base_rtt.val = 0 := by rw [h]; rfl
    omega
  let tau : U64 := if dt < base_rtt then dt else base_rtt
  have htau_ok : (if dt < base_rtt then ok dt else ok base_rtt) = ok tau := by
    simp only [tau]; split <;> rfl
  have htau_val : tau.val = min dt.val base_rtt.val := by
    simp only [tau]
    by_cases h : dt < base_rtt
    · have hv := (UScalar.lt_equiv _ _).mp h
      simp [h, Nat.min_eq_left (Nat.le_of_lt hv)]
    · have hv : base_rtt.val ≤ dt.val := by
        have := (UScalar.lt_equiv dt base_rtt).not.mp h; omega
      simp [h, Nat.min_eq_right hv]
  have htau_le : tau.val ≤ base_rtt.val := by rw [htau_val]; exact Nat.min_le_right _ _
  obtain ⟨keep, hkeep, hkeepv⟩ := u64_sub base_rtt tau htau_le
  obtain ⟨t1, ht1, ht1v⟩ := u128_mul (UScalar.cast .U128 keep) (UScalar.cast .U128 prev_u)
    (by rw [cast_u128_u64, cast_u128_u64]; exact u64_mul_fits_u128 _ _)
  rw [cast_u128_u64, cast_u128_u64] at ht1v
  obtain ⟨t2, ht2, ht2v⟩ := u128_mul (UScalar.cast .U128 tau) (UScalar.cast .U128 u_max)
    (by rw [cast_u128_u64, cast_u128_u64]; exact u64_mul_fits_u128 _ _)
  rw [cast_u128_u64, cast_u128_u64] at ht2v
  have hsum_fit : t1.val + t2.val ≤ U128.max := by
    rw [ht1v, ht2v, hkeepv, U128.max_eq]
    have hp := u64_val_le prev_u
    have hu := u64_val_le u_max
    have hb := u64_val_le base_rtt
    have h1 : (base_rtt.val - tau.val) * prev_u.val ≤ (base_rtt.val - tau.val) * HpccSpec.maxU64 :=
      Nat.mul_le_mul_left _ hp
    have h2 : tau.val * u_max.val ≤ tau.val * HpccSpec.maxU64 :=
      Nat.mul_le_mul_left _ hu
    have h3 : (base_rtt.val - tau.val) * HpccSpec.maxU64 + tau.val * HpccSpec.maxU64 = base_rtt.val * HpccSpec.maxU64 := by
      rw [← Nat.add_mul, Nat.sub_add_cancel htau_le]
    have h4 : base_rtt.val * HpccSpec.maxU64 ≤ HpccSpec.maxU64 * HpccSpec.maxU64 := Nat.mul_le_mul_right _ hb
    have h5 : HpccSpec.maxU64 * HpccSpec.maxU64 ≤ 2 ^ 128 - 1 := by decide
    omega
  obtain ⟨num, hnum, hnumv⟩ := u128_add t1 t2 hsum_fit
  rw [ht1v, ht2v, hkeepv, htau_val] at hnumv
  obtain ⟨q, hq, hqv⟩ := u128_div num (UScalar.cast .U128 base_rtt)
    (by rw [cast_u128_u64]; omega)
  rw [hnumv, cast_u128_u64] at hqv
  have hq_fits : q.val ≤ HpccSpec.maxU64 := by
    rw [hqv]
    exact HpccSpec.ewmaQ32_fits_u64 base_rtt.val prev_u.val u_max.val dt.val hrtt
      (u64_val_le prev_u) (u64_val_le u_max)
  refine ⟨UScalar.cast .U64 q, ?_, ?_⟩
  · simp only [hpcc.ewma_q32, hrtt_ne, ↓reduceIte, htau_ok, hkeep, lift, bind_ok,
      ht1, ht2, hnum, hq]
  · rw [cast_u64_u128 hq_fits, hqv]; rfl

theorem compute_wind_refines (c : hpcc.HpccConfig) (wc : U64) (inc_stage : U32) (u_next : U64)
    (hvalid : HpccSpec.validConfig (cfgOf c) = true) :
    ∃ w st, hpcc.compute_wind c wc inc_stage u_next = ok (w, st) ∧
      (w.val, st.val) = HpccSpec.computeWind (cfgOf c) wc.val inc_stage.val u_next.val := by
  have hwmax_fit : HpccSpec.windowMax (cfgOf c) ≤ HpccSpec.maxU64 := by
    simp only [HpccSpec.validConfig, Bool.and_eq_true, decide_eq_true_eq] at hvalid; omega
  obtain ⟨eta, heta, hetav⟩ := target_q32_refines c
  have hbranch_mul : ∀ (hcond : u_next.val ≥ eta.val ∨ inc_stage.val ≥ c.max_stage.val),
      ∃ w,
        (if u_next = 0#u64 then do
          let i ← hpcc.window_max c
          ok (i, 0#u32)
         else do
          let i ← lift (UScalar.cast .U128 wc)
          let i1 ← lift (UScalar.cast .U128 eta)
          let i2 ← i * i1
          let i3 ← lift (UScalar.cast .U128 u_next)
          let scaled ← i2 / i3
          let i4 ← lift (UScalar.cast .U128 c.ai_bytes)
          let candidate ← scaled + i4
          let i5 ← hpcc.clamp_window_u128 c candidate
          ok (i5, 0#u32)) = ok (w, 0#u32) ∧
        (w.val, (0#u32).val) = HpccSpec.computeWind (cfgOf c) wc.val inc_stage.val u_next.val := by
    intro hcond
    have hcond' : u_next.val ≥ HpccSpec.targetQ32 (cfgOf c) ∨ inc_stage.val ≥ (cfgOf c).maxStage := by
      rw [← hetav]; exact hcond
    by_cases hu0 : u_next = 0#u64
    · have hu0v : u_next.val = 0 := by rw [hu0]; rfl
      obtain ⟨wmax, hwmax, hwmaxv⟩ := window_max_refines c hwmax_fit
      refine ⟨wmax, by simp [hu0, hwmax], ?_⟩
      simp only [HpccSpec.computeWind, hcond', ↓reduceIte]
      simp only [hu0v, ↓reduceIte, hwmaxv]; rfl
    · have hu_pos : 0 < u_next.val := by
        have : u_next.val ≠ 0 := fun h => hu0 ((UScalar.eq_equiv _ _).mpr h); omega
      obtain ⟨m, hm, hmv⟩ := u128_mul (UScalar.cast .U128 wc) (UScalar.cast .U128 eta)
        (by rw [cast_u128_u64, cast_u128_u64]; exact u64_mul_fits_u128 _ _)
      rw [cast_u128_u64, cast_u128_u64, hetav] at hmv
      obtain ⟨sc, hsc, hscv⟩ := u128_div m (UScalar.cast .U128 u_next)
        (by rw [cast_u128_u64]; omega)
      rw [hmv, cast_u128_u64] at hscv
      have hsc_le : sc.val ≤ wc.val * HpccSpec.q32One := by
        rw [hscv]
        have heta_le := HpccSpec.targetQ32_le_one hvalid
        have h1 : wc.val * HpccSpec.targetQ32 (cfgOf c) / u_next.val ≤
            wc.val * HpccSpec.targetQ32 (cfgOf c) := Nat.div_le_self _ _
        have h2 : wc.val * HpccSpec.targetQ32 (cfgOf c) ≤ wc.val * HpccSpec.q32One :=
          Nat.mul_le_mul_left _ heta_le
        omega
      have hcand_fit : sc.val + (UScalar.cast .U128 c.ai_bytes).val ≤ U128.max := by
        rw [cast_u128_u64, U128.max_eq]
        have hwc := u64_val_le wc
        have hai := u64_val_le c.ai_bytes
        have hmul : wc.val * HpccSpec.q32One ≤ HpccSpec.maxU64 * HpccSpec.q32One :=
          Nat.mul_le_mul_right _ hwc
        have hbound : HpccSpec.maxU64 * HpccSpec.q32One + HpccSpec.maxU64 ≤ 2 ^ 128 - 1 := by decide
        omega
      obtain ⟨cand, hcand, hcandv⟩ := u128_add sc (UScalar.cast .U128 c.ai_bytes) hcand_fit
      rw [hscv, cast_u128_u64] at hcandv
      obtain ⟨w, hw, hwv⟩ := clamp_window_u128_refines c cand hvalid
      rw [hcandv] at hwv
      refine ⟨w, by simp only [hu0, ↓reduceIte, lift, bind_ok, hm, hsc, hcand, hw], ?_⟩
      have hu_ne0 : u_next.val ≠ 0 := by omega
      simp only [HpccSpec.computeWind, hcond', ↓reduceIte, hu_ne0, Prod.mk.injEq]
      exact ⟨hwv, rfl⟩
  by_cases h1 : u_next ≥ eta
  · have h1v : u_next.val ≥ eta.val := (UScalar.le_equiv _ _).mp h1
    obtain ⟨w, hrun, hval⟩ := hbranch_mul (Or.inl h1v)
    refine ⟨w, 0#u32, ?_, hval⟩
    simp only [hpcc.compute_wind, heta, bind_ok, h1, ↓reduceIte, hrun]
  · by_cases h2 : inc_stage ≥ c.max_stage
    · have h2v : inc_stage.val ≥ c.max_stage.val := (UScalar.le_equiv _ _).mp h2
      obtain ⟨w, hrun, hval⟩ := hbranch_mul (Or.inr h2v)
      refine ⟨w, 0#u32, ?_, hval⟩
      simp only [hpcc.compute_wind, heta, bind_ok, h1, h2, ↓reduceIte, hrun]
    · have h1v : u_next.val < HpccSpec.targetQ32 (cfgOf c) := by
        have := (UScalar.le_equiv eta u_next).not.mp h1; rw [hetav] at this; omega
      have h2v : inc_stage.val < c.max_stage.val := by
        have := (UScalar.le_equiv c.max_stage inc_stage).not.mp h2; omega
      have hadd_fit : (UScalar.cast .U128 wc).val + (UScalar.cast .U128 c.ai_bytes).val ≤ U128.max := by
        rw [cast_u128_u64, cast_u128_u64, U128.max_eq]
        have hwc := U64.le_max wc; have hai := U64.le_max c.ai_bytes; omega
      obtain ⟨cand, hcand, hcandv⟩ := u128_add (UScalar.cast .U128 wc)
        (UScalar.cast .U128 c.ai_bytes) hadd_fit
      rw [cast_u128_u64, cast_u128_u64] at hcandv
      obtain ⟨w, hw, hwv⟩ := clamp_window_u128_refines c cand hvalid
      rw [hcandv] at hwv
      obtain ⟨st, hst, hstv⟩ := u32_add inc_stage 1#u32 (by
        have hm := U32.le_max c.max_stage
        rw [show (1#u32).val = 1 from rfl, U32.max_eq]; omega)
      rw [show (1#u32).val = 1 from rfl] at hstv
      refine ⟨w, st, ?_, ?_⟩
      · simp only [hpcc.compute_wind, heta, bind_ok, h1, h2, ↓reduceIte, lift, hcand, hw, hst]
      · have hnc : ¬(u_next.val ≥ HpccSpec.targetQ32 (cfgOf c) ∨ inc_stage.val ≥ (cfgOf c).maxStage) := by
          change ¬(u_next.val ≥ HpccSpec.targetQ32 (cfgOf c) ∨ inc_stage.val ≥ c.max_stage.val)
          omega
        simp only [HpccSpec.computeWind, hnc, ↓reduceIte, Prod.mk.injEq]
        exact ⟨hwv, hstv⟩

end HpccProof
