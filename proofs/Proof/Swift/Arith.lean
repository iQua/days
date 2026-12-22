import Proof.Swift.Spec
import Proof.Swift.Funs
import Proof.Words

/-!
# Swift arithmetic, bit-field, and fixed-point refinement lemmas

Shared word/cast lemmas and exact refinement of the base arithmetic helpers in
`executor/src/swift.rs` (`div_ceil_u128`, `div_ceil_u64`, `clamp_u64`,
`clamp_u128_to_u64`, `packet_size`, `aligned`, `ema_update_u64`, `ema_update_u128`).
-/

namespace SwiftProof

open Aeneas Aeneas.Std Result Protocols RustSwift SwiftSpec

set_option maxHeartbeats 800000

@[simp] theorem u64_max_val : U64.max = SwiftSpec.maxU64 := by
  rw [U64.max_eq]; rfl

@[simp] theorem u32_max_val : U32.max = SwiftSpec.maxU32 := by
  rw [U32.max_eq]; rfl

@[simp] theorem u128_max_val : U128.max = 2 ^ 128 - 1 := by
  rw [U128.max_eq]; norm_num

theorem usize_max_ge_u32 : 2 ^ 32 - 1 ≤ Usize.max := by
  cases System.Platform.numBits_eq <;> simp_all [Usize.max, Usize.numBits]

theorem usize_max_le_u64 : Usize.max ≤ 2 ^ 64 - 1 := by
  cases System.Platform.numBits_eq <;> simp_all [Usize.max, Usize.numBits]

@[simp] theorem q16_val : swift.SWIFT_Q16.val = SwiftSpec.Q16 := by
  simp [swift.SWIFT_Q16, SwiftSpec.Q16]

@[simp] theorem max_cwnd_packets_val : swift.SWIFT_MAX_CWND_PACKETS.val = SwiftSpec.maxCwndPacketsBound := by
  simp [swift.SWIFT_MAX_CWND_PACKETS, SwiftSpec.maxCwndPacketsBound]

@[simp] theorem max_rx_packets_val : swift.SWIFT_MAX_RX_PACKETS.val = SwiftSpec.maxRxPacketsBound := by
  simp [swift.SWIFT_MAX_RX_PACKETS, SwiftSpec.maxRxPacketsBound]

@[simp] theorem retx_limit_val : swift.SWIFT_RETRANSMIT_LIMIT.val = SwiftSpec.retransmitLimit := by
  simp [swift.SWIFT_RETRANSMIT_LIMIT, SwiftSpec.retransmitLimit]

@[simp] theorem retx_scalar_val : swift.SWIFT_RETRANSMIT_TIMEOUT_SCALAR.val = SwiftSpec.retransmitTimeoutScalar := by
  simp [swift.SWIFT_RETRANSMIT_TIMEOUT_SCALAR, SwiftSpec.retransmitTimeoutScalar]

@[simp] theorem scale_table_len_val : swift.SWIFT_SCALE_TABLE_LEN.val = SwiftSpec.scaleTableLen := by
  simp [swift.SWIFT_SCALE_TABLE_LEN, SwiftSpec.scaleTableLen]

@[simp] theorem max_rx_level_val : swift.SWIFT_MAX_RX_LEVEL.val = SwiftSpec.maxRxLevel := by
  simp [swift.SWIFT_MAX_RX_LEVEL, SwiftSpec.maxRxLevel]

@[simp] theorem ns_per_sec_val : swift.SWIFT_NS_PER_SECOND.val = SwiftSpec.nsPerSecond := by
  simp [swift.SWIFT_NS_PER_SECOND, SwiftSpec.nsPerSecond]

@[simp] theorem nic_inc_val : swift.SWIFT_NIC_INCREASE.val = 0 := by
  simp [swift.SWIFT_NIC_INCREASE]

@[simp] theorem nic_dec_val : swift.SWIFT_NIC_DECREASE.val = 1 := by
  simp [swift.SWIFT_NIC_DECREASE]

@[simp] theorem level_shift_val : swift.SWIFT_LEVEL_SHIFT.val = 56 := by
  simp [swift.SWIFT_LEVEL_SHIFT]

@[simp] theorem level_mask_val : swift.SWIFT_LEVEL_MASK.val = 31 := by
  simp [swift.SWIFT_LEVEL_MASK]

private theorem u64_shl_one_const (k : I32) (n : Nat) (hlo : 0 ≤ k.val) (hhi : k.val < 64)
    (hn : IScalar.toNat k = n) :
    ∃ z, (1#u64 <<< k : Result U64) = ok z ∧ z.val = 2 ^ n := by
  obtain ⟨z, hz, hzv, _⟩ := success (U64.ShiftLeft_IScalar_spec 1#u64 k hlo (by simpa [U64.numBits] using hhi))
  refine ⟨z, hz, ?_⟩
  have h1 : (1#u64).val = 1 := rfl
  have hn_lt : n < 64 := by
    have : (IScalar.toNat k : Int) = k.val := Int.toNat_of_nonneg hlo
    omega
  rw [hzv, h1, hn, Nat.shiftLeft_eq, Nat.one_mul, U64.size]
  exact Nat.mod_eq_of_lt (Nat.pow_lt_pow_right (by omega) (by simpa [U64.numBits] using hn_lt))

theorem swift_max_time_ns_ok :
    swift.SWIFT_MAX_TIME_NS = ok (U64.ofNat SwiftSpec.maxSwiftTimeNs (by decide)) := by
  unfold swift.SWIFT_MAX_TIME_NS
  obtain ⟨s, hs, hsv⟩ := u64_shl_one_const 56#i32 56 (by decide) (by decide) (by decide)
  obtain ⟨d, hd, hdv, _⟩ := success (U64.sub_spec (x := s) (y := 1#u64) (by rw [hsv]; decide))
  simp only [hs, bind_ok, hd]
  congr 1; apply UScalar.eq_of_val_eq
  rw [hdv, hsv]; decide

theorem swift_time_mask_ok :
    swift.SWIFT_TIME_MASK = ok (U64.ofNat SwiftSpec.maxSwiftTimeNs (by decide)) := by
  unfold swift.SWIFT_TIME_MASK
  simpa [swift.SWIFT_MAX_TIME_NS] using swift_max_time_ns_ok

theorem swift_departed_bit_ok :
    swift.SWIFT_DEPARTED_BIT = ok (U64.ofNat (2 ^ 61) (by decide)) := by
  unfold swift.SWIFT_DEPARTED_BIT
  obtain ⟨s, hs, hsv⟩ := u64_shl_one_const 61#i32 61 (by decide) (by decide) (by decide)
  rw [hs]; congr 1; apply UScalar.eq_of_val_eq
  rw [hsv]; rfl

theorem swift_meta_reserved_mask_ok :
    swift.SWIFT_META_RESERVED_MASK = ok (U64.ofNat (2 ^ 64 - 2 ^ 62) (by decide)) := by
  unfold swift.SWIFT_META_RESERVED_MASK
  obtain ⟨s, hs, hsv⟩ := u64_shl_one_const 62#i32 62 (by decide) (by decide) (by decide)
  obtain ⟨d, hd, hdv, _⟩ := success (U64.sub_spec (x := s) (y := 1#u64) (by rw [hsv]; decide))
  have hd_eq : d = U64.ofNat (2 ^ 62 - 1) (by decide) :=
    UScalar.eq_of_val_eq (by rw [hdv, hsv]; decide)
  simp only [hs, bind_ok, hd, hd_eq]
  congr 1

@[simp] theorem cast_u64_u128 (x : U64) : (UScalar.cast .U128 x).val = x.val := by
  rw [UScalar.cast_val_eq, Nat.mod_eq_of_lt]; scalar_tac

@[simp] theorem cast_u32_u128 (x : U32) : (UScalar.cast .U128 x).val = x.val := by
  rw [UScalar.cast_val_eq, Nat.mod_eq_of_lt]; scalar_tac

@[simp] theorem cast_u8_u128 (x : U8) : (UScalar.cast .U128 x).val = x.val := by
  rw [UScalar.cast_val_eq, Nat.mod_eq_of_lt]; scalar_tac

@[simp] theorem cast_u32_u64 (x : U32) : (UScalar.cast .U64 x).val = x.val := by
  rw [UScalar.cast_val_eq, Nat.mod_eq_of_lt]; scalar_tac

@[simp] theorem cast_u8_u64 (x : U8) : (UScalar.cast .U64 x).val = x.val := by
  rw [UScalar.cast_val_eq, Nat.mod_eq_of_lt]; scalar_tac

@[simp] theorem cast_u32_usize (x : U32) : (UScalar.cast .Usize x).val = x.val := by
  rw [UScalar.cast_val_eq, Nat.mod_eq_of_lt]; scalar_tac

@[simp] theorem cast_usize_u64 (x : Usize) : (UScalar.cast .U64 x).val = x.val := by
  rw [UScalar.cast_val_eq, Nat.mod_eq_of_lt]
  have hx := x.hBounds
  cases System.Platform.numBits_eq with
  | inl h32 => simp only [UScalarTy.Usize_numBits_eq, UScalarTy.U64_numBits_eq, h32] at hx ⊢; omega
  | inr h64 => simp only [UScalarTy.Usize_numBits_eq, UScalarTy.U64_numBits_eq, h64] at hx ⊢; exact hx

theorem cast_u128_u64 {x : U128} (h : x.val ≤ U64.max) : (UScalar.cast .U64 x).val = x.val := by
  rw [UScalar.cast_val_eq, Nat.mod_eq_of_lt]; scalar_tac

theorem cast_u128_u8 {x : U128} (h : x.val ≤ U8.max) : (UScalar.cast .U8 x).val = x.val := by
  rw [UScalar.cast_val_eq, Nat.mod_eq_of_lt]; scalar_tac

theorem cast_u64_u8 {x : U64} (h : x.val ≤ U8.max) : (UScalar.cast .U8 x).val = x.val := by
  rw [UScalar.cast_val_eq, Nat.mod_eq_of_lt]; scalar_tac

theorem cast_u64_u32 {x : U64} (h : x.val ≤ U32.max) : (UScalar.cast .U32 x).val = x.val := by
  rw [UScalar.cast_val_eq, Nat.mod_eq_of_lt]; scalar_tac

theorem cast_usize_u32 {x : Usize} (h : x.val ≤ U32.max) : (UScalar.cast .U32 x).val = x.val := by
  rw [UScalar.cast_val_eq, Nat.mod_eq_of_lt]; scalar_tac

/-- `divCeil` identity avoiding `a + b - 1` overflow for positive `a, b`. -/
theorem divCeil_pos_eq {a b : Nat} (ha : 0 < a) (hb : 0 < b) :
    SwiftSpec.divCeil a b = (a - 1) / b + 1 := by
  unfold SwiftSpec.divCeil
  rw [ite_eq_right (by omega)]
  have h1 : a + b - 1 = (a - 1) + b := by omega
  rw [h1, Nat.add_div_right _ hb]

theorem div_ceil_u128_refines (a b : U128) :
    ∃ r, swift.div_ceil_u128 a b = ok r ∧ r.val = SwiftSpec.divCeil a.val b.val := by
  unfold swift.div_ceil_u128
  by_cases hb : b = 0#u128
  · refine ⟨0#u128, by simp [hb], ?_⟩
    have hb0 : b.val = 0 := by rw [hb]; rfl
    simp [SwiftSpec.divCeil, hb0]
  · have hb_pos : 0 < b.val := by
      rcases Nat.eq_zero_or_pos b.val with h | h
      · exact absurd (UScalar.eq_of_val_eq (by rw [h]; rfl)) hb
      · exact h
    by_cases ha : a = 0#u128
    · refine ⟨0#u128, by simp [hb, ha], ?_⟩
      have ha0 : a.val = 0 := by rw [ha]; rfl
      simp [SwiftSpec.divCeil, ha0, Nat.div_eq_of_lt (by omega : b.val - 1 < b.val)]
    · have ha_pos : 0 < a.val := by
        rcases Nat.eq_zero_or_pos a.val with h | h
        · exact absurd (UScalar.eq_of_val_eq (by rw [h]; rfl)) ha
        · exact h
      obtain ⟨am1, ham1, ham1v, _⟩ := success (U128.sub_spec (x := a) (y := 1#u128) (by simp; omega))
      obtain ⟨q, hq, hqv⟩ := success (U128.div_spec (x := am1) (y := b) (by omega))
      have hq_le : q.val ≤ am1.val := by rw [hqv]; exact Nat.div_le_self _ _
      obtain ⟨r, hr, hrv⟩ := success (U128.add_spec (x := q) (y := 1#u128) (by
        have ha_max := U128.le_max a
        rw [U128.max_eq]
        simp only [show (1#u128).val = 1 from rfl] at ham1v ⊢
        omega))
      refine ⟨r, by simp [hb, ha, ham1, hq, hr], ?_⟩
      simp only [show (1#u128).val = 1 from rfl] at ham1v hrv
      rw [hrv, hqv, ham1v, divCeil_pos_eq ha_pos hb_pos]

theorem div_ceil_u64_refines (a b : U64) :
    ∃ r, swift.div_ceil_u64 a b = ok r ∧ r.val = SwiftSpec.divCeil a.val b.val := by
  unfold swift.div_ceil_u64
  by_cases hb : b = 0#u64
  · refine ⟨0#u64, by simp [hb], ?_⟩
    have hb0 : b.val = 0 := by rw [hb]; rfl
    simp [SwiftSpec.divCeil, hb0]
  · have hb_pos : 0 < b.val := by
      rcases Nat.eq_zero_or_pos b.val with h | h
      · exact absurd (UScalar.eq_of_val_eq (by rw [h]; rfl)) hb
      · exact h
    by_cases ha : a = 0#u64
    · refine ⟨0#u64, by simp [hb, ha], ?_⟩
      have ha0 : a.val = 0 := by rw [ha]; rfl
      simp [SwiftSpec.divCeil, ha0, Nat.div_eq_of_lt (by omega : b.val - 1 < b.val)]
    · have ha_pos : 0 < a.val := by
        rcases Nat.eq_zero_or_pos a.val with h | h
        · exact absurd (UScalar.eq_of_val_eq (by rw [h]; rfl)) ha
        · exact h
      obtain ⟨am1, ham1, ham1v, _⟩ := success (U64.sub_spec (x := a) (y := 1#u64) (by simp; omega))
      obtain ⟨q, hq, hqv⟩ := success (U64.div_spec (x := am1) (y := b) (by omega))
      have hq_le : q.val ≤ am1.val := by rw [hqv]; exact Nat.div_le_self _ _
      obtain ⟨r, hr, hrv⟩ := success (U64.add_spec (x := q) (y := 1#u64) (by
        have ha_max := U64.le_max a
        rw [U64.max_eq]
        simp only [show (1#u64).val = 1 from rfl] at ham1v ⊢
        omega))
      refine ⟨r, by simp [hb, ha, ham1, hq, hr], ?_⟩
      simp only [show (1#u64).val = 1 from rfl] at ham1v hrv
      rw [hrv, hqv, ham1v, divCeil_pos_eq ha_pos hb_pos]

theorem clamp_u64_refines (x lo hi : U64) (hle : lo.val ≤ hi.val) :
    ∃ r, swift.clamp_u64 x lo hi = ok r ∧ r.val = SwiftSpec.clampNat x.val lo.val hi.val := by
  unfold swift.clamp_u64 SwiftSpec.clampNat
  by_cases h1 : x < lo
  · have h1' : x.val < lo.val := h1
    exact ⟨lo, by simp [h1], by omega⟩
  · by_cases h2 : x > hi
    · have h2' : hi.val < x.val := h2
      exact ⟨hi, by simp [h1, h2], by omega⟩
    · have h1' : lo.val ≤ x.val := Nat.not_lt.mp h1
      have h2' : x.val ≤ hi.val := Nat.not_lt.mp h2
      exact ⟨x, by simp [h1, h2], by omega⟩

theorem clamp_u128_to_u64_refines (x : U128) (lo hi : U64) (hle : lo.val ≤ hi.val) :
    ∃ r, swift.clamp_u128_to_u64 x lo hi = ok r ∧
      r.val = SwiftSpec.clampNat x.val lo.val hi.val := by
  unfold swift.clamp_u128_to_u64 SwiftSpec.clampNat
  simp only [lift, bind_ok]
  by_cases h1 : x < UScalar.cast .U128 lo
  · have h1' : x.val < lo.val := by simpa [UScalar.lt_equiv, cast_u64_u128] using h1
    exact ⟨lo, by simp [h1], by omega⟩
  · have h1' : lo.val ≤ x.val := by
      have := h1; simp only [UScalar.lt_equiv, cast_u64_u128, not_lt] at this; exact this
    by_cases h2 : x > UScalar.cast .U128 hi
    · have h2' : hi.val < x.val := by simpa [gt_iff_lt, UScalar.lt_equiv, cast_u64_u128] using h2
      exact ⟨hi, by simp [h1, h2], by omega⟩
    · have h2' : x.val ≤ hi.val := by
        have := h2; simp only [gt_iff_lt, UScalar.lt_equiv, cast_u64_u128, not_lt] at this; exact this
      have hx_max : x.val ≤ U64.max := by rw [U64.max_eq]; have := U64.le_max hi; omega
      refine ⟨UScalar.cast .U64 x, by simp [h1, h2], ?_⟩
      rw [cast_u128_u64 hx_max]; omega

theorem packet_size_refines (mtu total psn : U64) (h : psn.val ≤ total.val) :
    ∃ r, swift.packet_size mtu total psn = ok r ∧
      r.val = SwiftSpec.packetSize mtu.val total.val psn.val := by
  unfold swift.packet_size SwiftSpec.packetSize
  obtain ⟨rem, hrem, hremv, _⟩ := success (U64.sub_spec (x := total) (y := psn) h)
  rw [hrem, bind_ok]
  by_cases hlt : mtu < rem
  · have hlt' : mtu.val < rem.val := hlt
    exact ⟨mtu, by simp [hlt], by omega⟩
  · have hge' : rem.val ≤ mtu.val := Nat.not_lt.mp hlt
    exact ⟨rem, by simp [hlt], by omega⟩

theorem aligned_refines (mtu total pos : U64) :
    swift.aligned mtu total pos = ok (SwiftSpec.aligned mtu.val total.val pos.val) := by
  unfold swift.aligned SwiftSpec.aligned
  by_cases hm : mtu > 0#u64
  · have hm' : 0 < mtu.val := hm
    by_cases hle : pos ≤ total
    · have hle' : pos.val ≤ total.val := hle
      by_cases heq : pos = total
      · have heq' : pos.val = total.val := by rw [heq]
        simp [hm, heq, hm']
      · have hne' : pos.val ≠ total.val := fun e => heq (UScalar.eq_of_val_eq e)
        obtain ⟨rem, hrem, hremv⟩ := success (U64.rem_spec (x := pos) (y := mtu) (by omega))
        simp only [hm, hle, heq, ↓reduceIte, hrem, bind_ok]
        have eq_iff : (rem = 0#u64) ↔ (pos.val % mtu.val = 0) := by
          constructor
          · intro h; rw [← hremv, h]; rfl
          · intro h; exact UScalar.eq_of_val_eq (by rw [hremv, h]; rfl)
        simp [hm', hle', hne', eq_iff]
    · have hgt' : ¬ pos.val ≤ total.val := hle
      simp [hm, hle, hm', hgt']
  · have hm0 : ¬ 0 < mtu.val := hm
    simp [hm, hm0]

theorem ema_update_u64_refines (old sample : U64) (ema : U32) (hema : ema.val ≤ SwiftSpec.Q16) :
    ∃ r, swift.ema_update_u64 old sample ema = ok r ∧
      r.val = SwiftSpec.emaUpdate old.val sample.val ema.val := by
  unfold swift.ema_update_u64 SwiftSpec.emaUpdate
  simp only [lift, bind_ok]
  obtain ⟨om, hom, homv, _⟩ := success (U128.sub_spec
    (x := UScalar.cast .U128 swift.SWIFT_Q16) (y := UScalar.cast .U128 ema)
    (by simp only [cast_u64_u128, cast_u32_u128, q16_val]; exact hema))
  simp only [cast_u64_u128, cast_u32_u128, q16_val] at homv
  have ho_le : old.val ≤ SwiftSpec.maxU64 := U64.le_max old
  have hs_le : sample.val ≤ SwiftSpec.maxU64 := U64.le_max sample
  have hb : SwiftSpec.Q16 * SwiftSpec.maxU64 ≤ U128.max := by rw [u128_max_val]; decide
  obtain ⟨p1, hp1, hp1v⟩ := success (U128.mul_spec (x := om) (y := UScalar.cast .U128 old) (by
    rw [homv, cast_u64_u128]
    exact (Nat.mul_le_mul (Nat.sub_le _ _) ho_le).trans hb))
  obtain ⟨p2, hp2, hp2v⟩ := success (U128.mul_spec (x := UScalar.cast .U128 ema) (y := UScalar.cast .U128 sample) (by
    rw [cast_u32_u128, cast_u64_u128]
    exact (Nat.mul_le_mul hema hs_le).trans hb))
  have hnum_bound : (SwiftSpec.Q16 - ema.val) * old.val + ema.val * sample.val ≤
      SwiftSpec.Q16 * SwiftSpec.maxU64 := by
    have h1 : (SwiftSpec.Q16 - ema.val) * old.val ≤ (SwiftSpec.Q16 - ema.val) * SwiftSpec.maxU64 :=
      Nat.mul_le_mul_left _ ho_le
    have h2 : ema.val * sample.val ≤ ema.val * SwiftSpec.maxU64 :=
      Nat.mul_le_mul_left _ hs_le
    calc _ ≤ (SwiftSpec.Q16 - ema.val) * SwiftSpec.maxU64 + ema.val * SwiftSpec.maxU64 := Nat.add_le_add h1 h2
      _ = ((SwiftSpec.Q16 - ema.val) + ema.val) * SwiftSpec.maxU64 := by rw [Nat.add_mul]
      _ = SwiftSpec.Q16 * SwiftSpec.maxU64 := by rw [Nat.sub_add_cancel hema]
  obtain ⟨num, hnum, hnumv⟩ := success (U128.add_spec (x := p1) (y := p2) (by
    rw [hp1v, hp2v, homv, cast_u64_u128, cast_u32_u128, cast_u64_u128]
    exact hnum_bound.trans hb))
  obtain ⟨q, hq, hqv⟩ := success (U128.div_spec (x := num) (y := UScalar.cast .U128 swift.SWIFT_Q16) (by
    simp [SwiftSpec.Q16]))
  have hq_val : q.val = ((SwiftSpec.Q16 - ema.val) * old.val + ema.val * sample.val) / SwiftSpec.Q16 := by
    rw [hqv, hnumv, hp1v, hp2v, homv]
    simp [q16_val]
  have hq_le : q.val ≤ U64.max := by
    rw [hq_val, u64_max_val]
    have hq_pos : 0 < SwiftSpec.Q16 := by decide
    exact (Nat.div_le_iff_le_mul_add_pred hq_pos).mpr (by omega)
  refine ⟨UScalar.cast .U64 q, by simp only [hom, hp1, hp2, hnum, hq, bind_ok], ?_⟩
  rw [cast_u128_u64 hq_le, hq_val]

theorem ema_update_u128_refines (old sample : U128) (ema : U32)
    (hema : ema.val ≤ SwiftSpec.Q16)
    (hold : old.val ≤ SwiftSpec.maxU64 * SwiftSpec.Q16)
    (hsamp : sample.val ≤ SwiftSpec.maxU64 * SwiftSpec.Q16) :
    ∃ r, swift.ema_update_u128 old sample ema = ok r ∧
      r.val = SwiftSpec.emaUpdate old.val sample.val ema.val := by
  unfold swift.ema_update_u128 SwiftSpec.emaUpdate
  simp only [lift, bind_ok]
  obtain ⟨om, hom, homv, _⟩ := success (U128.sub_spec
    (x := UScalar.cast .U128 swift.SWIFT_Q16) (y := UScalar.cast .U128 ema)
    (by simp only [cast_u64_u128, cast_u32_u128, q16_val]; exact hema))
  simp only [cast_u64_u128, cast_u32_u128, q16_val] at homv
  have hb : SwiftSpec.Q16 * (SwiftSpec.maxU64 * SwiftSpec.Q16) ≤ U128.max := by
    rw [u128_max_val]; decide
  obtain ⟨p1, hp1, hp1v⟩ := success (U128.mul_spec (x := om) (y := old) (by
    rw [homv]
    exact (Nat.mul_le_mul (Nat.sub_le _ _) hold).trans hb))
  obtain ⟨p2, hp2, hp2v⟩ := success (U128.mul_spec (x := UScalar.cast .U128 ema) (y := sample) (by
    rw [cast_u32_u128]
    exact (Nat.mul_le_mul hema hsamp).trans hb))
  obtain ⟨num, hnum, hnumv⟩ := success (U128.add_spec (x := p1) (y := p2) (by
    rw [hp1v, hp2v, homv, cast_u32_u128]
    have h1 : (SwiftSpec.Q16 - ema.val) * old.val ≤
        (SwiftSpec.Q16 - ema.val) * (SwiftSpec.maxU64 * SwiftSpec.Q16) :=
      Nat.mul_le_mul_left _ hold
    have h2 : ema.val * sample.val ≤ ema.val * (SwiftSpec.maxU64 * SwiftSpec.Q16) :=
      Nat.mul_le_mul_left _ hsamp
    have hsum : (SwiftSpec.Q16 - ema.val) * old.val + ema.val * sample.val ≤
        SwiftSpec.Q16 * (SwiftSpec.maxU64 * SwiftSpec.Q16) := by
      calc _ ≤ (SwiftSpec.Q16 - ema.val) * (SwiftSpec.maxU64 * SwiftSpec.Q16) +
              ema.val * (SwiftSpec.maxU64 * SwiftSpec.Q16) := Nat.add_le_add h1 h2
        _ = ((SwiftSpec.Q16 - ema.val) + ema.val) * (SwiftSpec.maxU64 * SwiftSpec.Q16) := by
              rw [Nat.add_mul]
        _ = SwiftSpec.Q16 * (SwiftSpec.maxU64 * SwiftSpec.Q16) := by
              rw [Nat.sub_add_cancel hema]
    exact hsum.trans hb))
  obtain ⟨q, hq, hqv⟩ := success (U128.div_spec (x := num) (y := UScalar.cast .U128 swift.SWIFT_Q16) (by
    simp [SwiftSpec.Q16]))
  refine ⟨q, by simp only [hom, hp1, hp2, hnum, hq, bind_ok], ?_⟩
  rw [hqv, hnumv, hp1v, hp2v, homv]
  simp [q16_val]

end SwiftProof
