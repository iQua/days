import Proof.Selective.SpecLaws
import Proof.Time.Funs
import Proof.Words

/-!
# Bitwise and packet-ordinal arithmetic refinements for R25 selective recovery

Proves `bitmap_words`, `popcount64`, `ctz64`, `cto64`, `total_packets`, `psn_of_ord`,
`size_of_ord`, `frontier_bytes`, `ord_of_frontier`, `sack_anchor`, `valid_data_packet`,
`legal_ack_anchor`, `decode_trigger_ord`, and `encode_trigger_offset` in `RustTime.roce_selective`.
-/

namespace SelectiveProof

open Aeneas Aeneas.Std Result Protocols RustTime RustTime.roce_selective SelectiveSpec

/-! ## Pure natural bit helpers -/

/-- Bit `b` of natural number `n`. -/
def bitAt (n b : Nat) : Bool := (n / 2 ^ b) % 2 = 1

/-- Population count of the low `k` bits of `n`. -/
def popcountNat : Nat → Nat → Nat
  | 0, _ => 0
  | k + 1, n => popcountNat k n + if bitAt n k then 1 else 0

theorem popcountNat_le (k n : Nat) : popcountNat k n ≤ k := by
  induction k with
  | zero => exact Nat.le_refl 0
  | succ k ih =>
    unfold popcountNat
    split <;> omega

theorem popcountNat_zero (k : Nat) : popcountNat k 0 = 0 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    unfold popcountNat bitAt
    simp [ih]

theorem popcountNat_ext {k a b : Nat} (h : ∀ j < k, bitAt a j = bitAt b j) :
    popcountNat k a = popcountNat k b := by
  induction k with
  | zero => rfl
  | succ k ih =>
    unfold popcountNat
    rw [ih (fun j hj => h j (Nat.lt_succ_of_lt hj)), h k (Nat.lt_succ_self k)]

/-- Count trailing zeros of a 64-bit natural number (64 when `n % 2^64 = 0`). -/
def ctzNatAux : Nat → Nat → Nat
  | 0, _ => 64
  | fuel + 1, n =>
      let idx := 63 - fuel
      if bitAt n idx then idx else ctzNatAux fuel n

def ctzNat (n : Nat) : Nat := ctzNatAux 64 n

/-- Count trailing ones of a 64-bit natural number. -/
def ctoNat (n : Nat) : Nat := ctzNat ((2 ^ 64 - 1) - (n % 2 ^ 64))

/-! ## `bitmap_words`, `total_packets`, `psn_of_ord`, `size_of_ord`, `frontier_bytes`, `ord_of_frontier` -/

theorem bitmap_words_refines (w : U32) (hw : w.val ≤ maxReorderPackets) :
    ∃ n, bitmap_words w = ok n ∧ n.val = bitmapWords w.val := by
  have hcast : (UScalar.cast .Usize w).val = w.val := by
    rw [UScalar.cast_val_eq]
    have : w.val < 2 ^ UScalarTy.Usize.numBits := by
      rcases System.Platform.numBits_eq with h | h <;>
        simp only [UScalarTy.Usize_numBits_eq, h, maxReorderPackets] at hw ⊢ <;> omega
    exact Nat.mod_eq_of_lt this
  obtain ⟨s, hs, vs⟩ := success (Usize.add_spec (x := UScalar.cast .Usize w) (y := 63#usize) (by
    rw [hcast, show (63#usize).val = 63 from rfl]
    rcases System.Platform.numBits_eq with h | h <;>
      simp only [Usize.max, Usize.numBits, UScalarTy.Usize_numBits_eq, h, maxReorderPackets] at hw ⊢ <;>
      omega))
  rw [hcast, show (63#usize).val = 63 from rfl] at vs
  obtain ⟨q, hq, vq⟩ := success (Usize.div_spec (x := s) (y := 64#usize) (by decide))
  refine ⟨q, ?_, ?_⟩
  · simp only [bitmap_words, lift, bind_ok, hs, hq]
  · rw [vq, vs]; rfl

theorem total_packets_refines (mtu total : U64) (hmtu : 0 < mtu.val) :
    ∃ n, total_packets mtu total = ok n ∧ n.val = totalPackets mtu.val total.val := by
  obtain ⟨n, hn, vn⟩ := success (core.num.U64.div_ceil.spec total mtu (by omega))
  refine ⟨n, ?_, ?_⟩
  · simpa [total_packets] using hn
  · rw [vn, Nat.ceilDiv_eq_add_pred_div]; rfl

theorem psn_of_ord_refines (mtu ord : U64) (hfit : ord.val * mtu.val ≤ U64.max) :
    ∃ p, psn_of_ord mtu ord = ok p ∧ p.val = psnOfOrd mtu.val ord.val := by
  obtain ⟨p, hp, vp⟩ := success (U64.mul_spec (x := ord) (y := mtu) hfit)
  exact ⟨p, hp, vp⟩

theorem size_of_ord_refines (mtu total ord : U64)
    (hfit : ord.val * mtu.val ≤ total.val) :
    ∃ s, size_of_ord mtu total ord = ok s ∧ s.val = sizeOfOrd mtu.val total.val ord.val := by
  have hmul_max : ord.val * mtu.val ≤ U64.max := by
    have := U64.le_max total; rw [U64.max_eq]; omega
  obtain ⟨start, hst, vst⟩ := success (U64.mul_spec (x := ord) (y := mtu) hmul_max)
  obtain ⟨rem, hrem, vrem, _⟩ := success (U64.sub_spec (x := total) (y := start) (by omega))
  simp only [size_of_ord, hst, hrem, bind_ok, UScalar.lt_equiv, vrem, vst, sizeOfOrd]
  split
  · rename_i hlt; exact ⟨mtu, rfl, (Nat.min_eq_left (Nat.le_of_lt hlt)).symm⟩
  · rename_i hge; exact ⟨rem, rfl, by rw [vrem, vst]; exact (Nat.min_eq_right (by omega)).symm⟩

theorem frontier_bytes_refines (mtu total ord : U64) (hmtu : 0 < mtu.val) :
    ∃ f, frontier_bytes mtu total ord = ok f ∧ f.val = frontierBytes mtu.val total.val ord.val := by
  obtain ⟨tp, htp, vtp⟩ := total_packets_refines mtu total hmtu
  simp only [frontier_bytes, htp, bind_ok, ge_iff_le, UScalar.le_equiv, vtp]
  by_cases hge : totalPackets mtu.val total.val ≤ ord.val
  · simp only [hge, ↓reduceIte]
    refine ⟨total, rfl, ?_⟩
    unfold frontierBytes
    have hprod : total.val ≤ ord.val * mtu.val := by
      unfold totalPackets at hge
      have h1 : total.val ≤ totalPackets mtu.val total.val * mtu.val := by
        unfold totalPackets
        have hdm := Nat.div_add_mod (total.val + mtu.val - 1) mtu.val
        have hlt := Nat.mod_lt (total.val + mtu.val - 1) hmtu
        rw [Nat.mul_comm] at hdm
        omega
      exact Nat.le_trans h1 (Nat.mul_le_mul_right mtu.val hge)
    exact (Nat.min_eq_right hprod).symm
  · simp only [hge, ↓reduceIte]
    have hlt : ord.val < totalPackets mtu.val total.val := by omega
    have hprod_lt : ord.val * mtu.val < total.val := by
      unfold totalPackets at hlt
      have : (ord.val + 1) * mtu.val ≤ total.val + mtu.val - 1 := by
        have h1 : ord.val + 1 ≤ (total.val + mtu.val - 1) / mtu.val := hlt
        exact Nat.le_trans (Nat.mul_le_mul_right mtu.val h1) (Nat.div_mul_le_self _ _)
      rw [Nat.add_mul, Nat.one_mul] at this
      omega
    have hfit : ord.val * mtu.val ≤ U64.max := by
      have := U64.le_max total; rw [U64.max_eq]; omega
    obtain ⟨p, hp, vp⟩ := success (U64.mul_spec (x := ord) (y := mtu) hfit)
    refine ⟨p, hp, ?_⟩
    rw [vp]
    unfold frontierBytes
    exact (Nat.min_eq_left (Nat.le_of_lt hprod_lt)).symm

theorem ord_of_frontier_refines (mtu total psn : U64) (hmtu : 0 < mtu.val) :
    ∃ o, ord_of_frontier mtu total psn = ok o ∧ o.val = ordOfFrontier mtu.val total.val psn.val := by
  unfold ord_of_frontier ordOfFrontier
  by_cases heq : psn = total
  · subst heq
    simp only [↓reduceIte]
    exact total_packets_refines mtu psn hmtu
  · have hne : psn.val ≠ total.val := mt (UScalar.eq_equiv psn total).mpr heq
    simp only [heq, hne, ↓reduceIte]
    obtain ⟨q, hq, vq⟩ := success (U64.div_spec (x := psn) (y := mtu) (by omega))
    exact ⟨q, hq, vq⟩

theorem sack_anchor_refines (cack trig : U64) :
    ∃ a, sack_anchor cack trig = ok a ∧ a.val = sackAnchor cack.val trig.val := by
  have hsub : (core.num.U64.saturating_sub trig 63#u64).val = trig.val - 63 := by
    have := U64.le_max trig
    simp only [core.num.U64.saturating_sub, UScalar.saturating_sub, UScalar.val,
      BitVec.toNat_ofNat, UScalarTy.U64_numBits_eq]
    exact Nat.mod_eq_of_lt (by omega)
  simp only [sack_anchor, lift, bind_ok, gt_iff_lt, UScalar.lt_equiv, hsub, sackAnchor]
  split
  · rename_i hlt; exact ⟨cack, rfl, (Nat.max_eq_left (Nat.le_of_lt hlt)).symm⟩
  · rename_i hge; exact ⟨_, rfl, by rw [hsub]; exact (Nat.max_eq_right (by omega)).symm⟩

theorem valid_data_packet_refines (mtu total psn size : U64) :
    valid_data_packet mtu total psn size =
      ok (validDataPacket mtu.val total.val psn.val size.val) := by
  unfold valid_data_packet validDataPacket
  by_cases h0 : mtu = 0#u64
  · simp [h0]
  · have hpos : 0 < mtu.val := by
      have : mtu.val ≠ 0 := fun h => h0 ((UScalar.eq_equiv mtu 0#u64).mpr h)
      omega
    simp only [h0, ↓reduceIte, ge_iff_le, UScalar.le_equiv]
    by_cases hge : total.val ≤ psn.val
    · simp [hge, show ¬ psn.val < total.val by omega]
    · have hlt : psn.val < total.val := by omega
      simp only [hge, ↓reduceIte, hpos, hlt, decide_true, Bool.true_and]
      obtain ⟨r, hr, vr⟩ := success (U64.rem_spec (x := psn) (y := mtu) (by omega))
      simp only [hr, bind_ok, bne_iff_ne, ne_eq, UScalar.eq_equiv, vr, show (0#u64).val = 0 from rfl]
      by_cases hmod : psn.val % mtu.val = 0
      · simp only [hmod, not_true_eq_false, ↓reduceIte, decide_true, Bool.true_and]
        obtain ⟨q, hq, vq⟩ := success (U64.div_spec (x := psn) (y := mtu) (by omega))
        have hmul : q.val * mtu.val ≤ total.val := by
          rw [vq]
          have := Nat.div_mul_le_self psn.val mtu.val
          omega
        obtain ⟨sz, hsz, vsz⟩ := size_of_ord_refines mtu total q hmul
        simp only [hq, hsz, bind_ok, vsz, vq]
      · simp [hmod]

theorem legal_ack_anchor_refines (cack trig sackBase high : U64) (reorder : U32) :
    legal_ack_anchor cack trig sackBase high reorder =
      ok (legalAckAnchor cack.val trig.val sackBase.val high.val reorder.val) := by
  have hw : (UScalar.cast .U64 reorder).val = reorder.val := by
    rw [UScalar.cast_val_eq, UScalarTy.U64_numBits_eq]
    have := U32.le_max reorder
    exact Nat.mod_eq_of_lt (by omega)
  unfold legal_ack_anchor legalAckAnchor
  simp only [lift, bind_ok, gt_iff_lt, ge_iff_le, UScalar.lt_equiv, UScalar.le_equiv]
  by_cases h1 : high.val < cack.val
  · simp [h1, show ¬ cack.val ≤ high.val by omega]
  · by_cases h2 : high.val ≤ trig.val
    · simp [h1, h2, show ¬ trig.val < high.val by omega]
    · by_cases h3 : sackBase.val < cack.val
      · simp [h1, h2, h3, show ¬ cack.val ≤ sackBase.val by omega]
      · obtain ⟨d1, hd1, vd1, _⟩ := success (U64.sub_spec (x := sackBase) (y := cack) (by omega))
        simp only [h1, h2, h3, ↓reduceIte, hd1, bind_ok, vd1, hw]
        by_cases h4 : reorder.val ≤ sackBase.val - cack.val
        · simp [h4, show ¬ sackBase.val < cack.val + reorder.val by omega]
        · simp only [h4, ↓reduceIte]
          by_cases h5 : cack.val ≤ trig.val
          · obtain ⟨d2, hd2, vd2, _⟩ := success (U64.sub_spec (x := trig) (y := cack) h5)
            simp only [h5, ↓reduceIte, hd2, bind_ok, vd2]
            congr 1; rw [Bool.eq_iff_iff]; simp; omega
          · obtain ⟨d2, hd2, vd2, _⟩ := success (U64.sub_spec (x := cack) (y := trig) (by omega))
            simp only [h5, ↓reduceIte, hd2, bind_ok, vd2]
            congr 1; rw [Bool.eq_iff_iff]; simp; omega

theorem encode_trigger_offset_refines (cack trig : U64) (w : U32)
    (hw : w.val ≤ maxReorderPackets)
    (h1 : cack.val ≤ trig.val + w.val) (h2 : trig.val < cack.val + w.val) :
    ∃ off, encode_trigger_offset cack trig = ok off ∧
      off.val = (trig.val : Int) - (cack.val : Int) := by
  have hcast_i32 : ∀ (d : U64), d.val < 2 ^ 31 → (UScalar.hcast .I32 d).val = (d.val : Int) := by
    intro d hd
    have hdv : (U64.bv d).toNat = d.val := rfl
    have hbv : ((U64.bv d).setWidth 32).toNat = d.val := by
      rw [BitVec.toNat_setWidth, hdv]; exact Nat.mod_eq_of_lt (by omega)
    change ((U64.bv d).setWidth 32).toInt = (d.val : Int)
    rw [BitVec.toInt_eq_toNat_of_lt (by rw [hbv]; omega), hbv]
  unfold encode_trigger_offset
  simp only [ge_iff_le, UScalar.le_equiv]
  by_cases hle : cack.val ≤ trig.val
  · obtain ⟨d, hd, vd, _⟩ := success (U64.sub_spec (x := trig) (y := cack) hle)
    simp only [hle, ↓reduceIte, hd, bind_ok]
    refine ⟨_, rfl, ?_⟩
    have hlt : d.val < 2 ^ 31 := by unfold maxReorderPackets at hw; omega
    rw [hcast_i32 d hlt, vd]; omega
  · obtain ⟨d, hd, vd, _⟩ := success (U64.sub_spec (x := cack) (y := trig) (by omega))
    simp only [hle, ↓reduceIte, hd, lift, bind_ok]
    have hlt : d.val < 2 ^ 31 := by unfold maxReorderPackets at hw; omega
    have hcv := hcast_i32 d hlt
    obtain ⟨(neg : I32), hneg, vneg⟩ := success (HNeg.hNeg.step (ty := .I32) (UScalar.hcast .I32 d) (by
      rw [hcv]; simp only [IScalar.min, IScalarTy.I32_numBits_eq]; omega))
    refine ⟨neg, hneg, ?_⟩
    have vneg' : neg.val = -(UScalar.hcast .I32 d).val := vneg
    rw [vneg', hcv, vd]; omega

theorem decode_trigger_ord_refines (cack : U64) (off : I32) (w : U32)
    (_hw : w.val ≤ maxReorderPackets) :
    ∃ r, decode_trigger_ord cack off w = ok r ∧
      match r with
      | some trig =>
          (trig.val : Int) = (cack.val : Int) + off.val ∧
            cack.val ≤ trig.val + w.val ∧ trig.val < cack.val + w.val
      | none =>
          (cack.val : Int) + off.val < 0 ∨
            (cack.val : Int) + off.val > (U64.max : Int) ∨
            (cack.val : Int) + off.val ≥ ((cack.val + w.val : Nat) : Int) ∨
            ((cack.val : Int) + off.val) + (w.val : Int) < (cack.val : Int) := by
  have hw64 : (UScalar.cast .U64 w).val = w.val := by
    rw [UScalar.cast_val_eq, UScalarTy.U64_numBits_eq]
    have := U32.le_max w
    exact Nat.mod_eq_of_lt (by omega)
  have hoff_min : -(2 ^ 31 : Int) ≤ off.val := by
    have := IScalar.hmin off; simp only [IScalarTy.I32_numBits_eq] at this; exact this
  have hoff_max : off.val < (2 ^ 31 : Int) := by
    have := IScalar.hmax off; simp only [IScalarTy.I32_numBits_eq] at this; exact this
  unfold decode_trigger_ord
  simp only [lift, bind_ok, ge_iff_le, IScalar.le_equiv, show (0#i32).val = 0 from rfl]
  by_cases hnonneg : (0 : Int) ≤ off.val
  · simp only [hnonneg, ↓reduceIte]
    have hdelta : (IScalar.hcast .U64 off).val = off.val.toNat := by
      have hcond := BitVec.toInt_eq_toNat_cond off.bv
      change off.val = _ at hcond
      have hlt31 : off.bv.toNat < 2 ^ 31 := by
        by_cases hc : 2 * off.bv.toNat < 2 ^ 32
        · omega
        · simp only [hc, ↓reduceIte] at hcond; omega
      have hnat : off.bv.toNat = off.val.toNat := by
        simp only [show 2 * off.bv.toNat < 2 ^ 32 by omega, ↓reduceIte] at hcond; omega
      have hmsb : off.bv.msb = false := by
        rw [BitVec.msb_eq_decide]
        exact decide_eq_false (by omega)
      change (off.bv.signExtend 64).toNat = off.val.toNat
      rw [BitVec.toNat_signExtend, hmsb]
      simp only [Bool.false_eq_true, ↓reduceIte, BitVec.toNat_setWidth, Nat.add_zero]
      exact (Nat.mod_eq_of_lt (by omega)).trans hnat
    simp only [UScalar.le_equiv, hdelta, hw64]
    by_cases hge : w.val ≤ off.val.toNat
    · simp only [hge, ↓reduceIte]
      exact ⟨none, rfl, Or.inr (Or.inr (Or.inl (by omega)))⟩
    · simp only [hge, ↓reduceIte]
      refine ⟨U64.checked_add cack (IScalar.hcast .U64 off), rfl, ?_⟩
      have hchk := U64.checked_add_bv_spec cack (IScalar.hcast .U64 off)
      cases hm : U64.checked_add cack (IScalar.hcast .U64 off) with
      | none =>
        rw [hm] at hchk
        exact Or.inr (Or.inl (by omega))
      | some trig =>
        rw [hm] at hchk
        exact ⟨by omega, by omega, by omega⟩
  · simp only [hnonneg, ↓reduceIte]
    have hi64 : (IScalar.cast .I64 off).val = off.val := by
      rw [IScalar.cast_val_eq]
      simp only [IScalarTy.I64_numBits_eq, IScalarTy.I32_numBits_eq, show min 64 32 = 32 from rfl]
      exact Int.bmod_eq_of_le (by omega) (by omega)
    obtain ⟨(neg64 : I64), hneg64, vneg64⟩ := success (HNeg.hNeg.step (ty := .I64) (IScalar.cast .I64 off) (by
      rw [hi64]; simp only [IScalar.min, IScalarTy.I64_numBits_eq]; omega))
    have vneg64' : neg64.val = -off.val := by
      have : neg64.val = -(IScalar.cast .I64 off).val := vneg64
      rw [this, hi64]
    have hneg_pos : 0 < neg64.val ∧ neg64.val ≤ 2 ^ 31 := by omega
    have hneg_u64 : (IScalar.hcast .U64 neg64).val = neg64.val.toNat := by
      have hcond := BitVec.toInt_eq_toNat_cond neg64.bv
      change neg64.val = _ at hcond
      have hlt63 : neg64.bv.toNat < 2 ^ 63 := by
        by_cases hc : 2 * neg64.bv.toNat < 2 ^ 64
        · omega
        · simp only [hc, ↓reduceIte] at hcond; omega
      simp only [show 2 * neg64.bv.toNat < 2 ^ 64 by omega, ↓reduceIte] at hcond
      change (neg64.bv.signExtend 64).toNat = neg64.val.toNat
      simp only [BitVec.signExtend_eq]; omega
    simp only [hneg64, bind_ok, gt_iff_lt, UScalar.lt_equiv, hneg_u64, hw64]
    by_cases hgtw : w.val < neg64.val.toNat
    · simp only [hgtw, ↓reduceIte]
      exact ⟨none, rfl, Or.inr (Or.inr (Or.inr (by omega)))⟩
    · simp only [hgtw, ↓reduceIte]
      by_cases hgtc : cack.val < neg64.val.toNat
      · simp only [hgtc, ↓reduceIte]
        exact ⟨none, rfl, Or.inl (by omega)⟩
      · simp only [hgtc, ↓reduceIte]
        obtain ⟨res, hres, vres, _⟩ := success (U64.sub_spec (x := cack) (y := IScalar.hcast .U64 neg64) (by omega))
        refine ⟨some res, by simp [hres], ?_⟩
        dsimp only; rw [vres, hneg_u64]; omega

/-! ## `popcount64`, `ctz64`, and `cto64` bitvector proofs -/

private def swarX1 (b : Nat) : Nat := b - ((b / 2) &&& 0x55)
private def swarX2 (b : Nat) : Nat := (swarX1 b &&& 0x33) + ((swarX1 b / 4) &&& 0x33)
private def swarX3 (b : Nat) : Nat := (swarX2 b + swarX2 b / 16) &&& 0x0f

private def swarN1 (n : Nat) : Nat := n - ((n / 2) &&& 5)
private def swarN2 (n : Nat) : Nat := (swarN1 n &&& 3) + ((swarN1 n / 4) &&& 3)

private theorem two_pow_mul_mod_two (m u : Nat) (hm : 0 < m) :
    2 ^ m * u % 2 = 0 := by
  rw [show m = (m - 1) + 1 by omega, Nat.pow_succ, Nat.mul_right_comm]
  omega

private theorem nat_and_pow2 (k a b c d : Nat) (hb : b < 2 ^ k) (hd : d < 2 ^ k) :
    (b + 2 ^ k * a) &&& (d + 2 ^ k * c) = (b &&& d) + 2 ^ k * (a &&& c) := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and]
  have h1 : ∀ u v, v < 2 ^ k → (v + 2 ^ k * u).testBit i =
      if i < k then v.testBit i else u.testBit (i - k) := by
    intro u v hv
    by_cases hi : i < k
    · simp only [hi, ↓reduceIte]
      have hdiv : (v + 2 ^ k * u) / 2 ^ i = v / 2 ^ i + 2 ^ (k - i) * u := by
        rw [Nat.add_comm, show 2 ^ k = 2 ^ i * 2 ^ (k - i) by
          rw [← Nat.pow_add, Nat.add_sub_cancel' (by omega)],
          Nat.mul_assoc, Nat.mul_add_div (Nat.pow_pos (by decide)), Nat.add_comm]
      have heven : 2 ^ (k - i) * u % 2 = 0 := two_pow_mul_mod_two (k - i) u (by omega)
      rw [Nat.testBit, Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow, hdiv]
      simp [Nat.add_mod, heven]
    · simp only [hi, ↓reduceIte]
      rw [Nat.testBit, Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow]
      have hdiv : (v + 2 ^ k * u) / 2 ^ i = u / 2 ^ (i - k) := by
        conv_lhs =>
          rw [show i = k + (i - k) by omega, Nat.pow_add, ← Nat.div_div_eq_div_mul,
            Nat.add_comm, Nat.mul_add_div (Nat.pow_pos (by decide)),
            Nat.div_eq_of_lt hv, Nat.add_zero]
      rw [hdiv]
  have hbd : b &&& d < 2 ^ k := Nat.lt_of_le_of_lt Nat.and_le_left hb
  rw [h1 a b hb, h1 c d hd, h1 (a &&& c) (b &&& d) hbd]
  split <;> simp [Nat.testBit_and]

private theorem nat_and_high_zero (k a c d : Nat) (ha : a < 2 ^ k) (hd : d < 2 ^ k) :
    (a + 2 ^ k * c) &&& d = a &&& d := by
  have h := nat_and_pow2 k c a 0 d ha hd
  simpa using h

private theorem swar_mask55_shift (b c : Nat) (hb : b < 256) :
    ((b / 2 + 128 * c) &&& 0x55) = ((b / 2) &&& 0x55) :=
  nat_and_high_zero 7 (b / 2) c 0x55 (by omega) (by decide)

private theorem swar_mask33_shift (b c : Nat) (hb : b < 256) :
    ((b / 4 + 64 * c) &&& 0x33) = ((b / 4) &&& 0x33) :=
  nat_and_high_zero 6 (b / 4) c 0x33 (by omega) (by decide)

private theorem swar_nibble_props (n : Nat) (hn : n < 16) :
    ((n / 2) &&& 5) ≤ n ∧
    swarN1 n < 16 ∧
    swarN2 n = popcountNat 4 n ∧
    swarN2 n ≤ 4 := by
  match n, hn with
  | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _
  | 8, _ | 9, _ | 10, _ | 11, _ | 12, _ | 13, _ | 14, _ | 15, _ => decide
  | _ + 16, hn => omega

private theorem swar_pop_split (m a n : Nat) :
    popcountNat (m + a) n = popcountNat a n + popcountNat m (n / 2 ^ a) := by
  induction m with
  | zero => simp [popcountNat]
  | succ m ih =>
    rw [show m + 1 + a = (m + a) + 1 by omega]
    simp only [popcountNat]
    rw [ih, Nat.add_assoc]
    congr 1
    unfold bitAt
    rw [Nat.div_div_eq_div_mul, ← Nat.pow_add, Nat.add_comm a m]

private theorem swar_byte_props (b : Nat) (hb : b < 256) :
    ((b / 2) &&& 0x55) ≤ b ∧
    swarX1 b < 256 ∧
    swarX2 b ≤ 68 ∧
    swarX2 b % 16 < 5 ∧
    swarX3 b = popcountNat 8 b ∧
    swarX3 b ≤ 8 := by
  let lo := b % 16
  let hi := b / 16
  have hlo : lo < 16 := Nat.mod_lt _ (by decide)
  have hhi : hi < 16 := by omega
  have hb_eq : b = lo + 16 * hi := by omega
  obtain ⟨hlo1, hlo_lt, hlo2, hlo_le⟩ := swar_nibble_props lo hlo
  obtain ⟨hhi1, hhi_lt, hhi2, hhi_le⟩ := swar_nibble_props hi hhi
  have hm1 : (b / 2) &&& 0x55 = ((lo / 2) &&& 5) + 16 * ((hi / 2) &&& 5) := by
    have hdiv : b / 2 = (lo / 2 + 8 * (hi % 2)) + 16 * (hi / 2) := by omega
    rw [hdiv, show (0x55 : Nat) = 5 + 2 ^ 4 * 5 by decide,
      show (16 : Nat) = 2 ^ 4 by decide,
      nat_and_pow2 4 _ _ _ _ (by omega) (by decide),
      show (8 : Nat) = 2 ^ 3 by decide,
      nat_and_high_zero 3 (lo / 2) (hi % 2) 5 (by omega) (by decide)]
  have hx1 : swarX1 b = swarN1 lo + 16 * swarN1 hi := by
    unfold swarX1 swarN1; rw [hm1]; omega
  have hx2 : swarX2 b = swarN2 lo + 16 * swarN2 hi := by
    unfold swarX2 swarN2
    rw [hx1]
    have ha1 : (swarN1 lo + 16 * swarN1 hi) &&& 0x33 =
        (swarN1 lo &&& 3) + 16 * (swarN1 hi &&& 3) := by
      rw [show (0x33 : Nat) = 3 + 2 ^ 4 * 3 by decide, show (16 : Nat) = 2 ^ 4 by decide]
      exact nat_and_pow2 4 _ _ _ _ hlo_lt (by decide)
    have hdiv4 : (swarN1 lo + 16 * swarN1 hi) / 4 =
        (swarN1 lo / 4 + 4 * (swarN1 hi % 4)) + 16 * (swarN1 hi / 4) := by omega
    have ha2 : ((swarN1 lo + 16 * swarN1 hi) / 4) &&& 0x33 =
        ((swarN1 lo / 4) &&& 3) + 16 * ((swarN1 hi / 4) &&& 3) := by
      have hz := nat_and_high_zero 2 (swarN1 lo / 4) (swarN1 hi % 4) 3 (by omega) (by decide)
      rw [show (2 : Nat) ^ 2 = 4 by decide] at hz
      rw [hdiv4, show (0x33 : Nat) = 3 + 2 ^ 4 * 3 by decide, show (16 : Nat) = 2 ^ 4 by decide,
        nat_and_pow2 4 _ _ _ _ (by omega) (by decide), hz]
    rw [ha1, ha2]; omega
  have hx3 : swarX3 b = swarN2 lo + swarN2 hi := by
    unfold swarX3
    rw [hx2]
    have hsum : swarN2 lo + 16 * swarN2 hi + (swarN2 lo + 16 * swarN2 hi) / 16 =
        (swarN2 lo + swarN2 hi) + 16 * swarN2 hi := by omega
    rw [hsum, show (0x0f : Nat) = 2 ^ 4 - 1 by decide, Nat.and_two_pow_sub_one_eq_mod]
    omega
  have hpop8 : popcountNat 8 b = popcountNat 4 lo + popcountNat 4 hi := by
    rw [show (8 : Nat) = 4 + 4 by rfl, swar_pop_split 4 4 b]
    have hlo_pop : popcountNat 4 b = popcountNat 4 lo := by
      apply popcountNat_ext; intro j hj; unfold bitAt
      have hdiv : b / 2 ^ j % 2 = lo / 2 ^ j % 2 := by
        have hq : b / 2 ^ j = 2 ^ (4 - j) * hi + lo / 2 ^ j := by
          rw [hb_eq, Nat.add_comm, show (16 : Nat) = 2 ^ j * 2 ^ (4 - j) by
            rw [← Nat.pow_add, Nat.add_sub_cancel' (by omega)],
            Nat.mul_assoc, Nat.mul_add_div (Nat.pow_pos (by decide))]
        have hev : 2 ^ (4 - j) * hi % 2 = 0 := two_pow_mul_mod_two (4 - j) hi (by omega)
        rw [hq, Nat.add_mod, hev, Nat.zero_add, Nat.mod_mod]
      simp [hdiv]
    rw [hlo_pop]; rfl
  refine ⟨by omega, by omega, by omega, by omega, by rw [hx3, hpop8, hlo2, hhi2], by omega⟩

private theorem swar_mask0f_step (b r : Nat) (hb : b < 256) (hr : r < 5) :
    swarX2 b + swarX2 b / 16 + 16 * r < 256 ∧
    ((swarX2 b + swarX2 b / 16 + 16 * r) &&& 0x0f) = swarX3 b := by
  have hp := swar_byte_props b hb
  refine ⟨by omega, ?_⟩
  unfold swarX3
  rw [show (0x0f : Nat) = 2 ^ 4 - 1 by decide, Nat.and_two_pow_sub_one_eq_mod,
    Nat.and_two_pow_sub_one_eq_mod]
  omega

private def pack8 (b0 b1 b2 b3 b4 b5 b6 b7 : Nat) : Nat :=
  b0 + 256 * (b1 + 256 * (b2 + 256 * (b3 + 256 * (b4 + 256 * (b5 + 256 * (b6 + 256 * b7))))))

private theorem pack8_and (a0 a1 a2 a3 a4 a5 a6 a7 b0 b1 b2 b3 b4 b5 b6 b7 : Nat)
    (ha0 : a0 < 256) (ha1 : a1 < 256) (ha2 : a2 < 256) (ha3 : a3 < 256)
    (ha4 : a4 < 256) (ha5 : a5 < 256) (ha6 : a6 < 256) (_ha7 : a7 < 256)
    (hb0 : b0 < 256) (hb1 : b1 < 256) (hb2 : b2 < 256) (hb3 : b3 < 256)
    (hb4 : b4 < 256) (hb5 : b5 < 256) (hb6 : b6 < 256) (_hb7 : b7 < 256) :
    pack8 a0 a1 a2 a3 a4 a5 a6 a7 &&& pack8 b0 b1 b2 b3 b4 b5 b6 b7 =
      pack8 (a0 &&& b0) (a1 &&& b1) (a2 &&& b2) (a3 &&& b3)
        (a4 &&& b4) (a5 &&& b5) (a6 &&& b6) (a7 &&& b7) := by
  unfold pack8
  have h := nat_and_pow2 8
  simp only [show (2 : Nat) ^ 8 = 256 by decide] at h
  rw [h _ _ _ _ ha0 hb0, h _ _ _ _ ha1 hb1, h _ _ _ _ ha2 hb2, h _ _ _ _ ha3 hb3,
    h _ _ _ _ ha4 hb4, h _ _ _ _ ha5 hb5, h _ _ _ _ ha6 hb6]

private theorem pack8_lt (b0 b1 b2 b3 b4 b5 b6 b7 : Nat)
    (h0 : b0 < 256) (h1 : b1 < 256) (h2 : b2 < 256) (h3 : b3 < 256)
    (h4 : b4 < 256) (h5 : b5 < 256) (h6 : b6 < 256) (h7 : b7 < 256) :
    pack8 b0 b1 b2 b3 b4 b5 b6 b7 < 2 ^ 64 := by
  have step : ∀ a b N, b < 256 → a < N → b + 256 * a < 256 * N := fun a b N hb ha => by
    have := Nat.mul_le_mul_left 256 (Nat.succ_le_of_lt ha)
    rw [Nat.mul_succ] at this; omega
  have s7 : b7 < 2 ^ 8 := h7
  have s6 : b6 + 256 * b7 < 2 ^ 16 := by simpa using step b7 b6 (2 ^ 8) h6 s7
  have s5 : b5 + 256 * (b6 + 256 * b7) < 2 ^ 24 := by simpa using step _ b5 (2 ^ 16) h5 s6
  have s4 : b4 + 256 * (b5 + 256 * (b6 + 256 * b7)) < 2 ^ 32 := by simpa using step _ b4 (2 ^ 24) h4 s5
  have s3 : b3 + 256 * (b4 + 256 * (b5 + 256 * (b6 + 256 * b7))) < 2 ^ 40 := by simpa using step _ b3 (2 ^ 32) h3 s4
  have s2 : b2 + 256 * (b3 + 256 * (b4 + 256 * (b5 + 256 * (b6 + 256 * b7)))) < 2 ^ 48 := by simpa using step _ b2 (2 ^ 40) h2 s3
  have s1 : b1 + 256 * (b2 + 256 * (b3 + 256 * (b4 + 256 * (b5 + 256 * (b6 + 256 * b7))))) < 2 ^ 56 := by simpa using step _ b1 (2 ^ 48) h1 s2
  unfold pack8; simpa using step _ b0 (2 ^ 56) h0 s1

private theorem pack8_le (a0 a1 a2 a3 a4 a5 a6 a7 b0 b1 b2 b3 b4 b5 b6 b7 : Nat)
    (h0 : a0 ≤ b0) (h1 : a1 ≤ b1) (h2 : a2 ≤ b2) (h3 : a3 ≤ b3)
    (h4 : a4 ≤ b4) (h5 : a5 ≤ b5) (h6 : a6 ≤ b6) (h7 : a7 ≤ b7) :
    pack8 a0 a1 a2 a3 a4 a5 a6 a7 ≤ pack8 b0 b1 b2 b3 b4 b5 b6 b7 := by
  have step : ∀ a b c d, b ≤ d → a ≤ c → b + 256 * a ≤ d + 256 * c := fun a b c d hbd hac => by omega
  unfold pack8
  exact step _ _ _ _ h0 (step _ _ _ _ h1 (step _ _ _ _ h2 (step _ _ _ _ h3
    (step _ _ _ _ h4 (step _ _ _ _ h5 (step _ _ _ _ h6 h7))))))

private theorem pack8_add (a0 a1 a2 a3 a4 a5 a6 a7 b0 b1 b2 b3 b4 b5 b6 b7 : Nat) :
    pack8 a0 a1 a2 a3 a4 a5 a6 a7 + pack8 b0 b1 b2 b3 b4 b5 b6 b7 =
      pack8 (a0 + b0) (a1 + b1) (a2 + b2) (a3 + b3) (a4 + b4) (a5 + b5) (a6 + b6) (a7 + b7) := by
  have step : ∀ a b c d, (b + 256 * a) + (d + 256 * c) = (b + d) + 256 * (a + c) := fun _ _ _ _ => by omega
  unfold pack8
  rw [step, step, step, step, step, step, step]

private theorem pack8_sub (a0 a1 a2 a3 a4 a5 a6 a7 b0 b1 b2 b3 b4 b5 b6 b7 : Nat)
    (h0 : b0 ≤ a0) (h1 : b1 ≤ a1) (h2 : b2 ≤ a2) (h3 : b3 ≤ a3)
    (h4 : b4 ≤ a4) (h5 : b5 ≤ a5) (h6 : b6 ≤ a6) (h7 : b7 ≤ a7) :
    pack8 a0 a1 a2 a3 a4 a5 a6 a7 - pack8 b0 b1 b2 b3 b4 b5 b6 b7 =
      pack8 (a0 - b0) (a1 - b1) (a2 - b2) (a3 - b3) (a4 - b4) (a5 - b5) (a6 - b6) (a7 - b7) := by
  have step : ∀ a b c d, d ≤ b → c ≤ a → (b + 256 * a) - (d + 256 * c) = (b - d) + 256 * (a - c) :=
    fun _ _ _ _ _ _ => by omega
  have l6 : b6 + 256 * b7 ≤ a6 + 256 * a7 := by omega
  have l5 : b5 + 256 * (b6 + 256 * b7) ≤ a5 + 256 * (a6 + 256 * a7) := by omega
  have l4 : b4 + 256 * (b5 + 256 * (b6 + 256 * b7)) ≤ a4 + 256 * (a5 + 256 * (a6 + 256 * a7)) := by omega
  have l3 : b3 + 256 * (b4 + 256 * (b5 + 256 * (b6 + 256 * b7))) ≤ a3 + 256 * (a4 + 256 * (a5 + 256 * (a6 + 256 * a7))) := by omega
  have l2 : b2 + 256 * (b3 + 256 * (b4 + 256 * (b5 + 256 * (b6 + 256 * b7)))) ≤ a2 + 256 * (a3 + 256 * (a4 + 256 * (a5 + 256 * (a6 + 256 * a7)))) := by omega
  have l1 : b1 + 256 * (b2 + 256 * (b3 + 256 * (b4 + 256 * (b5 + 256 * (b6 + 256 * b7))))) ≤ a1 + 256 * (a2 + 256 * (a3 + 256 * (a4 + 256 * (a5 + 256 * (a6 + 256 * a7))))) := by omega
  unfold pack8
  rw [step _ _ _ _ h0 l1, step _ _ _ _ h1 l2, step _ _ _ _ h2 l3, step _ _ _ _ h3 l4,
    step _ _ _ _ h4 l5, step _ _ _ _ h5 l6, step _ _ _ _ h6 h7]

private theorem pack8_div2 (b0 b1 b2 b3 b4 b5 b6 b7 : Nat)
    (h0 : b0 < 256) (h1 : b1 < 256) (h2 : b2 < 256) (h3 : b3 < 256)
    (h4 : b4 < 256) (h5 : b5 < 256) (h6 : b6 < 256) :
    pack8 b0 b1 b2 b3 b4 b5 b6 b7 / 2 =
      pack8 (b0 / 2 + 128 * (b1 % 2)) (b1 / 2 + 128 * (b2 % 2)) (b2 / 2 + 128 * (b3 % 2))
            (b3 / 2 + 128 * (b4 % 2)) (b4 / 2 + 128 * (b5 % 2)) (b5 / 2 + 128 * (b6 % 2))
            (b6 / 2 + 128 * (b7 % 2)) (b7 / 2) := by
  have step : ∀ a b, b < 256 → (b + 256 * a) / 2 = (b / 2 + 128 * (a % 2)) + 256 * (a / 2) :=
    fun _ _ _ => by omega
  have hmod : ∀ a b, (b + 256 * a) % 2 = b % 2 := fun _ _ => by omega
  unfold pack8
  rw [step _ b0 h0, hmod, step _ b1 h1, hmod, step _ b2 h2, hmod, step _ b3 h3, hmod,
    step _ b4 h4, hmod, step _ b5 h5, hmod, step _ b6 h6]

private theorem pack8_div4 (b0 b1 b2 b3 b4 b5 b6 b7 : Nat)
    (h0 : b0 < 256) (h1 : b1 < 256) (h2 : b2 < 256) (h3 : b3 < 256)
    (h4 : b4 < 256) (h5 : b5 < 256) (h6 : b6 < 256) :
    pack8 b0 b1 b2 b3 b4 b5 b6 b7 / 4 =
      pack8 (b0 / 4 + 64 * (b1 % 4)) (b1 / 4 + 64 * (b2 % 4)) (b2 / 4 + 64 * (b3 % 4))
            (b3 / 4 + 64 * (b4 % 4)) (b4 / 4 + 64 * (b5 % 4)) (b5 / 4 + 64 * (b6 % 4))
            (b6 / 4 + 64 * (b7 % 4)) (b7 / 4) := by
  have step : ∀ a b, b < 256 → (b + 256 * a) / 4 = (b / 4 + 64 * (a % 4)) + 256 * (a / 4) :=
    fun _ _ _ => by omega
  have hmod : ∀ a b, (b + 256 * a) % 4 = b % 4 := fun _ _ => by omega
  unfold pack8
  rw [step _ b0 h0, hmod, step _ b1 h1, hmod, step _ b2 h2, hmod, step _ b3 h3, hmod,
    step _ b4 h4, hmod, step _ b5 h5, hmod, step _ b6 h6]

private theorem pack8_div16 (b0 b1 b2 b3 b4 b5 b6 b7 : Nat)
    (h0 : b0 < 256) (h1 : b1 < 256) (h2 : b2 < 256) (h3 : b3 < 256)
    (h4 : b4 < 256) (h5 : b5 < 256) (h6 : b6 < 256) :
    pack8 b0 b1 b2 b3 b4 b5 b6 b7 / 16 =
      pack8 (b0 / 16 + 16 * (b1 % 16)) (b1 / 16 + 16 * (b2 % 16)) (b2 / 16 + 16 * (b3 % 16))
            (b3 / 16 + 16 * (b4 % 16)) (b4 / 16 + 16 * (b5 % 16)) (b5 / 16 + 16 * (b6 % 16))
            (b6 / 16 + 16 * (b7 % 16)) (b7 / 16) := by
  have step : ∀ a b, b < 256 → (b + 256 * a) / 16 = (b / 16 + 16 * (a % 16)) + 256 * (a / 16) :=
    fun _ _ _ => by omega
  have hmod : ∀ a b, (b + 256 * a) % 16 = b % 16 := fun _ _ => by omega
  unfold pack8
  rw [step _ b0 h0, hmod, step _ b1 h1, hmod, step _ b2 h2, hmod, step _ b3 h3, hmod,
    step _ b4 h4, hmod, step _ b5 h5, hmod, step _ b6 h6]

private theorem pack8_div256 (b0 b1 b2 b3 b4 b5 b6 b7 : Nat) (h0 : b0 < 256) :
    pack8 b0 b1 b2 b3 b4 b5 b6 b7 / 256 = pack8 b1 b2 b3 b4 b5 b6 b7 0 := by
  unfold pack8; simp only [Nat.mul_zero, Nat.add_zero]; omega

private theorem pack8_div_pow16 (b0 b1 b2 b3 b4 b5 b6 b7 : Nat) (h0 : b0 < 256) (h1 : b1 < 256) :
    pack8 b0 b1 b2 b3 b4 b5 b6 b7 / 2 ^ 16 = pack8 b2 b3 b4 b5 b6 b7 0 0 := by
  rw [show (2 : Nat) ^ 16 = 256 * 256 by decide, ← Nat.div_div_eq_div_mul,
    pack8_div256 _ _ _ _ _ _ _ _ h0, pack8_div256 _ _ _ _ _ _ _ _ h1]

private theorem pack8_div_pow32 (b0 b1 b2 b3 b4 b5 b6 b7 : Nat)
    (h0 : b0 < 256) (h1 : b1 < 256) (h2 : b2 < 256) (h3 : b3 < 256) :
    pack8 b0 b1 b2 b3 b4 b5 b6 b7 / 2 ^ 32 = pack8 b4 b5 b6 b7 0 0 0 0 := by
  rw [show (2 : Nat) ^ 32 = 2 ^ 16 * 2 ^ 16 by decide, ← Nat.div_div_eq_div_mul,
    pack8_div_pow16 _ _ _ _ _ _ _ _ h0 h1, pack8_div_pow16 _ _ _ _ _ _ _ _ h2 h3]

private theorem pack8_mod128 (b0 b1 b2 b3 b4 b5 b6 b7 : Nat) (h0 : b0 < 128) :
    pack8 b0 b1 b2 b3 b4 b5 b6 b7 % 128 = b0 := by
  unfold pack8; omega

private theorem pack8_decomp (n : Nat) (hn : n < 2 ^ 64) :
    n = pack8 (n % 256) ((n / 2 ^ 8) % 256) ((n / 2 ^ 16) % 256) ((n / 2 ^ 24) % 256)
              ((n / 2 ^ 32) % 256) ((n / 2 ^ 40) % 256) ((n / 2 ^ 48) % 256) ((n / 2 ^ 56) % 256) := by
  have step : ∀ k, k = k % 256 + 256 * (k / 256) := fun k => by omega
  have d : ∀ a : Nat, n / 2 ^ a / 256 = n / 2 ^ (a + 8) := fun a => by
    rw [Nat.div_div_eq_div_mul, show (256 : Nat) = 2 ^ 8 by decide, ← Nat.pow_add]
  have htop : n / 2 ^ 56 < 256 := by
    have : 2 ^ 64 = 2 ^ 56 * 256 := by decide
    exact Nat.div_lt_of_lt_mul (by omega)
  unfold pack8
  conv_lhs =>
    rw [step n, show n / 256 = n / 2 ^ 8 by rfl]
    rw [step (n / 2 ^ 8), d 8]
    rw [step (n / 2 ^ 16), d 16]
    rw [step (n / 2 ^ 24), d 24]
    rw [step (n / 2 ^ 32), d 32]
    rw [step (n / 2 ^ 40), d 40]
    rw [step (n / 2 ^ 48), d 48]
  rw [Nat.mod_eq_of_lt htop]

private theorem bv_popcount64_eq (x : BitVec 64) :
    let i := x >>> (1 : Nat)
    let i1 := i &&& 0x5555555555555555#64
    let x1 := x - i1
    let i2 := x1 &&& 0x3333333333333333#64
    let i3 := x1 >>> (2 : Nat)
    let i4 := i3 &&& 0x3333333333333333#64
    let x2 := i2 + i4
    let i5 := x2 >>> (4 : Nat)
    let i6 := x2 + i5
    let x3 := i6 &&& 0x0f0f0f0f0f0f0f0f#64
    let acc := x3 + (x3 >>> (8 : Nat))
    let acc1 := acc + (acc >>> (16 : Nat))
    let acc2 := acc1 + (acc1 >>> (32 : Nat))
    let res := (acc2 &&& 0x7f#64).toNat
    i1.toNat ≤ x.toNat ∧
      i2.toNat + i4.toNat < 2 ^ 64 ∧
      x2.toNat + i5.toNat < 2 ^ 64 ∧
      res = popcountNat 64 x.toNat := by
  dsimp only
  let b0 := x.toNat % 256
  let b1 := (x.toNat / 2 ^ 8) % 256
  let b2 := (x.toNat / 2 ^ 16) % 256
  let b3 := (x.toNat / 2 ^ 24) % 256
  let b4 := (x.toNat / 2 ^ 32) % 256
  let b5 := (x.toNat / 2 ^ 40) % 256
  let b6 := (x.toNat / 2 ^ 48) % 256
  let b7 := (x.toNat / 2 ^ 56) % 256
  have hlt0 : b0 < 256 := Nat.mod_lt _ (by decide)
  have hlt1 : b1 < 256 := Nat.mod_lt _ (by decide)
  have hlt2 : b2 < 256 := Nat.mod_lt _ (by decide)
  have hlt3 : b3 < 256 := Nat.mod_lt _ (by decide)
  have hlt4 : b4 < 256 := Nat.mod_lt _ (by decide)
  have hlt5 : b5 < 256 := Nat.mod_lt _ (by decide)
  have hlt6 : b6 < 256 := Nat.mod_lt _ (by decide)
  have hlt7 : b7 < 256 := Nat.mod_lt _ (by decide)
  have hx_pack : x.toNat = pack8 b0 b1 b2 b3 b4 b5 b6 b7 := pack8_decomp x.toNat x.isLt
  have hp0 := swar_byte_props b0 hlt0; have hp1 := swar_byte_props b1 hlt1
  have hp2 := swar_byte_props b2 hlt2; have hp3 := swar_byte_props b3 hlt3
  have hp4 := swar_byte_props b4 hlt4; have hp5 := swar_byte_props b5 hlt5
  have hp6 := swar_byte_props b6 hlt6; have hp7 := swar_byte_props b7 hlt7
  -- Stage 1: i1 = (x >>> 1) &&& 0x55..55
  have hi1_eq : (x >>> (1 : Nat) &&& 0x5555555555555555#64).toNat =
      pack8 ((b0 / 2) &&& 0x55) ((b1 / 2) &&& 0x55) ((b2 / 2) &&& 0x55) ((b3 / 2) &&& 0x55)
            ((b4 / 2) &&& 0x55) ((b5 / 2) &&& 0x55) ((b6 / 2) &&& 0x55) ((b7 / 2) &&& 0x55) := by
    rw [BitVec.toNat_and, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, Nat.pow_one,
      hx_pack, pack8_div2 _ _ _ _ _ _ _ _ hlt0 hlt1 hlt2 hlt3 hlt4 hlt5 hlt6]
    have hm55 : (0x5555555555555555#64 : BitVec 64).toNat =
        pack8 0x55 0x55 0x55 0x55 0x55 0x55 0x55 0x55 := rfl
    rw [hm55, pack8_and _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
      swar_mask55_shift b0 (b1 % 2) hlt0, swar_mask55_shift b1 (b2 % 2) hlt1,
      swar_mask55_shift b2 (b3 % 2) hlt2, swar_mask55_shift b3 (b4 % 2) hlt3,
      swar_mask55_shift b4 (b5 % 2) hlt4, swar_mask55_shift b5 (b6 % 2) hlt5,
      swar_mask55_shift b6 (b7 % 2) hlt6]
  have hle1 : (x >>> (1 : Nat) &&& 0x5555555555555555#64).toNat ≤ x.toNat := by
    rw [hi1_eq, hx_pack]
    exact pack8_le _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hp0.1 hp1.1 hp2.1 hp3.1 hp4.1 hp5.1 hp6.1 hp7.1
  have hx1_eq : (x - (x >>> (1 : Nat) &&& 0x5555555555555555#64)).toNat =
      pack8 (swarX1 b0) (swarX1 b1) (swarX1 b2) (swarX1 b3)
            (swarX1 b4) (swarX1 b5) (swarX1 b6) (swarX1 b7) := by
    rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr hle1), hx_pack, hi1_eq]
    exact pack8_sub _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hp0.1 hp1.1 hp2.1 hp3.1 hp4.1 hp5.1 hp6.1 hp7.1
  -- Stage 2: x2 = (x1 &&& 0x33..33) + ((x1 >>> 2) &&& 0x33..33)
  set x1 := x - (x >>> (1 : Nat) &&& 0x5555555555555555#64)
  have hm33 : (0x3333333333333333#64 : BitVec 64).toNat =
      pack8 0x33 0x33 0x33 0x33 0x33 0x33 0x33 0x33 := rfl
  have hi2_eq : (x1 &&& 0x3333333333333333#64).toNat =
      pack8 (swarX1 b0 &&& 0x33) (swarX1 b1 &&& 0x33) (swarX1 b2 &&& 0x33) (swarX1 b3 &&& 0x33)
            (swarX1 b4 &&& 0x33) (swarX1 b5 &&& 0x33) (swarX1 b6 &&& 0x33) (swarX1 b7 &&& 0x33) := by
    rw [BitVec.toNat_and, hx1_eq, hm33]
    exact pack8_and _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
      hp0.2.1 hp1.2.1 hp2.2.1 hp3.2.1 hp4.2.1 hp5.2.1 hp6.2.1 hp7.2.1
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have hi4_eq : (x1 >>> (2 : Nat) &&& 0x3333333333333333#64).toNat =
      pack8 ((swarX1 b0 / 4) &&& 0x33) ((swarX1 b1 / 4) &&& 0x33) ((swarX1 b2 / 4) &&& 0x33)
            ((swarX1 b3 / 4) &&& 0x33) ((swarX1 b4 / 4) &&& 0x33) ((swarX1 b5 / 4) &&& 0x33)
            ((swarX1 b6 / 4) &&& 0x33) ((swarX1 b7 / 4) &&& 0x33) := by
    rw [BitVec.toNat_and, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, show (2 : Nat) ^ 2 = 4 by decide,
      hx1_eq, pack8_div4 _ _ _ _ _ _ _ _ hp0.2.1 hp1.2.1 hp2.2.1 hp3.2.1 hp4.2.1 hp5.2.1 hp6.2.1,
      hm33, pack8_and _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
        (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
      swar_mask33_shift (swarX1 b0) (swarX1 b1 % 4) hp0.2.1,
      swar_mask33_shift (swarX1 b1) (swarX1 b2 % 4) hp1.2.1,
      swar_mask33_shift (swarX1 b2) (swarX1 b3 % 4) hp2.2.1,
      swar_mask33_shift (swarX1 b3) (swarX1 b4 % 4) hp3.2.1,
      swar_mask33_shift (swarX1 b4) (swarX1 b5 % 4) hp4.2.1,
      swar_mask33_shift (swarX1 b5) (swarX1 b6 % 4) hp5.2.1,
      swar_mask33_shift (swarX1 b6) (swarX1 b7 % 4) hp6.2.1]
  have hx2_sum : (x1 &&& 0x3333333333333333#64).toNat + (x1 >>> (2 : Nat) &&& 0x3333333333333333#64).toNat =
      pack8 (swarX2 b0) (swarX2 b1) (swarX2 b2) (swarX2 b3)
            (swarX2 b4) (swarX2 b5) (swarX2 b6) (swarX2 b7) := by
    rw [hi2_eq, hi4_eq, pack8_add]; rfl
  have hsum2_lt : (x1 &&& 0x3333333333333333#64).toNat + (x1 >>> (2 : Nat) &&& 0x3333333333333333#64).toNat < 2 ^ 64 := by
    rw [hx2_sum]
    exact pack8_lt _ _ _ _ _ _ _ _ (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega) (by omega)
  set x2 := (x1 &&& 0x3333333333333333#64) + (x1 >>> (2 : Nat) &&& 0x3333333333333333#64)
  have hx2_eq : x2.toNat =
      pack8 (swarX2 b0) (swarX2 b1) (swarX2 b2) (swarX2 b3)
            (swarX2 b4) (swarX2 b5) (swarX2 b6) (swarX2 b7) := by
    rw [BitVec.toNat_add, Nat.mod_eq_of_lt hsum2_lt, hx2_sum]
  -- Stage 3: x3 = (x2 + (x2 >>> 4)) &&& 0x0f..0f
  have hs0 := swar_mask0f_step b0 (swarX2 b1 % 16) hlt0 hp1.2.2.2.1
  have hs1 := swar_mask0f_step b1 (swarX2 b2 % 16) hlt1 hp2.2.2.2.1
  have hs2 := swar_mask0f_step b2 (swarX2 b3 % 16) hlt2 hp3.2.2.2.1
  have hs3 := swar_mask0f_step b3 (swarX2 b4 % 16) hlt3 hp4.2.2.2.1
  have hs4 := swar_mask0f_step b4 (swarX2 b5 % 16) hlt4 hp5.2.2.2.1
  have hs5 := swar_mask0f_step b5 (swarX2 b6 % 16) hlt5 hp6.2.2.2.1
  have hs6 := swar_mask0f_step b6 (swarX2 b7 % 16) hlt6 hp7.2.2.2.1
  have hs7 := swar_mask0f_step b7 0 hlt7 (by decide)
  have hi6_sum : x2.toNat + (x2 >>> (4 : Nat)).toNat =
      pack8 (swarX2 b0 + swarX2 b0 / 16 + 16 * (swarX2 b1 % 16))
            (swarX2 b1 + swarX2 b1 / 16 + 16 * (swarX2 b2 % 16))
            (swarX2 b2 + swarX2 b2 / 16 + 16 * (swarX2 b3 % 16))
            (swarX2 b3 + swarX2 b3 / 16 + 16 * (swarX2 b4 % 16))
            (swarX2 b4 + swarX2 b4 / 16 + 16 * (swarX2 b5 % 16))
            (swarX2 b5 + swarX2 b5 / 16 + 16 * (swarX2 b6 % 16))
            (swarX2 b6 + swarX2 b6 / 16 + 16 * (swarX2 b7 % 16))
            (swarX2 b7 + swarX2 b7 / 16 + 16 * 0) := by
    rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, show (2 : Nat) ^ 4 = 16 by decide,
      hx2_eq, pack8_div16 _ _ _ _ _ _ _ _ (by omega) (by omega) (by omega) (by omega)
        (by omega) (by omega) (by omega), pack8_add]
    simp only [Nat.add_assoc, Nat.mul_zero, Nat.add_zero]
  have hsum3_lt : x2.toNat + (x2 >>> (4 : Nat)).toNat < 2 ^ 64 := by
    rw [hi6_sum]
    exact pack8_lt _ _ _ _ _ _ _ _ hs0.1 hs1.1 hs2.1 hs3.1 hs4.1 hs5.1 hs6.1 hs7.1
  set x3 := (x2 + (x2 >>> (4 : Nat))) &&& 0x0f0f0f0f0f0f0f0f#64
  have hx3_eq : x3.toNat =
      pack8 (swarX3 b0) (swarX3 b1) (swarX3 b2) (swarX3 b3)
            (swarX3 b4) (swarX3 b5) (swarX3 b6) (swarX3 b7) := by
    have hm0f : (0x0f0f0f0f0f0f0f0f#64 : BitVec 64).toNat =
        pack8 0x0f 0x0f 0x0f 0x0f 0x0f 0x0f 0x0f 0x0f := rfl
    rw [BitVec.toNat_and, BitVec.toNat_add, Nat.mod_eq_of_lt hsum3_lt, hi6_sum, hm0f,
      pack8_and _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
        hs0.1 hs1.1 hs2.1 hs3.1 hs4.1 hs5.1 hs6.1 hs7.1
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
      hs0.2, hs1.2, hs2.2, hs3.2, hs4.2, hs5.2, hs6.2, hs7.2]
  -- Stage 4: accumulate 8 byte counts via shifts 8, 16, 32 (zero carries, zero wrap).
  let c0 := swarX3 b0; let c1 := swarX3 b1; let c2 := swarX3 b2; let c3 := swarX3 b3
  let c4 := swarX3 b4; let c5 := swarX3 b5; let c6 := swarX3 b6; let c7 := swarX3 b7
  have hc0 : c0 ≤ 8 := hp0.2.2.2.2.2; have hc1 : c1 ≤ 8 := hp1.2.2.2.2.2
  have hc2 : c2 ≤ 8 := hp2.2.2.2.2.2; have hc3 : c3 ≤ 8 := hp3.2.2.2.2.2
  have hc4 : c4 ≤ 8 := hp4.2.2.2.2.2; have hc5 : c5 ≤ 8 := hp5.2.2.2.2.2
  have hc6 : c6 ≤ 8 := hp6.2.2.2.2.2; have hc7 : c7 ≤ 8 := hp7.2.2.2.2.2
  set acc := x3 + (x3 >>> (8 : Nat))
  have hacc_sum : x3.toNat + (x3 >>> (8 : Nat)).toNat =
      pack8 (c0 + c1) (c1 + c2) (c2 + c3) (c3 + c4) (c4 + c5) (c5 + c6) (c6 + c7) (c7 + 0) := by
    rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, show (2 : Nat) ^ 8 = 256 by decide,
      hx3_eq, pack8_div256 _ _ _ _ _ _ _ _ (by omega), pack8_add]
  have hacc_lt : x3.toNat + (x3 >>> (8 : Nat)).toNat < 2 ^ 64 := by
    rw [hacc_sum]; exact pack8_lt _ _ _ _ _ _ _ _ (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega) (by omega)
  have hacc_eq : acc.toNat =
      pack8 (c0 + c1) (c1 + c2) (c2 + c3) (c3 + c4) (c4 + c5) (c5 + c6) (c6 + c7) (c7 + 0) := by
    rw [BitVec.toNat_add, Nat.mod_eq_of_lt hacc_lt, hacc_sum]
  set acc1 := acc + (acc >>> (16 : Nat))
  have hacc1_sum : acc.toNat + (acc >>> (16 : Nat)).toNat =
      pack8 (c0 + c1 + (c2 + c3)) (c1 + c2 + (c3 + c4)) (c2 + c3 + (c4 + c5)) (c3 + c4 + (c5 + c6))
            (c4 + c5 + (c6 + c7)) (c5 + c6 + (c7 + 0)) (c6 + c7 + 0) (c7 + 0 + 0) := by
    rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, hacc_eq,
      pack8_div_pow16 _ _ _ _ _ _ _ _ (by omega) (by omega), pack8_add]
  have hacc1_lt : acc.toNat + (acc >>> (16 : Nat)).toNat < 2 ^ 64 := by
    rw [hacc1_sum]; exact pack8_lt _ _ _ _ _ _ _ _ (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega) (by omega)
  have hacc1_eq : acc1.toNat =
      pack8 (c0 + c1 + (c2 + c3)) (c1 + c2 + (c3 + c4)) (c2 + c3 + (c4 + c5)) (c3 + c4 + (c5 + c6))
            (c4 + c5 + (c6 + c7)) (c5 + c6 + (c7 + 0)) (c6 + c7 + 0) (c7 + 0 + 0) := by
    rw [BitVec.toNat_add, Nat.mod_eq_of_lt hacc1_lt, hacc1_sum]
  set acc2 := acc1 + (acc1 >>> (32 : Nat))
  have hacc2_sum : acc1.toNat + (acc1 >>> (32 : Nat)).toNat =
      pack8 (c0 + c1 + (c2 + c3) + (c4 + c5 + (c6 + c7)))
            (c1 + c2 + (c3 + c4) + (c5 + c6 + (c7 + 0)))
            (c2 + c3 + (c4 + c5) + (c6 + c7 + 0))
            (c3 + c4 + (c5 + c6) + (c7 + 0 + 0))
            (c4 + c5 + (c6 + c7) + 0) (c5 + c6 + (c7 + 0) + 0) (c6 + c7 + 0 + 0) (c7 + 0 + 0 + 0) := by
    rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, hacc1_eq,
      pack8_div_pow32 _ _ _ _ _ _ _ _ (by omega) (by omega) (by omega) (by omega), pack8_add]
  have hacc2_lt : acc1.toNat + (acc1 >>> (32 : Nat)).toNat < 2 ^ 64 := by
    rw [hacc2_sum]; exact pack8_lt _ _ _ _ _ _ _ _ (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega) (by omega)
  have hres : (acc2 &&& 0x7f#64).toNat = c0 + c1 + c2 + c3 + c4 + c5 + c6 + c7 := by
    rw [BitVec.toNat_and]
    change acc2.toNat &&& (2 ^ 7 - 1) = _
    rw [Nat.and_two_pow_sub_one_eq_mod, BitVec.toNat_add, Nat.mod_eq_of_lt hacc2_lt, hacc2_sum,
      pack8_mod128 _ _ _ _ _ _ _ _ (by omega)]
    omega
  -- Stage 5: popcountNat 64 equals sum of popcountNat 8 over the 8 bytes.
  have hpop_mod : ∀ (n : Nat), popcountNat 8 (n % 256) = popcountNat 8 n := by
    intro n
    apply popcountNat_ext
    intro j hj
    unfold bitAt
    have hdiv : (n % 256) / 2 ^ j % 2 = n / 2 ^ j % 2 := by
      have hdm := Nat.div_add_mod n 256
      have h256 : 256 = 2 ^ j * 2 ^ (8 - j) := by
        rw [← Nat.pow_add, Nat.add_sub_cancel' (by omega)]
      have hq : n / 2 ^ j = 2 ^ (8 - j) * (n / 256) + (n % 256) / 2 ^ j := by
        conv_lhs => rw [← hdm, show 256 * (n / 256) = 2 ^ j * (2 ^ (8 - j) * (n / 256)) by
          rw [← Nat.mul_assoc, ← h256]]
        rw [Nat.mul_add_div (Nat.pow_pos (by decide))]
      have hev : 2 ^ (8 - j) * (n / 256) % 2 = 0 := two_pow_mul_mod_two (8 - j) (n / 256) (by omega)
      rw [hq, Nat.add_mod, hev, Nat.zero_add, Nat.mod_mod]
    simp [hdiv]
  have hstep : ∀ k, popcountNat (8 * (k + 1)) x.toNat =
      popcountNat (8 * k) x.toNat + popcountNat 8 (x.toNat / 2 ^ (8 * k)) := by
    intro k; rw [show 8 * (k + 1) = 8 + 8 * k by omega, swar_pop_split 8 (8 * k)]
  have h64 : popcountNat 64 x.toNat =
      popcountNat 8 b0 + popcountNat 8 b1 + popcountNat 8 b2 + popcountNat 8 b3 +
      popcountNat 8 b4 + popcountNat 8 b5 + popcountNat 8 b6 + popcountNat 8 b7 := by
    change popcountNat (8 * 8) x.toNat = _
    rw [hstep 7, hstep 6, hstep 5, hstep 4,
      hstep 3, hstep 2, hstep 1, hstep 0, show popcountNat 0 x.toNat = 0 by rfl, Nat.zero_add]
    simp only [b0, b1, b2, b3, b4, b5, b6, b7, hpop_mod, Nat.mul_zero, Nat.pow_zero, Nat.div_one]
  refine ⟨hle1, hsum2_lt, hsum3_lt, ?_⟩
  rw [hres, h64]
  change swarX3 b0 + swarX3 b1 + swarX3 b2 + swarX3 b3 + swarX3 b4 + swarX3 b5 + swarX3 b6 + swarX3 b7 = _
  rw [hp0.2.2.2.2.1, hp1.2.2.2.2.1, hp2.2.2.2.2.1, hp3.2.2.2.2.1,
      hp4.2.2.2.2.1, hp5.2.2.2.2.1, hp6.2.2.2.2.1, hp7.2.2.2.2.1]

theorem popcount64_refines (x : U64) :
    ∃ n, popcount64 x = ok n ∧ n.val = popcountNat 64 x.val := by
  obtain ⟨hle1, hlt2, hlt3, heq⟩ := bv_popcount64_eq x.bv
  obtain ⟨s1, hs1, bs1⟩ := success (U64.ShiftRight_IScalar_spec x 1#i32 (by decide) (by decide))
  have vs1 : U64.bv s1 = U64.bv x >>> (1 : Nat) := bs1.2
  have bi1 : U64.bv (s1 &&& 6148914691236517205#u64) = (U64.bv x >>> (1 : Nat)) &&& 0x5555555555555555#64 := by
    change U64.bv s1 &&& _ = _; rw [vs1]; rfl
  obtain ⟨x1, hx1, vx1, _⟩ := success (U64.sub_spec (x := x) (y := s1 &&& 6148914691236517205#u64) (by
    change (U64.bv (s1 &&& 6148914691236517205#u64)).toNat ≤ (U64.bv x).toNat; rw [bi1]; exact hle1))
  have bx1 : U64.bv x1 = U64.bv x - ((U64.bv x >>> (1 : Nat)) &&& 0x5555555555555555#64) :=
    BitVec.eq_of_toNat_eq (by
      rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr hle1), ← bi1]; exact vx1)
  obtain ⟨s2, hs2, bs2⟩ := success (U64.ShiftRight_IScalar_spec x1 2#i32 (by decide) (by decide))
  have vs2 : U64.bv s2 = U64.bv x1 >>> (2 : Nat) := bs2.2
  have bi2 : U64.bv (x1 &&& 3689348814741910323#u64) = U64.bv x1 &&& 0x3333333333333333#64 := rfl
  have bi4 : U64.bv (s2 &&& 3689348814741910323#u64) = (U64.bv x1 >>> (2 : Nat)) &&& 0x3333333333333333#64 := by
    change U64.bv s2 &&& _ = _; rw [vs2]; rfl
  obtain ⟨x2, hx2, vx2⟩ := success (U64.add_spec
    (x := x1 &&& 3689348814741910323#u64) (y := s2 &&& 3689348814741910323#u64) (by
      rw [U64.max_eq]
      change (U64.bv (x1 &&& 3689348814741910323#u64)).toNat + (U64.bv (s2 &&& 3689348814741910323#u64)).toNat ≤ 2 ^ 64 - 1
      rw [bi2, bi4, bx1]; omega))
  have bx2 : U64.bv x2 = (U64.bv x1 &&& 0x3333333333333333#64) + ((U64.bv x1 >>> (2 : Nat)) &&& 0x3333333333333333#64) :=
    BitVec.eq_of_toNat_eq (by
      rw [BitVec.toNat_add, Nat.mod_eq_of_lt (by rw [bx1]; exact hlt2), ← bi2, ← bi4]; exact vx2)
  obtain ⟨s4, hs4, bs4⟩ := success (U64.ShiftRight_IScalar_spec x2 4#i32 (by decide) (by decide))
  have vs4 : U64.bv s4 = U64.bv x2 >>> (4 : Nat) := bs4.2
  obtain ⟨i6, hi6, vi6⟩ := success (U64.add_spec (x := x2) (y := s4) (by
    rw [U64.max_eq]
    change (U64.bv x2).toNat + (U64.bv s4).toNat ≤ 2 ^ 64 - 1
    rw [vs4, bx2, bx1]; omega))
  have bi6 : U64.bv i6 = U64.bv x2 + (U64.bv x2 >>> (4 : Nat)) := BitVec.eq_of_toNat_eq (by
    rw [BitVec.toNat_add, Nat.mod_eq_of_lt (by rw [bx2, bx1]; exact hlt3), ← vs4]; exact vi6)
  set x3 : U64 := i6 &&& 1085102592571150095#u64
  have bx3 : U64.bv x3 = U64.bv i6 &&& 0x0f0f0f0f0f0f0f0f#64 := rfl
  obtain ⟨s8, hs8, bs8⟩ := success (U64.ShiftRight_IScalar_spec x3 8#i32 (by decide) (by decide))
  have vs8 : U64.bv s8 = U64.bv x3 >>> (8 : Nat) := bs8.2
  set acc : U64 := core.num.U64.wrapping_add x3 s8
  have bacc : U64.bv acc = U64.bv x3 + (U64.bv x3 >>> (8 : Nat)) := by
    change U64.bv x3 + U64.bv s8 = _; rw [vs8]
  obtain ⟨s16, hs16, bs16⟩ := success (U64.ShiftRight_IScalar_spec acc 16#i32 (by decide) (by decide))
  have vs16 : U64.bv s16 = U64.bv acc >>> (16 : Nat) := bs16.2
  set acc1 : U64 := core.num.U64.wrapping_add acc s16
  have bacc1 : U64.bv acc1 = U64.bv acc + (U64.bv acc >>> (16 : Nat)) := by
    change U64.bv acc + U64.bv s16 = _; rw [vs16]
  obtain ⟨s32, hs32, bs32⟩ := success (U64.ShiftRight_IScalar_spec acc1 32#i32 (by decide) (by decide))
  have vs32 : U64.bv s32 = U64.bv acc1 >>> (32 : Nat) := bs32.2
  set acc2 : U64 := core.num.U64.wrapping_add acc1 s32
  have bacc2 : U64.bv acc2 = U64.bv acc1 + (U64.bv acc1 >>> (32 : Nat)) := by
    change U64.bv acc1 + U64.bv s32 = _; rw [vs32]
  refine ⟨UScalar.cast .U32 (acc2 &&& 127#u64), ?_, ?_⟩
  · simp only [popcount64, lift, bind_ok, hs1, hx1, hs2, hx2, hs4, hi6, hs8, hs16, hs32,
      x3, acc, acc1, acc2]
  · have hcast : (UScalar.cast .U32 (acc2 &&& 127#u64)).val = (acc2 &&& 127#u64).val := by
      rw [UScalar.cast_val_eq, UScalarTy.U32_numBits_eq]
      have hle : (acc2 &&& 127#u64).val ≤ 127 := by
        change (U64.bv acc2 &&& 127#64).toNat ≤ 127
        rw [BitVec.toNat_and]
        exact Nat.le_trans Nat.and_le_right (by decide)
      exact Nat.mod_eq_of_lt (by omega)
    rw [hcast]
    change (U64.bv acc2 &&& 127#64).toNat = popcountNat 64 (U64.bv x).toNat
    rw [bacc2, bacc1, bacc, bx3, bi6, bx2, bx1]
    exact heq

/-- Characterization of `ctz64`: returns `k ≤ 64` such that every bit `< k` is `0`,
and when `k < 64`, bit `k` is `1`. -/
theorem ctz64_spec (x : U64) :
    ∃ k, ctz64 x = ok k ∧
      k.val ≤ 64 ∧
      (∀ j < k.val, bitAt x.val j = false) ∧
      (k.val < 64 → bitAt x.val k.val = true) ∧
      (k.val = 64 ↔ x.val = 0) := by
  unfold ctz64
  by_cases hx0 : x = 0#u64
  · subst hx0
    refine ⟨64#u32, by simp, by decide, fun j _ => by simp [bitAt], fun h => absurd h (by decide),
      by simp⟩
  · have hxpos : 0 < x.val := by
      have : x.val ≠ 0 := fun h => hx0 ((UScalar.eq_equiv x 0#u64).mpr h)
      omega
    have hxlt64 : x.val < 2 ^ 64 := x.hBounds
    simp only [hx0, ↓reduceIte, lift, bind_ok]
    set neg : U64 := core.num.U64.wrapping_sub 0#u64 x
    set low : U64 := x &&& neg
    -- Let k be the least set bit index of x (exists since 0 < x.val < 2^64).
    have hex : ∃ k < 64, bitAt x.val k = true ∧ ∀ j < k, bitAt x.val j = false := by
      have haux : ∀ m ≤ 64, x.val % 2 ^ m ≠ 0 →
          ∃ k < m, bitAt x.val k = true ∧ ∀ j < k, bitAt x.val j = false := by
        intro m
        induction m with
        | zero => intro _ h; exact absurd (Nat.mod_one x.val) h
        | succ m ih =>
          intro hm hnz
          by_cases hprev : x.val % 2 ^ m = 0
          · refine ⟨m, Nat.lt_succ_self m, ?_, fun j hj => ?_⟩
            · unfold bitAt
              have hsplit : x.val % 2 ^ (m + 1) = x.val % 2 ^ m + 2 ^ m * ((x.val / 2 ^ m) % 2) := by
                rw [Nat.pow_succ, Nat.mod_mul]
              rw [hprev, Nat.zero_add] at hsplit
              have hne0 : (x.val / 2 ^ m) % 2 ≠ 0 := by
                intro h0; rw [h0, Nat.mul_zero] at hsplit; exact hnz hsplit
              have hlt2 : (x.val / 2 ^ m) % 2 < 2 := Nat.mod_lt _ (by decide)
              simp [show (x.val / 2 ^ m) % 2 = 1 by omega]
            · unfold bitAt
              have hdiv : 2 ^ (j + 1) ∣ 2 ^ m := Nat.pow_dvd_pow 2 (by omega)
              have h0 : x.val % 2 ^ (j + 1) = 0 :=
                Nat.dvd_iff_mod_eq_zero.mp (Nat.dvd_trans hdiv (Nat.dvd_iff_mod_eq_zero.mpr hprev))
              have hsplit : x.val % 2 ^ (j + 1) = x.val % 2 ^ j + 2 ^ j * ((x.val / 2 ^ j) % 2) := by
                rw [Nat.pow_succ, Nat.mod_mul]
              have hpos : 0 < 2 ^ j := Nat.pow_pos (by decide)
              have hbit0 : (x.val / 2 ^ j) % 2 = 0 := by
                by_contra hne
                have hge1 : 1 ≤ (x.val / 2 ^ j) % 2 := by omega
                have := Nat.mul_le_mul_left (2 ^ j) hge1
                omega
              simp [hbit0]
          · obtain ⟨k, hk, h1, h2⟩ := ih (by omega) hprev
            exact ⟨k, by omega, h1, h2⟩
      exact haux 64 (Nat.le_refl 64) (by rw [Nat.mod_eq_of_lt hxlt64]; omega)
    obtain ⟨k, hk64, hk1, hk0⟩ := hex
    -- Prove low.val = 2 ^ k!
    have hlow_eq : low.val = 2 ^ k := by
      have hneg_nat : neg.val = 2 ^ 64 - x.val := by
        change (0#64 - U64.bv x).toNat = 2 ^ 64 - x.val
        rw [BitVec.toNat_sub]
        simp only [BitVec.toNat_ofNat, Nat.zero_mod]
        change (2 ^ 64 - x.val) % 2 ^ 64 = 2 ^ 64 - x.val
        exact Nat.mod_eq_of_lt (by omega)
      have hdiv_k : 2 ^ k ∣ x.val := by
        have haux : ∀ m ≤ k, 2 ^ m ∣ x.val := by
          intro m
          induction m with
          | zero => intro _; exact Nat.one_dvd _
          | succ m ih =>
            intro hm
            have hd := ih (by omega)
            have hbit := hk0 m (by omega)
            unfold bitAt at hbit
            have hm0 : (x.val / 2 ^ m) % 2 = 0 := by
              have : (x.val / 2 ^ m) % 2 < 2 := Nat.mod_lt _ (by decide)
              simp at hbit; omega
            obtain ⟨q, hq⟩ := hd
            rw [hq, Nat.mul_div_cancel_left _ (Nat.pow_pos (by decide))] at hm0
            obtain ⟨r, hr⟩ := Nat.dvd_iff_mod_eq_zero.mpr hm0
            refine ⟨r, ?_⟩
            rw [hq, hr, Nat.pow_succ]; ring
        exact haux k (Nat.le_refl k)
      obtain ⟨q, hq⟩ := hdiv_k
      have hq_odd : q % 2 = 1 := by
        unfold bitAt at hk1
        rw [hq, Nat.mul_div_cancel_left _ (Nat.pow_pos (by decide))] at hk1
        simpa using hk1
      have hq_ge1 : 1 ≤ q := by omega
      have hpow_neg : neg.val = 2 ^ k * (2 ^ (64 - k) - q) := by
        rw [hneg_nat, hq, Nat.mul_sub, ← Nat.pow_add, Nat.add_sub_cancel' (Nat.le_of_lt hk64)]
      have hlow_nat : low.val = x.val &&& neg.val := by
        change (U64.bv x &&& U64.bv neg).toNat = (U64.bv x).toNat &&& (U64.bv neg).toNat
        exact BitVec.toNat_and (U64.bv x) (U64.bv neg)
      rw [hlow_nat]
      apply Nat.eq_of_testBit_eq
      intro i
      rw [Nat.testBit_and, Nat.testBit_two_pow]
      by_cases hik : i < k
      · have h1 : x.val.testBit i = false := by
          have := hk0 i hik; unfold bitAt at this
          rw [Nat.testBit, Nat.shiftRight_eq_div_pow]; simp at this ⊢; omega
        simp [h1, show k ≠ i by omega]
      · by_cases heq : i = k
        · subst heq
          have h1 : x.val.testBit i = true := by
            unfold bitAt at hk1
            rw [Nat.testBit, Nat.shiftRight_eq_div_pow]; simpa using hk1
          have h2 : neg.val.testBit i = true := by
            rw [Nat.testBit, Nat.shiftRight_eq_div_pow, hpow_neg,
              Nat.mul_div_cancel_left _ (Nat.pow_pos (by decide))]
            have hpow_even : 2 ^ (64 - i) % 2 = 0 := by
              rw [show 64 - i = (63 - i) + 1 by omega, Nat.pow_succ]; omega
            have : (2 ^ (64 - i) - q) % 2 = 1 := by
              have hle : q ≤ 2 ^ (64 - i) := by
                have : 2 ^ i * q < 2 ^ 64 := by rw [← hq]; exact hxlt64
                have : 2 ^ 64 = 2 ^ i * 2 ^ (64 - i) := by rw [← Nat.pow_add, Nat.add_sub_cancel' (Nat.le_of_lt hk64)]
                nlinarith [Nat.pow_pos (show 0 < 2 by decide) (n := i)]
              omega
            simp [this]
          simp [h1, h2]
        · have hgt : k < i := by omega
          by_cases hi64 : i < 64
          · have hbit_comp : x.val.testBit i = !(neg.val.testBit i) := by
              set d := i - k
              have hd1 : 1 ≤ d := by omega
              have hdivx : x.val / 2 ^ i = q / 2 ^ d := by
                rw [hq, show i = k + d by omega, Nat.pow_add, Nat.mul_div_mul_left _ _ (Nat.pow_pos (by decide))]
              have hdivn : neg.val / 2 ^ i = (2 ^ (64 - k) - q) / 2 ^ d := by
                rw [hpow_neg, show i = k + d by omega, Nat.pow_add, Nat.mul_div_mul_left _ _ (Nat.pow_pos (by decide))]
              rw [Nat.testBit, Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow, hdivx, hdivn]
              have hq_mod : q % 2 ^ d ≥ 1 := by
                have h2d : 2 ∣ 2 ^ d := by rw [show d = (d - 1) + 1 by omega, Nat.pow_succ]; exact Nat.dvd_mul_left 2 _
                have : q % 2 ^ d % 2 = 1 := by rw [Nat.mod_mod_of_dvd q h2d]; exact hq_odd
                omega
              have h2sub : 2 ^ d ∣ 2 ^ (64 - k) := Nat.pow_dvd_pow 2 (by omega)
              obtain ⟨M, hM⟩ := h2sub
              have hq_le : q < 2 ^ (64 - k) := by
                have : 2 ^ k * q < 2 ^ 64 := by rw [← hq]; exact hxlt64
                have : 2 ^ 64 = 2 ^ k * 2 ^ (64 - k) := by rw [← Nat.pow_add, Nat.add_sub_cancel' (Nat.le_of_lt hk64)]
                nlinarith [Nat.pow_pos (show 0 < 2 by decide) (n := k)]
              have hsub_div : (2 ^ (64 - k) - q) / 2 ^ d = M - 1 - q / 2 ^ d := by
                have hdm := Nat.div_add_mod q (2 ^ d)
                have hlt := Nat.mod_lt q (Nat.pow_pos (show 0 < 2 by decide) (n := d))
                have hMpos : M ≥ q / 2 ^ d + 1 := by nlinarith
                have hMsplit : 2 ^ d * M = 2 ^ d * (M - 1 - q / 2 ^ d) + 2 ^ d * (q / 2 ^ d) + 2 ^ d := by
                  rw [← Nat.mul_add, ← Nat.mul_add_one]; congr 1; omega
                have hnum : 2 ^ (64 - k) - q = 2 ^ d * (M - 1 - q / 2 ^ d) + (2 ^ d - q % 2 ^ d) := by
                  rw [hM]; omega
                have hd0 : (2 ^ d - q % 2 ^ d) / 2 ^ d = 0 := Nat.div_eq_of_lt (by omega)
                rw [hnum, Nat.mul_add_div (Nat.pow_pos (by decide)), hd0, Nat.add_zero]
              have hM_even : M % 2 = 0 := by
                have h2d1 : 2 ^ (d + 1) ∣ 2 ^ (64 - k) := Nat.pow_dvd_pow 2 (by omega)
                rw [hM, Nat.pow_succ] at h2d1
                have := (Nat.mul_dvd_mul_iff_left (Nat.pow_pos (show 0 < 2 by decide) (n := d))).mp h2d1
                exact Nat.dvd_iff_mod_eq_zero.mp this
              rw [hsub_div]
              have hMge : M ≥ 1 + q / 2 ^ d := by
                have := Nat.div_mul_le_self q (2 ^ d)
                nlinarith [Nat.pow_pos (show 0 < 2 by decide) (n := d)]
              have : ((M - 1 - q / 2 ^ d) % 2 = 1) ↔ ((q / 2 ^ d) % 2 = 0) := by omega
              cases hq0 : decide ((q / 2 ^ d) % 2 = 1) <;> simp_all
            rw [hbit_comp]
            cases neg.val.testBit i <;> simp [show k ≠ i by omega]
          · have h1 : x.val.testBit i = false := by
              rw [Nat.testBit, Nat.shiftRight_eq_div_pow,
                Nat.div_eq_of_lt (Nat.lt_of_lt_of_le hxlt64 (Nat.pow_le_pow_right (by decide) (by omega)))]
              rfl
            simp [h1, show k ≠ i by omega]
    -- Now `core.num.U64.leading_zeros low` equals `63 - k`!
    have hlz : (core.num.U64.leading_zeros low).val = 63 - k := by
      have hne0 : low.bv ≠ 0 := by
        intro h; have := congrArg BitVec.toNat h
        change low.val = 0 at this; rw [hlow_eq] at this
        exact Nat.ne_of_gt (Nat.pow_pos (by decide : 0 < 2)) this
      simp only [core.num.U64.leading_zeros, BitVec.leadingZeros, hne0, ↓reduceIte,
        UScalar.val]
      change (64 - Nat.log 2 low.val - 1) % 2 ^ 32 = 63 - k
      rw [hlow_eq, Nat.log_pow (by decide : 1 < 2) k, show 64 - k - 1 = 63 - k by omega]
      exact Nat.mod_eq_of_lt (by omega)
    have h63 : (63#u32).val = 63 := rfl
    obtain ⟨res, hres, vres, _⟩ := success (U32.sub_spec (x := 63#u32) (y := core.num.U64.leading_zeros low) (by
      rw [hlz, h63]; omega))
    refine ⟨res, hres, ?_, ?_, ?_, ?_⟩
    · rw [vres, hlz, h63]; omega
    · intro j hj; rw [vres, hlz, h63] at hj; exact hk0 j (by omega)
    · intro _; rw [vres, hlz, h63]; simpa [show 63 - (63 - k) = k by omega] using hk1
    · rw [vres, hlz, h63]; constructor <;> intro h <;> omega

/-- Characterization of `cto64`: returns `k ≤ 64` such that every bit `< k` is `1`,
and when `k < 64`, bit `k` is `0`. -/
theorem cto64_spec (x : U64) :
    ∃ k, cto64 x = ok k ∧
      k.val ≤ 64 ∧
      (∀ j < k.val, bitAt x.val j = true) ∧
      (k.val < 64 → bitAt x.val k.val = false) := by
  unfold cto64
  simp only [lift, bind_ok]
  obtain ⟨k, hk, hle, h0, h1, _⟩ := ctz64_spec (~~~ x)
  have hnot_bit : ∀ j < 64, bitAt (~~~ x).val j = !bitAt x.val j := by
    intro j hj
    have hbv : (~~~ x).bv = ~~~ x.bv := rfl
    have htb := congrArg (fun b : BitVec 64 => b.getLsbD j) hbv
    simp only [BitVec.getLsbD_not, hj, decide_true, Bool.true_and] at htb
    have hget : ∀ (u : U64), u.bv.getLsbD j = bitAt u.val j := by
      intro u
      rw [BitVec.getLsbD_eq_getElem (by omega), BitVec.getElem_eq_testBit_toNat,
        Nat.testBit, Nat.shiftRight_eq_div_pow]
      unfold bitAt
      have : u.bv.toNat / 2 ^ j % 2 < 2 := Nat.mod_lt _ (by decide)
      cases h : decide (u.bv.toNat / 2 ^ j % 2 = 1) <;> simp_all
    rwa [hget, hget] at htb
  refine ⟨k, hk, hle, fun j hj => ?_, fun hlt => ?_⟩
  · have h := h0 j hj
    rw [hnot_bit j (by omega)] at h
    simpa using h
  · have h := h1 hlt
    rw [hnot_bit k.val hlt] at h
    simpa using h

end SelectiveProof
