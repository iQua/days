import Proof.Selective.Bits

/-!
# Circular bitmap ring refinements (R25)

Proves all twelve circular bitmap primitives in `RustTime.roce_selective`:
`ring_test`, `ring_set`, `ring_clear`, `ring_clear_range`, `ring_close_prefix`,
`ring_extract_sack`, `ring_or_sack`, `ring_find_first_set`, `ring_fill_unacked`,
`bitmap_popcount`, `ring_zero_outside`, and `bitmaps_disjoint`.
-/

namespace SelectiveProof

open Aeneas Aeneas.Std Result Protocols RustTime RustTime.roce_selective SelectiveSpec

/-! ## Slice projection and ring invariant -/

/-- Natural-number view of a `Slice U64`. -/
def sliceBits (words : Slice U64) : List Nat := words.val.map (·.val)

/-- Safe word read from a `Slice U64`. -/
def wordVal (words : Slice U64) (w : Nat) : Nat :=
  (words.val[w]?.map (·.val)).getD 0

/-- Bit `(w, b)` of a `Slice U64`. -/
def sliceBit (words : Slice U64) (w b : Nat) : Bool :=
  bitAt (wordVal words w) b

/-- Total population count across all 64-bit words of a slice. -/
def slicePopcount (words : Slice U64) : Nat :=
  words.val.foldl (fun acc w => acc + popcountNat 64 w.val) 0

/-- Canonical finite ordinal set stored in circular bitmap `words` over `[lo, hi)`. -/
def sliceSet (words : Slice U64) (lo hi : Nat) : List Nat :=
  ringProject (sliceBits words) lo hi

/-- Circular bitmap invariant: nonzero length `≤ 510` (covering `reorder_packets ≤ 32640`),
window span `hi - lo ≤ 64 * len`, and every set bit maps to an ordinal inside `[lo, hi)`. -/
def RingInv (words : Slice U64) (lo hi : Nat) : Prop :=
  0 < words.length ∧ words.length ≤ 510 ∧ lo ≤ hi ∧ hi - lo ≤ words.length * 64 ∧
    ∀ w < words.length, ∀ b < 64, sliceBit words w b = true →
      ∃ ord, lo ≤ ord ∧ ord < hi ∧ (ord / 64) % words.length = w ∧ ord % 64 = b

/-- Disjointness of two equal-length circular bitmaps. -/
def SliceDisjoint (a b : Slice U64) : Prop :=
  a.length = b.length ∧
    ∀ w < a.length, ∀ k < 64, !(sliceBit a w k && sliceBit b w k) = true

theorem sliceBits_length (words : Slice U64) : (sliceBits words).length = words.length := by
  simp [sliceBits, Slice.length]

theorem sliceBits_get! (words : Slice U64) {w : Nat} (hw : w < words.length) :
    (sliceBits words)[w]! = wordVal words w := by
  have h2 : w < words.val.length := hw
  simp [sliceBits, wordVal, h2]

theorem wordBit_sliceBits (words : Slice U64) (ord : Nat) (hpos : 0 < words.length) :
    wordBit (sliceBits words) ord = sliceBit words ((ord / 64) % words.length) (ord % 64) := by
  unfold wordBit sliceBit bitAt
  rw [sliceBits_length]
  have hne : words.length ≠ 0 := by omega
  have hmod : (ord / 64) % words.length < words.length := Nat.mod_lt _ hpos
  simp [hne, sliceBits_get! words hmod]

theorem mem_sliceSet (words : Slice U64) (lo hi ord : Nat) (hpos : 0 < words.length) :
    mem ord (sliceSet words lo hi) =
      (decide (lo ≤ ord ∧ ord < hi) && sliceBit words ((ord / 64) % words.length) (ord % 64)) := by
  unfold sliceSet
  rw [mem_ringProject, wordBit_sliceBits words ord hpos]

theorem sliceSet_sorted (words : Slice U64) (lo hi : Nat) :
    isSortedNodup (sliceSet words lo hi) = true :=
  ringProject_sorted (sliceBits words) lo hi

private theorem mod_shift_cancel (q w n : Nat) (hw : w < n) :
    (q + (w + n - q % n) % n) % n = w := by
  have hpos : 0 < n := by omega
  have hlt : q % n < n := Nat.mod_lt q hpos
  rw [Nat.add_mod_mod, ← Nat.mod_add_mod]
  have heq : q % n + (w + n - q % n) = w + n := by omega
  rw [heq, Nat.add_mod_right, Nat.mod_eq_of_lt hw]

private theorem u64_size_eq : U64.size = 2 ^ 64 := by
  simp [U64.size, U64.numBits, UScalarTy.U64_numBits_eq]

private theorem u64_val_lt (x : U64) : x.val < 2 ^ 64 := by
  simpa [UScalarTy.U64_numBits_eq] using x.hBounds

private theorem testBit_eq_bitAt (n k : Nat) : n.testBit k = bitAt n k := by
  rw [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.one_and_eq_mod_two]
  unfold bitAt
  have : n / 2 ^ k % 2 < 2 := Nat.mod_lt _ (by decide)
  by_cases h : n / 2 ^ k % 2 = 1 <;> simp [h]

private theorem wordVal_eq_getElem (words : Slice U64) {i j : Nat}
    (hi : i < words.length) (hij : i = j) :
    (words.val[i]'hi).val = wordVal words j := by
  subst hij; simp [wordVal, List.getElem?_eq_getElem hi]

private theorem wordVal_of_set (ws ws1 : Slice U64) (idx : Nat) (v : U64)
    (hval : ws1.val = ws.val.set idx v) (wi : Nat) (hwi : wi < ws.length) :
    wordVal ws1 wi = if idx = wi then v.val else wordVal ws wi := by
  unfold wordVal
  rw [hval, List.getElem?_set]
  by_cases h : idx = wi
  · subst h; simp [hwi]
  · simp [h]

private theorem slice_update_ok (v : Slice U64) (i : Usize) (x : U64)
    (h : i.val < v.length) :
    ∃ v1, Slice.update v i x = ok v1 ∧ v1.length = v.length ∧ v1.val = v.val.set i.val x := by
  obtain ⟨v1, h1, h2⟩ := success (Slice.update_spec v i x h)
  exact ⟨v1, h1, by rw [h2, Slice.set_length], by rw [h2, Slice.set_val_eq]⟩

private theorem slice_index_mut_ok (v : Slice U64) (i : Usize)
    (h : i.val < v.length) :
    ∃ x back, Slice.index_mut_usize v i = ok (x, back) ∧ x = v.val[i.val]'h ∧
      ∀ y, (back y).length = v.length ∧ (back y).val = v.val.set i.val y := by
  obtain ⟨⟨x, back⟩, h1, h2, h3⟩ := success (Slice.index_mut_usize_spec v i h)
  exact ⟨x, back, h1, h2, fun y => by rw [h3]; exact ⟨Slice.set_length _ _ _, Slice.set_val_eq _ _ _⟩⟩

private theorem u64_eq_zero_of_not_bne {x : U64} (h : ¬ ((x != 0#u64) = true)) : x = 0#u64 := by
  cases h1 : (x == 0#u64)
  · simp [bne, h1] at h
  · exact beq_iff_eq.mp h1

/-- Helper: bit index arithmetic for `(ord >>> 6) % count` and `ord &&& 63`. -/
theorem ord_index_math (words : Slice U64) (ord : U64)
    (hpos : 0 < words.length) (hlen : words.length ≤ 510) :
    let count := UScalar.cast .U64 (Slice.len words)
    ∃ q w, ord >>> 6#i32 = ok q ∧
      q % count = ok w ∧
      count.val = words.length ∧
      (UScalar.cast .Usize w).val = (ord.val / 64) % words.length ∧
      (UScalar.cast .Usize w).val < words.length ∧
      (UScalar.cast .U32 (ord &&& 63#u64)).val = ord.val % 64 ∧
      (UScalar.cast .U32 (ord &&& 63#u64)).val < 64 := by
  have hcnt : (UScalar.cast .U64 (Slice.len words)).val = words.length := by
    rw [UScalar.cast_val_eq, Slice.len_val, UScalarTy.U64_numBits_eq]
    exact Nat.mod_eq_of_lt (by omega)
  obtain ⟨q, hq, bq⟩ := success (U64.ShiftRight_IScalar_spec ord 6#i32 (by decide) (by decide))
  have vq : q.val = ord.val / 64 := by
    rw [bq.1, Nat.shiftRight_eq_div_pow]; rfl
  obtain ⟨w, hw, vw⟩ := success (U64.rem_spec (x := q) (y := UScalar.cast .U64 (Slice.len words)) (by
    rw [hcnt]; omega))
  have vw' : w.val = (ord.val / 64) % words.length := by rw [vw, vq, hcnt]
  have hwlt : w.val < words.length := by rw [vw']; exact Nat.mod_lt _ hpos
  have hwusz : (UScalar.cast .Usize w).val = (ord.val / 64) % words.length := by
    rw [UScalar.cast_val_eq, vw']
    rcases System.Platform.numBits_eq with h | h <;>
      simp only [UScalarTy.Usize_numBits_eq, h] <;> exact Nat.mod_eq_of_lt (by omega)
  have hand : (ord &&& 63#u64).val = ord.val % 64 := by
    change (U64.bv ord &&& 63#64).toNat = (U64.bv ord).toNat % 64
    rw [BitVec.toNat_and]
    simpa using Nat.and_two_pow_sub_one_eq_mod (U64.bv ord).toNat 6
  have hb32 : (UScalar.cast .U32 (ord &&& 63#u64)).val = ord.val % 64 := by
    rw [UScalar.cast_val_eq, hand, UScalarTy.U32_numBits_eq]
    exact Nat.mod_eq_of_lt (by have := Nat.mod_lt ord.val (by decide : 0 < 64); omega)
  refine ⟨q, w, hq, hw, hcnt, hwusz, by omega, hb32, by rw [hb32]; exact Nat.mod_lt _ (by decide)⟩

/-- Helper: single-bit mask `1#u64 <<< b` for `b < 64`. -/
theorem bit_mask_spec (b : U32) (hb : b.val < 64) :
    ∃ m : U64, 1#u64 <<< b = ok m ∧ m.val = 2 ^ b.val ∧
      ∀ k < 64, bitAt m.val k = decide (k = b.val) := by
  obtain ⟨m, hm, bm⟩ := success (U64.ShiftLeft_spec 1#u64 b hb)
  have vm : m.val = 2 ^ b.val := by
    have := bm.1
    rw [show (1#u64).val = 1 from rfl, Nat.shiftLeft_eq, Nat.one_mul,
      u64_size_eq,
      Nat.mod_eq_of_lt (Nat.pow_lt_pow_right (by decide) hb)] at this
    exact this
  refine ⟨m, hm, vm, fun k hk => ?_⟩
  unfold bitAt
  rw [vm]
  by_cases hkb : k = b.val
  · subst hkb; rw [Nat.div_self (Nat.pow_pos (by decide))]; simp
  · by_cases hlt : b.val < k
    · rw [Nat.div_eq_of_lt (Nat.pow_lt_pow_right (by decide) hlt)]; simp [hkb]
    · have hgt : k < b.val := by omega
      have hdiv : 2 ^ b.val / 2 ^ k = 2 ^ (b.val - k) := by
        conv_lhs => rw [show b.val = k + (b.val - k) by omega, Nat.pow_add,
          Nat.mul_div_cancel_left _ (Nat.pow_pos (by decide))]
      have hev : 2 ^ (b.val - k) % 2 = 0 := by
        rw [show b.val - k = (b.val - k - 1) + 1 by omega, Nat.pow_succ]; omega
      rw [hdiv, hev]; simp [hkb]

/-- Helper: contiguous mask `((1 << take) - 1) << bit` (or `u64::MAX` when `take == 64`). -/
theorem range_mask_spec (bit take : Nat) (hbit : bit < 64) (htake1 : 1 ≤ take)
    (hsum : bit + take ≤ 64) :
    ∀ (bU : U32) (tU : U64), bU.val = bit → tU.val = take →
    ∃ m : U64,
      (if tU = 64#u64 then ok core.num.U64.MAX
       else do
         let s ← 1#u64 <<< UScalar.cast .U32 tU
         let s1 ← s - 1#u64
         s1 <<< bU) = ok m ∧
      ∀ k < 64, bitAt m.val k = decide (bit ≤ k ∧ k < bit + take) := by
  intro bU tU hb ht
  by_cases h64 : take = 64
  · have hbit0 : bit = 0 := by omega
    have htEq : tU = 64#u64 := (UScalar.eq_equiv tU 64#u64).mpr (by rw [ht, h64]; rfl)
    refine ⟨core.num.U64.MAX, by simp [htEq], fun k hk => ?_⟩
    have hmax : core.num.U64.MAX.val = 2 ^ 64 - 1 := rfl
    unfold bitAt; rw [hmax]
    have h1 : (2 ^ 64 - 1) / 2 ^ k = 2 ^ (64 - k) - 1 := by
      have hpow : 2 ^ 64 = 2 ^ k * 2 ^ (64 - k) := by rw [← Nat.pow_add, Nat.add_sub_cancel' (Nat.le_of_lt hk)]
      have hpos : 0 < 2 ^ k := Nat.pow_pos (by decide)
      have hge1 : 1 ≤ 2 ^ (64 - k) := Nat.one_le_two_pow
      have hle64 : 2 ^ k ≤ 2 ^ 64 := by rw [hpow]; exact Nat.le_mul_of_pos_right _ hge1
      have heq : 2 ^ 64 - 1 = 2 ^ k * (2 ^ (64 - k) - 1) + (2 ^ k - 1) := by
        rw [Nat.mul_sub, Nat.mul_one, ← hpow]; omega
      rw [heq, Nat.mul_add_div hpos, Nat.div_eq_of_lt (by omega), Nat.add_zero]
    have hodd : (2 ^ (64 - k) - 1) % 2 = 1 := by
      rw [show 64 - k = (63 - k) + 1 by omega, Nat.pow_succ]
      have : 1 ≤ 2 ^ (63 - k) := Nat.one_le_two_pow; omega
    rw [h1, hodd]; simp [hbit0, h64, hk]
  · have htNe : tU ≠ 64#u64 := fun h => h64 (by rw [← ht, h]; rfl)
    have hlt64 : take < 64 := by omega
    have ht32 : (UScalar.cast .U32 tU).val = take := by
      rw [UScalar.cast_val_eq, ht, UScalarTy.U32_numBits_eq]
      exact Nat.mod_eq_of_lt (by omega)
    obtain ⟨s, hs, vs, _⟩ := bit_mask_spec (UScalar.cast .U32 tU) (by omega)
    rw [ht32] at vs
    obtain ⟨s1, hs1, vs1, _⟩ := success (U64.sub_spec (x := s) (y := 1#u64) (by
      rw [vs]; change 1 ≤ 2 ^ take; exact Nat.one_le_two_pow))
    rw [vs, show (1#u64).val = 1 from rfl] at vs1
    obtain ⟨m, hm, bm⟩ := success (U64.ShiftLeft_spec s1 bU (by omega))
    have vm : m.val = (2 ^ take - 1) * 2 ^ bit := by
      have := bm.1
      rw [vs1, hb, Nat.shiftLeft_eq, u64_size_eq] at this
      have hfit : (2 ^ take - 1) * 2 ^ bit < 2 ^ 64 := by
        have hge1 : 1 ≤ 2 ^ take := Nat.one_le_two_pow
        have h1 : (2 ^ take - 1) * 2 ^ bit < 2 ^ take * 2 ^ bit :=
          Nat.mul_lt_mul_of_pos_right (by omega) (Nat.pow_pos (by decide))
        have h2 : 2 ^ take * 2 ^ bit = 2 ^ (take + bit) := (Nat.pow_add 2 take bit).symm
        have h3 : 2 ^ (take + bit) ≤ 2 ^ 64 := Nat.pow_le_pow_right (by decide) (by omega)
        omega
      rwa [Nat.mod_eq_of_lt hfit] at this
    refine ⟨m, by simp [htNe, hs, hs1, hm], fun k hk => ?_⟩
    unfold bitAt; rw [vm]
    by_cases hlo : k < bit
    · have hdiv : (2 ^ take - 1) * 2 ^ bit / 2 ^ k = (2 ^ take - 1) * 2 ^ (bit - k) := by
        conv_lhs => rw [show bit = k + (bit - k) by omega, Nat.pow_add, ← Nat.mul_assoc,
          Nat.mul_comm (2 ^ take - 1) (2 ^ k), Nat.mul_assoc,
          Nat.mul_div_cancel_left _ (Nat.pow_pos (by decide))]
      have hev : 2 ^ (bit - k) % 2 = 0 := by
        rw [show bit - k = (bit - k - 1) + 1 by omega, Nat.pow_succ]; omega
      rw [hdiv, Nat.mul_mod, hev]; simp [show ¬ bit ≤ k by omega]
    · by_cases hhi : k < bit + take
      · set d := k - bit
        have hdiv : (2 ^ take - 1) * 2 ^ bit / 2 ^ k = (2 ^ take - 1) / 2 ^ d := by
          rw [show k = bit + d by omega, Nat.pow_add, Nat.mul_comm (2 ^ take - 1) (2 ^ bit),
            Nat.mul_div_mul_left _ _ (Nat.pow_pos (by decide))]
        have hpow : (2 ^ take - 1) / 2 ^ d = 2 ^ (take - d) - 1 := by
          have h1 : 2 ^ take = 2 ^ d * 2 ^ (take - d) := by rw [← Nat.pow_add, Nat.add_sub_cancel' (by omega)]
          have hpos : 0 < 2 ^ d := Nat.pow_pos (by decide)
          have hge1 : 1 ≤ 2 ^ (take - d) := Nat.one_le_two_pow
          have hlet : 2 ^ d ≤ 2 ^ take := by rw [h1]; exact Nat.le_mul_of_pos_right _ hge1
          have heq : 2 ^ take - 1 = 2 ^ d * (2 ^ (take - d) - 1) + (2 ^ d - 1) := by
            rw [Nat.mul_sub, Nat.mul_one, ← h1]; omega
          rw [heq, Nat.mul_add_div hpos, Nat.div_eq_of_lt (by omega), Nat.add_zero]
        have hodd : (2 ^ (take - d) - 1) % 2 = 1 := by
          rw [show take - d = (take - d - 1) + 1 by omega, Nat.pow_succ]
          have : 1 ≤ 2 ^ (take - d - 1) := Nat.one_le_two_pow; omega
        rw [hdiv, hpow, hodd]; simp [show bit ≤ k by omega, hhi]
      · have hlt_num : (2 ^ take - 1) * 2 ^ bit < 2 ^ k := by
          have hge1 : 1 ≤ 2 ^ take := Nat.one_le_two_pow
          have h1 : (2 ^ take - 1) * 2 ^ bit < 2 ^ take * 2 ^ bit :=
            Nat.mul_lt_mul_of_pos_right (by omega) (Nat.pow_pos (by decide))
          have h2 : 2 ^ take * 2 ^ bit = 2 ^ (bit + take) := by rw [← Nat.pow_add, Nat.add_comm]
          have h3 : 2 ^ (bit + take) ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) (by omega)
          omega
        rw [Nat.div_eq_of_lt hlt_num]; simp [hhi]

/-- Bitwise helpers on `U64`. -/
theorem bitAt_and (x y : U64) (k : Nat) (_hk : k < 64) :
    bitAt (x &&& y).val k = (bitAt x.val k && bitAt y.val k) := by
  have h1 : ∀ u : U64, bitAt u.val k = u.val.testBit k := by
    intro u; unfold bitAt; rw [Nat.testBit, Nat.shiftRight_eq_div_pow]
    have : u.val / 2 ^ k % 2 < 2 := Nat.mod_lt _ (by decide)
    cases h : decide (u.val / 2 ^ k % 2 = 1) <;> simp_all
  rw [h1, h1, h1]
  change (U64.bv x &&& U64.bv y).toNat.testBit k = ((U64.bv x).toNat.testBit k && (U64.bv y).toNat.testBit k)
  rw [BitVec.toNat_and, Nat.testBit_and]

theorem bitAt_or (x y : U64) (k : Nat) (_hk : k < 64) :
    bitAt (x ||| y).val k = (bitAt x.val k || bitAt y.val k) := by
  have h1 : ∀ u : U64, bitAt u.val k = u.val.testBit k := by
    intro u; unfold bitAt; rw [Nat.testBit, Nat.shiftRight_eq_div_pow]
    have : u.val / 2 ^ k % 2 < 2 := Nat.mod_lt _ (by decide)
    cases h : decide (u.val / 2 ^ k % 2 = 1) <;> simp_all
  rw [h1, h1, h1]
  change (U64.bv x ||| U64.bv y).toNat.testBit k = ((U64.bv x).toNat.testBit k || (U64.bv y).toNat.testBit k)
  rw [BitVec.toNat_or, Nat.testBit_or]

theorem bitAt_not (x : U64) (k : Nat) (hk : k < 64) :
    bitAt (~~~ x).val k = !bitAt x.val k := by
  have hget : ∀ u : U64, (U64.bv u).getLsbD k = bitAt u.val k := by
    intro u
    rw [BitVec.getLsbD_eq_getElem (by omega), BitVec.getElem_eq_testBit_toNat, testBit_eq_bitAt]
    rfl
  rw [← hget, ← hget]
  change (~~~ U64.bv x).getLsbD k = !(U64.bv x).getLsbD k
  simp [hk]

theorem u64_eq_zero_iff_bits (x : U64) :
    x = 0#u64 ↔ ∀ k < 64, bitAt x.val k = false := by
  constructor
  · intro h; subst h; intro k _; simp [bitAt]
  · intro h
    apply (UScalar.eq_equiv x 0#u64).mpr
    change x.val = 0
    apply Nat.eq_of_testBit_eq
    intro k
    rw [Nat.zero_testBit, testBit_eq_bitAt]
    by_cases hk : k < 64
    · exact h k hk
    · unfold bitAt
      rw [Nat.div_eq_of_lt (Nat.lt_of_lt_of_le (u64_val_lt x) (Nat.pow_le_pow_right (by decide) (by omega)))]
      rfl

/-! ## `ring_test`, `ring_set`, `ring_clear` -/

theorem ring_test_refines (words : Slice U64) (ord : U64)
    (hpos : 0 < words.length) (hlen : words.length ≤ 510) :
    ring_test words ord = ok (sliceBit words ((ord.val / 64) % words.length) (ord.val % 64)) := by
  obtain ⟨q, w, hq, hw, hcnt, hwusz, hwlt, hb32, hblt⟩ := ord_index_math words ord hpos hlen
  obtain ⟨word, hidx, vidx⟩ := success (Slice.index_usize_spec words (UScalar.cast .Usize w) hwlt)
  obtain ⟨sh, hsh, bsh⟩ := success (U64.ShiftRight_spec word (UScalar.cast .U32 (ord &&& 63#u64)) hblt)
  have vsh : sh.val = word.val / 2 ^ (ord.val % 64) := by
    rw [bsh.1, hb32, Nat.shiftRight_eq_div_pow]
  have h1 : (sh &&& 1#u64).val = sh.val % 2 := by
    change (U64.bv sh &&& 1#64).toNat = (U64.bv sh).toNat % 2
    rw [BitVec.toNat_and]
    simp
  simp only [ring_test, lift, bind_ok, hq, hw, hidx, hsh]
  congr 1
  have hword : word.val = wordVal words ((ord.val / 64) % words.length) :=
    vidx ▸ wordVal_eq_getElem words hwlt hwusz
  unfold sliceBit bitAt
  rw [← hword, ← vsh, Bool.eq_iff_iff]
  simp only [bne_iff_ne, ne_eq, UScalar.eq_equiv, h1, show (0#u64).val = 0 from rfl, decide_eq_true_eq]
  have : sh.val % 2 < 2 := Nat.mod_lt _ (by decide)
  omega

theorem ring_test_in_set (words : Slice U64) (ord : U64) {lo hi : Nat}
    (hinv : RingInv words lo hi) (hlo : lo ≤ ord.val) (hhi : ord.val < hi) :
    ring_test words ord = ok (mem ord.val (sliceSet words lo hi)) := by
  rw [ring_test_refines words ord hinv.1 hinv.2.1, mem_sliceSet words lo hi ord.val hinv.1]
  simp [hlo, hhi]

theorem ring_set_spec (words : Slice U64) (ord : U64)
    (hpos : 0 < words.length) (hlen : words.length ≤ 510) :
    ∃ was_clear words1, ring_set words ord = ok (was_clear, words1) ∧
      words1.length = words.length ∧
      was_clear = !(sliceBit words ((ord.val / 64) % words.length) (ord.val % 64)) ∧
      ∀ w < words.length, ∀ b < 64,
        sliceBit words1 w b =
          if w = (ord.val / 64) % words.length ∧ b = ord.val % 64 then true
          else sliceBit words w b := by
  obtain ⟨q, w, hq, hw, hcnt, hwusz, hwlt, hb32, hblt⟩ := ord_index_math words ord hpos hlen
  obtain ⟨mask, hmask, vmask, hmbits⟩ := bit_mask_spec (UScalar.cast .U32 (ord &&& 63#u64)) hblt
  obtain ⟨word, hidx, vidx⟩ := success (Slice.index_usize_spec words (UScalar.cast .Usize w) hwlt)
  obtain ⟨words1, hupd, hlen1, hval1⟩ := slice_update_ok words (UScalar.cast .Usize w) (word ||| mask) hwlt
  have hword : word.val = wordVal words ((ord.val / 64) % words.length) :=
    vidx ▸ wordVal_eq_getElem words hwlt hwusz
  refine ⟨(word &&& mask) = 0#u64, words1, ?_, hlen1, ?_, ?_⟩
  · simp only [ring_set, lift, bind_ok, hq, hw, hmask, hidx, hupd]
  · rw [Bool.eq_iff_iff]
    simp only [decide_eq_true_eq, Bool.not_eq_true', u64_eq_zero_iff_bits]
    constructor
    · intro hall
      have h := hall (ord.val % 64) (Nat.mod_lt _ (by decide))
      rw [bitAt_and word mask _ (Nat.mod_lt _ (by decide)), hmbits _ (Nat.mod_lt _ (by decide)), hb32] at h
      simpa [sliceBit, hword] using h
    · intro hf k hk
      rw [bitAt_and word mask k hk, hmbits k hk, hb32]
      by_cases hkb : k = ord.val % 64
      · subst hkb; simp only [decide_true, Bool.and_true]; simpa [sliceBit, ← hword] using hf
      · simp [hkb]
  · intro wi hwi bi hbi
    unfold sliceBit
    rw [wordVal_of_set words words1 (UScalar.cast .Usize w).val (word ||| mask) hval1 wi hwi]
    by_cases hweq : (UScalar.cast .Usize w).val = wi
    · simp only [hweq, ↓reduceIte]
      rw [bitAt_or word mask bi hbi, hmbits bi hbi, hb32]
      have hw_eq : wi = (ord.val / 64) % words.length := by omega
      by_cases hbeq : bi = ord.val % 64
      · simp [hw_eq, hbeq]
      · simp [hw_eq, hbeq, hword]
    · simp only [hweq, ↓reduceIte]
      have hw_ne : wi ≠ (ord.val / 64) % words.length := by omega
      simp [hw_ne]

theorem ring_set_refines (words : Slice U64) (ord : U64) {lo hi : Nat}
    (hinv : RingInv words lo hi) (hlo : lo ≤ ord.val) (hhi : ord.val < hi) :
    ∃ was_clear words1, ring_set words ord = ok (was_clear, words1) ∧
      was_clear = !mem ord.val (sliceSet words lo hi) ∧
      RingInv words1 lo hi ∧
      sliceSet words1 lo hi = insertOrd ord.val (sliceSet words lo hi) := by
  obtain ⟨wc, w1, hrun, hlen1, hwc, hbits⟩ := ring_set_spec words ord hinv.1 hinv.2.1
  have hinv1 : RingInv w1 lo hi := by
    have := hinv.1; have := hinv.2.1; have := hinv.2.2.2.1
    refine ⟨by omega, by omega, hinv.2.2.1, by omega, fun wi hwi bi hbi hset => ?_⟩
    rw [hbits wi (by omega) bi hbi] at hset
    by_cases hc : wi = (ord.val / 64) % words.length ∧ bi = ord.val % 64
    · exact ⟨ord.val, hlo, hhi, by rw [hlen1]; exact hc.1.symm, hc.2.symm⟩
    · simp only [hc, ↓reduceIte] at hset
      obtain ⟨x, hx1, hx2, hxw, hxb⟩ := hinv.2.2.2.2 wi (by omega) bi hbi hset
      exact ⟨x, hx1, hx2, by rw [hlen1]; exact hxw, hxb⟩
  refine ⟨wc, w1, hrun, ?_, hinv1, ?_⟩
  · rw [hwc, mem_sliceSet words lo hi ord.val hinv.1]; simp [hlo, hhi]
  · apply sortedNodup_ext (sliceSet_sorted w1 lo hi) (insertOrd_sorted _ (sliceSet_sorted words lo hi))
    intro x
    rw [mem_sliceSet w1 lo hi x hinv1.1, mem_insertOrd, mem_sliceSet words lo hi x hinv.1]
    by_cases hxr : lo ≤ x ∧ x < hi
    · rw [hlen1, hbits ((x / 64) % words.length) (Nat.mod_lt _ hinv.1) (x % 64) (Nat.mod_lt _ (by decide))]
      by_cases hxe : x = ord.val
      · subst hxe; simp [hxr]
      · have hnot : ¬ ((x / 64) % words.length = (ord.val / 64) % words.length ∧ x % 64 = ord.val % 64) := by
          rintro ⟨hw, hb⟩
          exact hxe (no_alias_after_wrap hinv.1 hinv.2.2.2.1 hxr.1 hxr.2 hlo hhi hw hb)
        simp [hxr, hxe, hnot]
    · have hne : x ≠ ord.val := by intro heq; subst heq; exact hxr ⟨hlo, hhi⟩
      simp [hxr, hne]

theorem ring_clear_spec (words : Slice U64) (ord : U64)
    (hpos : 0 < words.length) (hlen : words.length ≤ 510) :
    ∃ was_set words1, ring_clear words ord = ok (was_set, words1) ∧
      words1.length = words.length ∧
      was_set = sliceBit words ((ord.val / 64) % words.length) (ord.val % 64) ∧
      ∀ w < words.length, ∀ b < 64,
        sliceBit words1 w b =
          if w = (ord.val / 64) % words.length ∧ b = ord.val % 64 then false
          else sliceBit words w b := by
  obtain ⟨q, w, hq, hw, hcnt, hwusz, hwlt, hb32, hblt⟩ := ord_index_math words ord hpos hlen
  obtain ⟨mask, hmask, vmask, hmbits⟩ := bit_mask_spec (UScalar.cast .U32 (ord &&& 63#u64)) hblt
  obtain ⟨word, hidx, vidx⟩ := success (Slice.index_usize_spec words (UScalar.cast .Usize w) hwlt)
  obtain ⟨words1, hupd, hlen1, hval1⟩ := slice_update_ok words (UScalar.cast .Usize w) (word &&& (~~~ mask)) hwlt
  have hword : word.val = wordVal words ((ord.val / 64) % words.length) :=
    vidx ▸ wordVal_eq_getElem words hwlt hwusz
  refine ⟨(word &&& mask) != 0#u64, words1, ?_, hlen1, ?_, ?_⟩
  · simp only [ring_clear, lift, bind_ok, hq, hw, hmask, hidx, hupd]
  · rw [Bool.eq_iff_iff]
    simp only [bne_iff_ne, ne_eq, u64_eq_zero_iff_bits, not_forall]
    constructor
    · rintro ⟨k, hk, hnz⟩
      rw [bitAt_and word mask k hk, hmbits k hk, hb32] at hnz
      by_cases hkb : k = ord.val % 64
      · subst hkb; simpa [sliceBit, hword] using hnz
      · simp [hkb] at hnz
    · intro ht
      refine ⟨ord.val % 64, Nat.mod_lt _ (by decide), ?_⟩
      rw [bitAt_and word mask _ (Nat.mod_lt _ (by decide)), hmbits _ (Nat.mod_lt _ (by decide)), hb32]
      simpa [sliceBit, hword] using ht
  · intro wi hwi bi hbi
    unfold sliceBit
    rw [wordVal_of_set words words1 (UScalar.cast .Usize w).val (word &&& (~~~ mask)) hval1 wi hwi]
    by_cases hweq : (UScalar.cast .Usize w).val = wi
    · simp only [hweq, ↓reduceIte]
      rw [bitAt_and word (~~~ mask) bi hbi, bitAt_not mask bi hbi, hmbits bi hbi, hb32]
      have hw_eq : wi = (ord.val / 64) % words.length := by omega
      by_cases hbeq : bi = ord.val % 64
      · simp [hw_eq, hbeq]
      · simp [hw_eq, hbeq, hword]
    · simp only [hweq, ↓reduceIte]
      have hw_ne : wi ≠ (ord.val / 64) % words.length := by omega
      simp [hw_ne]

theorem ring_clear_refines (words : Slice U64) (ord : U64) {lo hi : Nat}
    (hinv : RingInv words lo hi) (hlo : lo ≤ ord.val) (hhi : ord.val < hi) :
    ∃ was_set words1, ring_clear words ord = ok (was_set, words1) ∧
      was_set = mem ord.val (sliceSet words lo hi) ∧
      RingInv words1 lo hi ∧
      sliceSet words1 lo hi = eraseOrd ord.val (sliceSet words lo hi) := by
  obtain ⟨ws, w1, hrun, hlen1, hws, hbits⟩ := ring_clear_spec words ord hinv.1 hinv.2.1
  have hinv1 : RingInv w1 lo hi := by
    have := hinv.1; have := hinv.2.1; have := hinv.2.2.2.1
    refine ⟨by omega, by omega, hinv.2.2.1, by omega, fun wi hwi bi hbi hset => ?_⟩
    rw [hbits wi (by omega) bi hbi] at hset
    by_cases hc : wi = (ord.val / 64) % words.length ∧ bi = ord.val % 64
    · simp [hc] at hset
    · simp only [hc, ↓reduceIte] at hset
      obtain ⟨x, hx1, hx2, hxw, hxb⟩ := hinv.2.2.2.2 wi (by omega) bi hbi hset
      exact ⟨x, hx1, hx2, by rw [hlen1]; exact hxw, hxb⟩
  refine ⟨ws, w1, hrun, ?_, hinv1, ?_⟩
  · rw [hws, mem_sliceSet words lo hi ord.val hinv.1]; simp [hlo, hhi]
  · apply sortedNodup_ext (sliceSet_sorted w1 lo hi) (eraseOrd_sorted _ (sliceSet_sorted words lo hi))
    intro x
    rw [mem_sliceSet w1 lo hi x hinv1.1, mem_eraseOrd _ _ (sliceSet_sorted words lo hi),
      mem_sliceSet words lo hi x hinv.1]
    by_cases hxr : lo ≤ x ∧ x < hi
    · rw [hlen1, hbits ((x / 64) % words.length) (Nat.mod_lt _ hinv.1) (x % 64) (Nat.mod_lt _ (by decide))]
      by_cases hxe : x = ord.val
      · subst hxe; simp [hxr]
      · have hnot : ¬ ((x / 64) % words.length = (ord.val / 64) % words.length ∧ x % 64 = ord.val % 64) := by
          rintro ⟨hw, hb⟩
          exact hxe (no_alias_after_wrap hinv.1 hinv.2.2.2.1 hxr.1 hxr.2 hlo hhi hw hb)
        simp [hxr, hxe, hnot]
    · simp [hxr]

/-! ## `bitmap_popcount` and `bitmaps_disjoint` -/

private theorem foldl_popcount_add (xs : List U64) (init : Nat) :
    xs.foldl (fun acc w => acc + popcountNat 64 w.val) init =
      init + xs.foldl (fun acc w => acc + popcountNat 64 w.val) 0 := by
  induction xs generalizing init with
  | nil => simp
  | cons x rest ih =>
    simp only [List.foldl_cons, Nat.zero_add]
    rw [ih (init + popcountNat 64 x.val), ih (popcountNat 64 x.val)]
    omega

private theorem foldl_popcount_cons (x : U64) (xs : List U64) :
    (x :: xs).foldl (fun acc w => acc + popcountNat 64 w.val) 0 =
      popcountNat 64 x.val + xs.foldl (fun acc w => acc + popcountNat 64 w.val) 0 := by
  simp only [List.foldl_cons, Nat.zero_add]
  exact foldl_popcount_add xs (popcountNat 64 x.val)

theorem slicePopcount_le (words : Slice U64) :
    slicePopcount words ≤ words.length * 64 := by
  unfold slicePopcount Slice.length
  induction words.val with
  | nil => simp
  | cons x rest ih =>
    simp only [List.foldl_cons, Nat.zero_add, List.length_cons]
    rw [foldl_popcount_add]
    have := popcountNat_le 64 x.val
    omega

theorem bitmap_popcount_spec (words : Slice U64) (hlen : words.length ≤ 510) :
    ∃ n, bitmap_popcount words = ok n ∧ n.val = slicePopcount words := by
  have hloop : ∀ k (i : Usize) (tot : U32),
      words.length - i.val = k → i.val ≤ words.length →
      tot.val = (words.val.take i.val).foldl (fun acc w => acc + popcountNat 64 w.val) 0 →
      ∃ n, bitmap_popcount_loop words tot i = ok n ∧ n.val = slicePopcount words := by
    intro k
    induction k with
    | zero =>
      intro i tot hk hi htot
      have heq : i.val = words.length := by omega
      rw [bitmap_popcount_loop]
      have hnot : ¬ i < Slice.len words := by rw [UScalar.lt_equiv, Slice.len_val]; omega
      simp only [hnot, ↓reduceIte]
      refine ⟨tot, rfl, ?_⟩
      rw [htot, heq, show words.val.take words.length = words.val from List.take_of_length_le (Nat.le_refl _)]
      rfl
    | succ k ih =>
      intro i tot hk hi htot
      have hlt : i.val < words.length := by omega
      have hlt' : i < Slice.len words := by rw [UScalar.lt_equiv, Slice.len_val]; exact hlt
      rw [bitmap_popcount_loop]
      obtain ⟨w, hw, vw⟩ := success (Slice.index_usize_spec words i hlt)
      obtain ⟨pc, hpc, vpc⟩ := popcount64_refines w
      have htot_le : tot.val ≤ i.val * 64 := by
        rw [htot]
        have : ∀ (l : List U64), l.foldl (fun acc w => acc + popcountNat 64 w.val) 0 ≤ l.length * 64 := by
          intro l; induction l with
          | nil => simp
          | cons a rest ihl =>
            simp only [List.foldl_cons, Nat.zero_add, List.length_cons]
            rw [foldl_popcount_add]; have := popcountNat_le 64 a.val; omega
        have := this (words.val.take i.val)
        rw [List.length_take, Nat.min_eq_left hi] at this; exact this
      obtain ⟨tot1, htot1, vtot1⟩ := success (U32.add_spec (x := tot) (y := pc) (by
        rw [U32.max_eq, vpc]; have := popcountNat_le 64 w.val; omega))
      obtain ⟨i1, hi1, vi1⟩ := success (Usize.add_spec (x := i) (y := 1#usize) (by
        have := (Slice.len words).hBounds; rw [Slice.len_val] at this; scalar_tac))
      rw [show (1#usize).val = 1 from rfl] at vi1
      simp only [hlt', ↓reduceIte, hw, hpc, htot1, hi1, bind_ok]
      apply ih i1 tot1 (by omega) (by omega)
      have htake : ∀ (l : List U64) (n : Nat) (h : n < l.length),
          l.take (n + 1) = l.take n ++ [l[n]] := by
        intro l; induction l with
        | nil => intro _ h; simp at h
        | cons a rest iht =>
          intro n h; cases n with
          | zero => simp
          | succ n' =>
            simp only [List.take_succ_cons, List.getElem_cons_succ, List.cons_append]
            rw [iht n' (by simpa using h)]
      rw [vtot1, htot, vpc, vw, vi1, htake words.val i.val hlt, List.foldl_append]
      rfl
  exact hloop words.length 0#usize 0#u32 (by simp) (by simp) (by simp)

/-- Popcount of a single word is positive iff at least one bit `< 64` is set. -/
theorem popcountNat_eq_zero_iff (k n : Nat) :
    popcountNat k n = 0 ↔ ∀ b < k, bitAt n b = false := by
  induction k with
  | zero => simp [popcountNat]
  | succ k ih =>
    unfold popcountNat
    by_cases h : bitAt n k = true
    · simp only [h, ↓reduceIte]
      constructor
      · intro heq; omega
      · intro hall; have := hall k (Nat.lt_succ_self k); simp [h] at this
    · have hf : bitAt n k = false := Bool.eq_false_iff.mpr h
      simp only [hf, Bool.false_eq_true, ↓reduceIte, Nat.add_zero, ih]
      constructor
      · intro hall b hb
        by_cases hbk : b = k
        · subst hbk; exact hf
        · exact hall b (by omega)
      · intro hall b hb; exact hall b (Nat.lt_succ_of_lt hb)

/-- Flipping one set bit `b < 64` of `x` from 1 to 0 reduces `popcountNat 64` by 1. -/
theorem popcountNat_clear_bit {x y : U64} {b : Nat} (hb : b < 64)
    (h1 : bitAt x.val b = true)
    (hdiff : ∀ k < 64, bitAt y.val k = if k = b then false else bitAt x.val k) :
    popcountNat 64 x.val = popcountNat 64 y.val + 1 := by
  have haux : ∀ m ≤ 64,
      popcountNat m x.val = popcountNat m y.val + if b < m then 1 else 0 := by
    intro m
    induction m with
    | zero => intro _; simp [popcountNat]
    | succ m ih =>
      intro hm
      unfold popcountNat
      rw [ih (by omega), hdiff m (by omega)]
      by_cases hmb : m = b
      · subst hmb; simp [h1]
      · have : (b < m + 1) ↔ (b < m) := by omega
        simp [hmb, this]; omega
  simpa [hb] using haux 64 (Nat.le_refl 64)

/-- Under `RingInv words lo hi`, `slicePopcount words` equals the exact cardinality
`(sliceSet words lo hi).length`. -/
theorem slicePopcount_eq_card (words : Slice U64) (lo hi : Nat) (hinv : RingInv words lo hi) :
    slicePopcount words = (sliceSet words lo hi).length := by
  -- Strong induction on `n = slicePopcount words`.
  have hgen : ∀ n (ws : Slice U64), RingInv ws lo hi → slicePopcount ws = n →
      (sliceSet ws lo hi).length = n := by
    intro n
    induction n with
    | zero =>
      intro ws hwi hpc
      -- Every word has popcount 0 -> every bit is false -> sliceSet is [].
      have hall0 : ∀ w < ws.length, ∀ b < 64, sliceBit ws w b = false := by
        intro w hw b hb
        have hsum0 : ∀ (l : List U64), l.foldl (fun acc x => acc + popcountNat 64 x.val) 0 = 0 →
            ∀ x ∈ l, popcountNat 64 x.val = 0 := by
          intro l hl
          induction l with
          | nil => intro x hx; simp at hx
          | cons a rest ihl =>
            simp only [List.foldl_cons, Nat.zero_add] at hl
            rw [foldl_popcount_add] at hl
            intro x hx
            rcases List.mem_cons.mp hx with rfl | hmem
            · omega
            · exact ihl (by omega) x hmem
        have hmem : ws.val[w] ∈ ws.val := List.getElem_mem hw
        have hp0 := hsum0 ws.val hpc ws.val[w] hmem
        have hbf := (popcountNat_eq_zero_iff 64 ws.val[w].val).mp hp0 b hb
        simpa [sliceBit, wordVal, List.getElem?_eq_getElem hw] using hbf
      have hempty : sliceSet ws lo hi = [] := by
        apply sortedNodup_ext (sliceSet_sorted ws lo hi) rfl
        intro x
        rw [mem_sliceSet ws lo hi x hwi.1]
        have := hall0 ((x / 64) % ws.length) (Nat.mod_lt _ hwi.1) (x % 64) (Nat.mod_lt _ (by decide))
        simp [this, mem]
      rw [hempty]; rfl
    | succ n ih =>
      intro ws hwi hpc
      -- Since slicePopcount > 0, some word w < ws.length has some set bit b < 64.
      have hex_word : ∃ w < ws.length, ∃ b < 64, sliceBit ws w b = true := by
        by_contra hnone
        push Not at hnone
        have hall0 : ∀ x ∈ ws.val, popcountNat 64 x.val = 0 := by
          intro x hx
          obtain ⟨w, hw, rfl⟩ := List.mem_iff_getElem.mp hx
          rw [popcountNat_eq_zero_iff]
          intro b hb
          have := hnone w hw b hb
          cases hbit : sliceBit ws w b
          · simpa [sliceBit, wordVal, List.getElem?_eq_getElem hw] using hbit
          · exact absurd hbit this
        have hsum0 : ∀ (l : List U64), (∀ x ∈ l, popcountNat 64 x.val = 0) →
            l.foldl (fun acc x => acc + popcountNat 64 x.val) 0 = 0 := by
          intro l hl
          induction l with
          | nil => rfl
          | cons a rest ihl =>
            simp only [List.foldl_cons, Nat.zero_add]
            rw [foldl_popcount_add, hl a List.mem_cons_self,
              ihl (fun y hy => hl y (List.mem_cons_of_mem _ hy))]
        have := hsum0 ws.val hall0
        unfold slicePopcount at hpc
        omega
      obtain ⟨w, hw, b, hb, hbit⟩ := hex_word
      obtain ⟨ord, hlo, hhi, hwo, hbo⟩ := hwi.2.2.2.2 w hw b hb hbit
      have hfit : ∃ ord64 : U64, ord64.val = ((ord / 64) % ws.length) * 64 + ord % 64 := by
        refine ⟨UScalar.ofNatCore (((ord / 64) % ws.length) * 64 + ord % 64) (by
          have : (ord / 64) % ws.length < 510 := Nat.lt_of_lt_of_le (Nat.mod_lt _ hwi.1) hwi.2.1
          have : ord % 64 < 64 := Nat.mod_lt _ (by decide)
          simp only [UScalarTy.U64_numBits_eq]; omega), rfl⟩
      obtain ⟨ord64, hord64⟩ := hfit
      have hdiv64 : (ord64.val / 64) % ws.length = w := by
        rw [hord64, Nat.mul_comm _ 64, Nat.mul_add_div (by decide),
          Nat.div_eq_of_lt (Nat.mod_lt _ (by decide)), Nat.add_zero, Nat.mod_mod, hwo]
      have hmod64 : ord64.val % 64 = b := by
        rw [hord64, Nat.mul_comm _ 64, Nat.mul_add_mod, Nat.mod_mod, hbo]
      obtain ⟨_, ws1, _, hlen1, _, hbits1⟩ := ring_clear_spec ws ord64 hwi.1 hwi.2.1
      rw [hdiv64, hmod64] at hbits1
      have hwi1 : RingInv ws1 lo hi := by
        have := hwi.1; have := hwi.2.1; have := hwi.2.2.2.1
        refine ⟨by omega, by omega, hwi.2.2.1, by omega, fun wi hwi' bi hbi hset => ?_⟩
        rw [hbits1 wi (by omega) bi hbi] at hset
        by_cases hc : wi = w ∧ bi = b
        · simp [hc] at hset
        · simp only [hc, ↓reduceIte] at hset
          obtain ⟨x, hx1, hx2, hxw, hxb⟩ := hwi.2.2.2.2 wi (by omega) bi hbi hset
          exact ⟨x, hx1, hx2, by rw [hlen1]; exact hxw, hxb⟩
      have hset1 : sliceSet ws1 lo hi = eraseOrd ord (sliceSet ws lo hi) := by
        apply sortedNodup_ext (sliceSet_sorted ws1 lo hi) (eraseOrd_sorted _ (sliceSet_sorted ws lo hi))
        intro x
        rw [mem_sliceSet ws1 lo hi x hwi1.1, mem_eraseOrd _ _ (sliceSet_sorted ws lo hi),
          mem_sliceSet ws lo hi x hwi.1]
        by_cases hxr : lo ≤ x ∧ x < hi
        · rw [hlen1, hbits1 ((x / 64) % ws.length) (Nat.mod_lt _ hwi.1) (x % 64) (Nat.mod_lt _ (by decide))]
          by_cases hxe : x = ord
          · subst hxe; simp [hxr, hwo, hbo]
          · have hnot : ¬ ((x / 64) % ws.length = w ∧ x % 64 = b) := by
              rintro ⟨hxw, hxb⟩
              exact hxe (no_alias_after_wrap hwi.1 hwi.2.2.2.1 hxr.1 hxr.2 hlo hhi
                (hxw.trans hwo.symm) (hxb.trans hbo.symm))
            simp [hxr, hxe, hnot]
        · simp [hxr]
      have hpc1 : slicePopcount ws1 = n := by
        -- Compare word-by-word: ws1 agrees with ws on all indices ≠ w, and at w popcount dropped by 1.
        have hword_pc : ∀ i (hi : i < ws.length),
            popcountNat 64 (ws.val[i]'hi).val =
              popcountNat 64 (ws1.val[i]'(by change i < ws1.length; omega)).val +
                if i = w then 1 else 0 := by
          intro i hi
          by_cases hiw : i = w
          · subst hiw
            simp only [↓reduceIte]
            apply popcountNat_clear_bit hb
            · simpa [sliceBit, wordVal, List.getElem?_eq_getElem hw] using hbit
            · intro k hk
              have := hbits1 i hw k hk
              simpa [sliceBit, wordVal, List.getElem?_eq_getElem hw,
                List.getElem?_eq_getElem (show i < ws1.val.length by change i < ws1.length; omega)] using this
          · simp only [hiw, ↓reduceIte, Nat.add_zero]
            apply popcountNat_ext
            intro k hk
            have := hbits1 i hi k hk
            simp only [hiw, false_and, ↓reduceIte] at this
            simpa [sliceBit, wordVal, List.getElem?_eq_getElem hi,
              List.getElem?_eq_getElem (show i < ws1.val.length by change i < ws1.length; omega)] using this.symm
        have hsum_diff : ∀ (l1 l2 : List U64) (idx : Nat),
            (hlen : l1.length = l2.length) → idx < l1.length →
            (∀ j (hj : j < l1.length),
              popcountNat 64 l1[j].val = popcountNat 64 (l2[j]'(by rw [← hlen]; exact hj)).val + if j = idx then 1 else 0) →
            l1.foldl (fun acc x => acc + popcountNat 64 x.val) 0 =
              l2.foldl (fun acc x => acc + popcountNat 64 x.val) 0 + 1 := by
          intro l1
          induction l1 with
          | nil => intro _ _ _ h; simp at h
          | cons a rest ihs =>
            intro l2 idx hlen hidx hstep
            cases l2 with
            | nil => simp at hlen
            | cons b bs =>
              rw [foldl_popcount_cons a rest, foldl_popcount_cons b bs]
              cases idx with
              | zero =>
                have h0 := hstep 0 (by simp)
                simp only [List.getElem_cons_zero, ↓reduceIte] at h0
                have hrest : rest.foldl (fun acc x => acc + popcountNat 64 x.val) 0 =
                    bs.foldl (fun acc x => acc + popcountNat 64 x.val) 0 := by
                  have htail : ∀ (u v : List U64), (hv : u.length = v.length) →
                      (∀ j (hj : j < u.length), popcountNat 64 u[j].val = popcountNat 64 (v[j]'(by rw [← hv]; exact hj)).val) →
                      u.foldl (fun acc x => acc + popcountNat 64 x.val) 0 =
                        v.foldl (fun acc x => acc + popcountNat 64 x.val) 0 := by
                    intro u; induction u with
                    | nil => intro v hv _; cases v with | nil => rfl | cons _ _ => simp at hv
                    | cons x xs ihu =>
                      intro v hv hpt; cases v with
                      | nil => simp at hv
                      | cons y ys =>
                        have h0' := hpt 0 (by simp)
                        simp only [List.getElem_cons_zero] at h0'
                        rw [foldl_popcount_cons x xs, foldl_popcount_cons y ys, h0',
                          ihu ys (by simpa using hv) (fun j hj => by
                            have := hpt (j + 1) (by simpa using hj)
                            simpa only [List.getElem_cons_succ] using this)]
                  exact htail rest bs (by simpa using hlen) (fun j hj => by
                    have := hstep (j + 1) (by simpa using hj)
                    simpa only [List.getElem_cons_succ, Nat.add_one_ne_zero, ↓reduceIte, Nat.add_zero] using this)
                omega
              | succ idx' =>
                have h0 := hstep 0 (by simp)
                simp only [List.getElem_cons_zero, Nat.zero_ne_add_one, ↓reduceIte, Nat.add_zero] at h0
                have hrec := ihs bs idx' (by simpa using hlen) (by simpa using hidx) (fun j hj => by
                  have := hstep (j + 1) (by simpa using hj)
                  simpa only [List.getElem_cons_succ, Nat.add_right_cancel_iff] using this)
                omega
        have htot := hsum_diff ws.val ws1.val w hlen1.symm hw hword_pc
        unfold slicePopcount at hpc ⊢
        omega
      have hlen_erase : ∀ (x : Nat) (s : List Nat), isSortedNodup s = true → mem x s = true →
          (eraseOrd x s).length + 1 = s.length := by
        intro x s
        induction s with
        | nil => intro _ hm; simp [mem] at hm
        | cons a rest ihr =>
          intro hs hm
          have ha := sortedNodup_lt_all hs
          have hrest := sortedNodup_tail hs
          unfold eraseOrd
          split
          · rename_i hlt
            have hx := (mem_iff_in x (a :: rest)).mp hm
            rcases List.mem_cons.mp hx with rfl | hxr
            · omega
            · have := ha x hxr; omega
          · split
            · simp
            · rename_i hge hne
              have hx := (mem_iff_in x (a :: rest)).mp hm
              have hxr : x ∈ rest := by
                rcases List.mem_cons.mp hx with rfl | hxr
                · exact absurd rfl hne
                · exact hxr
              have := ihr hrest ((mem_iff_in x rest).mpr hxr)
              simp [this]
      have hmem_ord : mem ord (sliceSet ws lo hi) = true := by
        rw [mem_sliceSet ws lo hi ord hwi.1, hwo, hbo]; simp [hlo, hhi, hbit]
      have hih := ih ws1 hwi1 hpc1
      have he := hlen_erase ord (sliceSet ws lo hi) (sliceSet_sorted ws lo hi) hmem_ord
      rw [← hset1, hih] at he
      exact he.symm
  exact (hgen (slicePopcount words) words hinv rfl).symm

theorem bitmap_popcount_refines (words : Slice U64) {lo hi : Nat} (hinv : RingInv words lo hi) :
    ∃ n, bitmap_popcount words = ok n ∧ n.val = (sliceSet words lo hi).length := by
  obtain ⟨n, hn, vn⟩ := bitmap_popcount_spec words hinv.2.1
  exact ⟨n, hn, vn.trans (slicePopcount_eq_card words lo hi hinv)⟩

theorem bitmaps_disjoint_refines (a b : Slice U64) :
    ∃ ok_, bitmaps_disjoint a b = ok ok_ ∧ (ok_ = true ↔ SliceDisjoint a b) := by
  unfold bitmaps_disjoint
  by_cases hlen : a.length = b.length
  · have hne : (Slice.len a != Slice.len b) = false := by
      simp [UScalar.eq_equiv, hlen]
    simp only [hne, Bool.false_eq_true, ↓reduceIte]
    have hloop : ∀ k (i : Usize), a.length - i.val = k → i.val ≤ a.length →
        ∃ ok_, bitmaps_disjoint_loop a b i = ok ok_ ∧
          (ok_ = true ↔ ∀ w, i.val ≤ w → w < a.length → ∀ j < 64, !(sliceBit a w j && sliceBit b w j) = true) := by
      intro k
      induction k with
      | zero =>
        intro i hk hi
        rw [bitmaps_disjoint_loop]
        have hnot : ¬ i < Slice.len a := by rw [UScalar.lt_equiv, Slice.len_val]; omega
        simp only [hnot, ↓reduceIte]
        exact ⟨true, rfl, ⟨fun _ w hw1 hw2 => by omega, fun _ => rfl⟩⟩
      | succ k ih =>
        intro i hk hi
        have hlt : i.val < a.length := by omega
        have hlt' : i < Slice.len a := by rw [UScalar.lt_equiv, Slice.len_val]; exact hlt
        rw [bitmaps_disjoint_loop]
        obtain ⟨wa, hwa, vwa⟩ := success (Slice.index_usize_spec a i hlt)
        obtain ⟨wb, hwb, vwb⟩ := success (Slice.index_usize_spec b i (by omega))
        simp only [hlt', ↓reduceIte, hwa, hwb, lift, bind_ok]
        have hwa_val : wa.val = wordVal a i.val := vwa ▸ wordVal_eq_getElem a hlt rfl
        have hwb_val : wb.val = wordVal b i.val := vwb ▸ wordVal_eq_getElem b (by omega) rfl
        by_cases hnz : (wa &&& wb) != 0#u64
        · simp only [hnz, ↓reduceIte]
          refine ⟨false, rfl, ⟨fun h => (by cases h), fun hall => ?_⟩⟩
          exfalso
          have hz : wa &&& wb = 0#u64 := (u64_eq_zero_iff_bits _).mpr fun j hj => by
            rw [bitAt_and wa wb j hj]
            have h := hall i.val (Nat.le_refl _) hlt j hj
            unfold sliceBit at h; rw [hwa_val, hwb_val]
            cases h1 : bitAt (wordVal a i.val) j <;> cases h2 : bitAt (wordVal b i.val) j <;> simp [h1, h2] at h ⊢
          rw [hz] at hnz; simp at hnz
        · have hz : wa &&& wb = 0#u64 := u64_eq_zero_of_not_bne hnz
          have hi_ok : ∀ j < 64, !(sliceBit a i.val j && sliceBit b i.val j) = true := by
            intro j hj
            have h0 := (u64_eq_zero_iff_bits _).mp hz j hj
            rw [bitAt_and wa wb j hj, hwa_val, hwb_val] at h0
            unfold sliceBit
            cases h1 : bitAt (wordVal a i.val) j <;> cases h2 : bitAt (wordVal b i.val) j <;> simp [h1, h2] at h0 ⊢
          obtain ⟨i1, hi1, vi1⟩ := success (Usize.add_spec (x := i) (y := 1#usize) (by
            have := (Slice.len a).hBounds; rw [Slice.len_val] at this; scalar_tac))
          rw [show (1#usize).val = 1 from rfl] at vi1
          simp only [hnz, Bool.false_eq_true, ↓reduceIte, hi1, bind_ok]
          obtain ⟨ok_, hok, hiff⟩ := ih i1 (by omega) (by omega)
          refine ⟨ok_, hok, hiff.trans ⟨fun h w hw1 hw2 j hj => ?_, fun h w hw1 hw2 j hj => h w (by omega) hw2 j hj⟩⟩
          by_cases hwi : w = i.val
          · subst hwi; exact hi_ok j hj
          · exact h w (by omega) hw2 j hj
    obtain ⟨ok_, hok, hiff⟩ := hloop a.length 0#usize (by simp) (by simp)
    refine ⟨ok_, hok, hiff.trans ⟨fun h => ⟨hlen, fun w hw => h w (by simp) hw⟩, fun h w _ hw => h.2 w hw⟩⟩
  · have hne : (Slice.len a != Slice.len b) = true := by
      simp [bne_iff_ne, hlen]
    refine ⟨false, by simp [hne], ⟨fun h => (by cases h), fun h => absurd h.1 hlen⟩⟩

/-! ## `ring_zero_outside` -/

theorem ring_zero_outside_refines (words : Slice U64) (lo hi : U64)
    (hlen : words.length ≤ 510) (hfit : lo.val + words.length * 64 ≤ U64.max) :
    ∃ ok_, ring_zero_outside words lo hi = ok ok_ ∧ (ok_ = true ↔ RingInv words lo.val hi.val) := by
  unfold ring_zero_outside
  by_cases hempty : words.length = 0
  · have hb : core.slice.Slice.is_empty words = ok true := by
      simp [core.slice.Slice.is_empty, hempty]
    simp only [hb, bind_ok, ↓reduceIte]
    exact ⟨false, rfl, ⟨fun h => (by cases h), fun h => by have := h.1; omega⟩⟩
  · have hpos : 0 < words.length := by omega
    have hb : core.slice.Slice.is_empty words = ok false := by
      simp [core.slice.Slice.is_empty, hempty]
    have hcnt : (UScalar.cast .U64 (Slice.len words)).val = words.length := by
      rw [UScalar.cast_val_eq, Slice.len_val, UScalarTy.U64_numBits_eq]
      exact Nat.mod_eq_of_lt (by omega)
    obtain ⟨tbits, htbits, vtbits⟩ := success (U64.mul_spec
      (x := UScalar.cast .U64 (Slice.len words)) (y := 64#u64) (by
        rw [hcnt, U64.max_eq, show (64#u64).val = 64 from rfl]; omega))
    rw [hcnt, show (64#u64).val = 64 from rfl] at vtbits
    simp only [hb, bind_ok, Bool.false_eq_true, ↓reduceIte, lift, htbits, UScalar.lt_equiv]
    by_cases hlt : hi.val < lo.val
    · simp only [hlt, ↓reduceIte]
      exact ⟨false, rfl, ⟨fun h => (by cases h), fun h => by have := h.2.2.1; omega⟩⟩
    · simp only [hlt, ↓reduceIte]
      obtain ⟨span, hspan, vspan, _⟩ := success (U64.sub_spec (x := hi) (y := lo) (by omega))
      simp only [hspan, bind_ok, vtbits, vspan]
      by_cases hgt : words.length * 64 < hi.val - lo.val
      · simp only [hgt, ↓reduceIte]
        exact ⟨false, rfl, ⟨fun h => (by cases h), fun h => by have := h.2.2.2.1; omega⟩⟩
      · simp only [hgt, ↓reduceIte]
        obtain ⟨outb, houtb, voutb, _⟩ := success (U64.sub_spec (x := tbits) (y := span) (by omega))
        rw [vtbits, vspan] at voutb
        simp only [houtb, bind_ok, UScalar.eq_equiv, voutb, show (0#u64).val = 0 from rfl]
        by_cases hout0 : words.length * 64 - (hi.val - lo.val) = 0
        · simp only [hout0, ↓reduceIte]
          refine ⟨true, rfl, ⟨fun _ => ?_, fun _ => rfl⟩⟩
          refine ⟨hpos, hlen, by omega, by omega, fun w hw b hb _ => ?_⟩
          -- When active span covers all `words.length * 64` slots, every `(w, b)` lies in `[lo, hi)`!
          set q0 := lo.val / 64
          set off := (w + words.length - q0 % words.length) % words.length
          set cand := (q0 + off) * 64 + b
          have hord : ∃ ord, lo.val ≤ ord ∧ ord < hi.val ∧ (ord / 64) % words.length = w ∧ ord % 64 = b := by
            by_cases hge : lo.val ≤ cand
            · refine ⟨cand, hge, ?_, ?_, ?_⟩
              · have : off < words.length := Nat.mod_lt _ hpos
                have := Nat.div_add_mod lo.val 64
                omega
              · dsimp only [cand]
                rw [Nat.mul_comm _ 64, Nat.mul_add_div (by decide), Nat.div_eq_of_lt hb, Nat.add_zero]
                exact mod_shift_cancel q0 w words.length hw
              · dsimp only [cand]
                rw [Nat.mul_comm _ 64, Nat.mul_add_mod, Nat.mod_eq_of_lt hb]
            · -- cand < lo.val means off = 0 and b < lo.val % 64; add words.length * 64!
              refine ⟨cand + words.length * 64, ?_, ?_, ?_, ?_⟩
              · have hoff0 : off = 0 := by
                  by_contra hnz
                  have : (q0 + off) * 64 ≥ (q0 + 1) * 64 := Nat.mul_le_mul_right 64 (by omega)
                  have := Nat.div_add_mod lo.val 64
                  have := Nat.mod_lt lo.val (by decide : 0 < 64)
                  omega
                omega
              · have hoff0 : off = 0 := by
                  by_contra hnz
                  have : (q0 + off) * 64 ≥ (q0 + 1) * 64 := Nat.mul_le_mul_right 64 (by omega)
                  have := Nat.div_add_mod lo.val 64
                  have := Nat.mod_lt lo.val (by decide : 0 < 64)
                  omega
                have : cand < lo.val := by omega
                omega
              · have : (cand + words.length * 64) / 64 = q0 + off + words.length := by
                  have h1 : cand + words.length * 64 = 64 * (q0 + off + words.length) + b := by ring
                  rw [h1, Nat.mul_add_div (by decide), Nat.div_eq_of_lt hb, Nat.add_zero]
                rw [this, Nat.add_mod_right]
                exact mod_shift_cancel q0 w words.length hw
              · have h1 : cand + words.length * 64 = 64 * (q0 + off + words.length) + b := by ring
                rw [h1, Nat.mul_add_mod, Nat.mod_eq_of_lt hb]
          exact hord
        · simp only [hout0, ↓reduceIte]
          obtain ⟨endU, hendU, vendU⟩ := success (U64.add_spec (x := hi) (y := outb) (by omega))
          rw [voutb] at vendU
          simp only [hendU, bind_ok]
          -- Loop checks every ordinal in `[cur, endU)` has bit 0!
          have hloop : ∀ k (cur : U64), endU.val - cur.val = k → cur.val ≤ endU.val →
              ∃ ok_, ring_zero_outside_loop words (UScalar.cast .U64 (Slice.len words)) cur endU = ok ok_ ∧
                (ok_ = true ↔ ∀ ord, cur.val ≤ ord → ord < endU.val →
                  sliceBit words ((ord / 64) % words.length) (ord % 64) = false) := by
            intro k
            refine Nat.strongRecOn k fun k ih cur hk hle => ?_
            by_cases hk0 : k = 0
            · rw [ring_zero_outside_loop]
              have hnot : ¬ cur < endU := by rw [UScalar.lt_equiv]; omega
              simp only [hnot, ↓reduceIte]
              exact ⟨true, rfl, ⟨fun _ ord h1 h2 => by omega, fun _ => rfl⟩⟩
            · have hltc : cur.val < endU.val := by omega
              have hltc' : cur < endU := by rw [UScalar.lt_equiv]; exact hltc
              rw [ring_zero_outside_loop]
              obtain ⟨q, w, hq, hw, _, hwusz, hwlt, hb32, hblt⟩ := ord_index_math words cur hpos hlen
              obtain ⟨rem, hrem, vrem, _⟩ := success (U64.sub_spec (x := endU) (y := cur) (by omega))
              have hbit64 : (UScalar.cast .U64 (UScalar.cast .U32 (cur &&& 63#u64))).val = cur.val % 64 := by
                rw [UScalar.cast_val_eq, hb32, UScalarTy.U64_numBits_eq]
                exact Nat.mod_eq_of_lt (by omega)
              obtain ⟨inw, hinw, vinw, _⟩ := success (U64.sub_spec
                (x := 64#u64) (y := UScalar.cast .U64 (UScalar.cast .U32 (cur &&& 63#u64))) (by
                  rw [hbit64]; change cur.val % 64 ≤ 64; omega))
              rw [hbit64, show (64#u64).val = 64 from rfl] at vinw
              set takeU := if inw < rem then inw else rem
              have vtake : takeU.val = min (64 - cur.val % 64) (endU.val - cur.val) := by
                dsimp only [takeU]; split
                · rename_i h; rw [UScalar.lt_equiv, vinw, vrem] at h; rw [vinw, Nat.min_eq_left (Nat.le_of_lt h)]
                · rename_i h; rw [UScalar.lt_equiv, vinw, vrem] at h; rw [vrem, Nat.min_eq_right (by omega)]
              obtain ⟨mask, hmask, hmbits⟩ := range_mask_spec (cur.val % 64) takeU.val
                (Nat.mod_lt _ (by decide)) (by rw [vtake]; omega) (by rw [vtake]; omega)
                (UScalar.cast .U32 (cur &&& 63#u64)) takeU hb32 rfl
              obtain ⟨word, hidx, vidx⟩ := success (Slice.index_usize_spec words (UScalar.cast .Usize w) hwlt)
              have hword : word.val = wordVal words ((cur.val / 64) % words.length) :=
                vidx ▸ wordVal_eq_getElem words hwlt hwusz
              have htake_ite : (if inw < rem then ok inw else ok rem) = ok takeU := by
                dsimp only [takeU]; split <;> rfl
              simp only [hltc', ↓reduceIte, lift, hrem, hinw, htake_ite, hmask, hq, hw, hidx, bind_ok]
              by_cases hnz : (word &&& mask) != 0#u64
              · simp only [hnz, ↓reduceIte]
                refine ⟨false, rfl, ⟨fun h => (by cases h), fun hall => ?_⟩⟩
                exfalso
                have hz : word &&& mask = 0#u64 := (u64_eq_zero_iff_bits _).mpr fun b hb => by
                  rw [bitAt_and word mask b hb, hmbits b hb]
                  by_cases hbr : cur.val % 64 ≤ b ∧ b < cur.val % 64 + takeU.val
                  · set ord := cur.val + (b - cur.val % 64)
                    have h1 : cur.val ≤ ord := by omega
                    have h2 : ord < endU.val := by rw [vtake] at hbr; omega
                    have hdiv : ord / 64 = cur.val / 64 := by omega
                    have hmod : ord % 64 = b := by omega
                    have hf := hall ord h1 h2
                    rw [hdiv, hmod, sliceBit, ← hword] at hf
                    simp [hbr, hf]
                  · simp [hbr]
                rw [hz] at hnz; simp at hnz
              · have hz : word &&& mask = 0#u64 := u64_eq_zero_of_not_bne hnz
                obtain ⟨cur1, hcur1, vcur1⟩ := success (U64.add_spec (x := cur) (y := takeU) (by
                  have := u64_val_lt endU; rw [U64.max_eq, vtake]; omega))
                simp only [hnz, Bool.false_eq_true, ↓reduceIte, hcur1, bind_ok]
                have hlt_k : endU.val - cur1.val < k := by rw [vcur1, vtake]; omega
                obtain ⟨ok_, hok, hiff⟩ := ih (endU.val - cur1.val) hlt_k cur1 rfl (by rw [vcur1, vtake]; omega)
                refine ⟨ok_, hok, hiff.trans ⟨fun hrest ord h1 h2 => ?_, fun hall ord h1 h2 => hall ord (by rw [vcur1] at h1; omega) h2⟩⟩
                by_cases hlt1 : ord < cur1.val
                · have hdiv : ord / 64 = cur.val / 64 := by rw [vcur1, vtake] at hlt1; omega
                  have hbr : cur.val % 64 ≤ ord % 64 ∧ ord % 64 < cur.val % 64 + takeU.val := by
                    rw [vcur1, vtake] at hlt1; omega
                  have h0 := (u64_eq_zero_iff_bits _).mp hz (ord % 64) (Nat.mod_lt _ (by decide))
                  rw [bitAt_and word mask _ (Nat.mod_lt _ (by decide)),
                    hmbits _ (Nat.mod_lt _ (by decide))] at h0
                  simp only [hbr, and_self, decide_true, Bool.and_true] at h0
                  rw [hdiv, sliceBit, ← hword]; exact h0
                · exact hrest ord (by omega) h2
          obtain ⟨ok_, hok, hiff⟩ := hloop (endU.val - hi.val) hi rfl (by omega)
          refine ⟨ok_, hok, hiff.trans ⟨?_, ?_⟩⟩
          · intro hall
            refine ⟨hpos, hlen, by omega, by omega, fun w hw b hb hset => ?_⟩
            set q0 := lo.val / 64
            set off := (w + words.length - q0 % words.length) % words.length
            set cand := (q0 + off) * 64 + b
            have hex_full : ∃ ord, lo.val ≤ ord ∧ ord < endU.val ∧
                (ord / 64) % words.length = w ∧ ord % 64 = b := by
              by_cases hge : lo.val ≤ cand
              · refine ⟨cand, hge, ?_, ?_, ?_⟩
                · have : off < words.length := Nat.mod_lt _ hpos
                  have := Nat.div_add_mod lo.val 64
                  omega
                · dsimp only [cand]
                  rw [Nat.mul_comm _ 64, Nat.mul_add_div (by decide), Nat.div_eq_of_lt hb, Nat.add_zero]
                  exact mod_shift_cancel q0 w words.length hw
                · dsimp only [cand]
                  rw [Nat.mul_comm _ 64, Nat.mul_add_mod, Nat.mod_eq_of_lt hb]
              · have hoff0 : off = 0 := by
                  by_contra hnz
                  have : (q0 + off) * 64 ≥ (q0 + 1) * 64 := Nat.mul_le_mul_right 64 (by omega)
                  have := Nat.div_add_mod lo.val 64
                  have := Nat.mod_lt lo.val (by decide : 0 < 64)
                  omega
                refine ⟨cand + words.length * 64, by omega, by omega, ?_, ?_⟩
                · have h1 : cand + words.length * 64 = 64 * (q0 + off + words.length) + b := by ring
                  rw [h1, Nat.mul_add_div (by decide), Nat.div_eq_of_lt hb, Nat.add_zero, Nat.add_mod_right]
                  exact mod_shift_cancel q0 w words.length hw
                · have h1 : cand + words.length * 64 = 64 * (q0 + off + words.length) + b := by ring
                  rw [h1, Nat.mul_add_mod, Nat.mod_eq_of_lt hb]
            obtain ⟨ord, h1, h2, hwo, hbo⟩ := hex_full
            by_cases hlt_hi : ord < hi.val
            · exact ⟨ord, h1, hlt_hi, hwo, hbo⟩
            · have hf := hall ord (by omega) h2
              rw [hwo, hbo, hset] at hf; simp at hf
          · intro hinv ord h1 h2
            cases hs : sliceBit words ((ord / 64) % words.length) (ord % 64)
            · rfl
            · obtain ⟨x, hx1, hx2, hxw, hxb⟩ := hinv.2.2.2.2 _ (Nat.mod_lt _ hpos) _ (Nat.mod_lt _ (by decide)) hs
              have heq := no_alias_after_wrap hpos (by omega : endU.val - lo.val ≤ words.length * 64)
                hx1 (by omega) (by omega) h2 hxw hxb
              omega

/-! ## `ring_extract_sack` -/

theorem ring_extract_sack_refines (words : Slice U64) (sackBase limit : U64) {lo hi : Nat}
    (hinv : RingInv words lo hi)
    (hlo : lo ≤ sackBase.val)
    (hlim : limit.val ≤ lo + words.length * 64) :
    ∃ m, ring_extract_sack words sackBase limit = ok m ∧
      m.val = encodeSackBits (sliceSet words lo hi) sackBase.val limit.val := by
  unfold ring_extract_sack
  have hb : core.slice.Slice.is_empty words = ok false := by
    simp [core.slice.Slice.is_empty, show words.length ≠ 0 by have := hinv.1; omega]
  simp only [hb, bind_ok, Bool.false_eq_true, ↓reduceIte, ge_iff_le, UScalar.le_equiv]
  by_cases hge : limit.val ≤ sackBase.val
  · simp only [hge, ↓reduceIte]
    refine ⟨0#u64, rfl, ?_⟩
    symm; apply Nat.eq_of_testBit_eq; intro k
    change (encodeSackBits (sliceSet words lo hi) sackBase.val limit.val).testBit k = Nat.testBit 0 k
    rw [Nat.zero_testBit, testBit_eq_bitAt]
    unfold bitAt
    by_cases hk : k < 64
    · rw [encodeSackBits_bit _ _ _ k hk]
      simp [show ¬ sackBase.val + k < limit.val by omega]
    · rw [Nat.div_eq_of_lt (Nat.lt_of_lt_of_le (encodeSackBits_lt _ _ _) (Nat.pow_le_pow_right (by decide) (by omega)))]
      rfl
  · simp only [hge, ↓reduceIte]
    obtain ⟨avail, havail, vavail, _⟩ := success (U64.sub_spec (x := limit) (y := sackBase) (by omega))
    set takeU := if avail < 64#u64 then avail else 64#u64
    have htake_ite : (if avail < 64#u64 then ok avail else ok 64#u64) = ok takeU := by
      dsimp only [takeU]; split <;> rfl
    have vtake : takeU.val = min (limit.val - sackBase.val) 64 := by
      dsimp only [takeU]; split
      · rename_i h; rw [UScalar.lt_equiv, vavail, show (64#u64).val = 64 from rfl] at h
        rw [vavail, Nat.min_eq_left (Nat.le_of_lt h)]
      · rename_i h; rw [UScalar.lt_equiv, vavail, show (64#u64).val = 64 from rfl] at h
        rw [show (64#u64).val = 64 from rfl, Nat.min_eq_right (by omega)]
    obtain ⟨q, w, hq, hw, hcnt, hwusz, hwlt, hb32, hblt⟩ := ord_index_math words sackBase hinv.1 hinv.2.1
    obtain ⟨word0, hidx0, vidx0⟩ := success (Slice.index_usize_spec words (UScalar.cast .Usize w) hwlt)
    obtain ⟨loW, hloW, bloW⟩ := success (U64.ShiftRight_spec word0 (UScalar.cast .U32 (sackBase &&& 63#u64)) hblt)
    have hbit64 : (UScalar.cast .U64 (UScalar.cast .U32 (sackBase &&& 63#u64))).val = sackBase.val % 64 := by
      rw [UScalar.cast_val_eq, hb32, UScalarTy.U64_numBits_eq]; exact Nat.mod_eq_of_lt (by omega)
    obtain ⟨inf, hinf, vinf, _⟩ := success (U64.sub_spec
      (x := 64#u64) (y := UScalar.cast .U64 (UScalar.cast .U32 (sackBase &&& 63#u64))) (by rw [hbit64]; change _ ≤ 64; omega))
    rw [hbit64, show (64#u64).val = 64 from rfl] at vinf
    -- Compute high part `hiW` across word boundary (if `bit > 0 && take > 64 - bit`):
    have hhi_res : ∃ hiW : U64,
        (if UScalar.cast .U32 (sackBase &&& 63#u64) = 0#u32 then ok 0#u64
         else if takeU <= inf then ok 0#u64
         else do
           let i6 ← UScalar.cast .Usize w + 1#usize
           let w1 ← if i6 = Slice.len words then ok 0#usize else ok i6
           let i8 ← Slice.index_usize words w1
           let i9 ← 64#u32 - UScalar.cast .U32 (sackBase &&& 63#u64)
           i8 <<< i9) = ok hiW ∧
        ∀ k < takeU.val,
          bitAt (loW ||| hiW).val k =
            sliceBit words (((sackBase.val + k) / 64) % words.length) ((sackBase.val + k) % 64) := by
      have hlo_bit : ∀ k < 64, bitAt loW.val k =
          if k + sackBase.val % 64 < 64 then sliceBit words ((sackBase.val / 64) % words.length) (k + sackBase.val % 64)
          else false := by
        intro k hk
        have vlo : loW.val = word0.val / 2 ^ (sackBase.val % 64) := by
          rw [bloW.1, hb32, Nat.shiftRight_eq_div_pow]
        have hword0 : word0.val = wordVal words ((sackBase.val / 64) % words.length) :=
          vidx0 ▸ wordVal_eq_getElem words hwlt hwusz
        unfold bitAt sliceBit
        rw [vlo, Nat.div_div_eq_div_mul, ← Nat.pow_add, Nat.add_comm, hword0]
        by_cases hsum : k + sackBase.val % 64 < 64
        · simp [hsum]; rfl
        · have hlt64 : wordVal words ((sackBase.val / 64) % words.length) < 2 ^ 64 := by
            rw [← hword0]; exact u64_val_lt word0
          rw [Nat.div_eq_of_lt (Nat.lt_of_lt_of_le hlt64 (Nat.pow_le_pow_right (by decide) (by omega)))]
          simp [hsum]
      by_cases hbit0 : sackBase.val % 64 = 0
      · have hbe : UScalar.cast .U32 (sackBase &&& 63#u64) = 0#u32 :=
          (UScalar.eq_equiv _ _).mpr (by rw [hb32, hbit0]; rfl)
        refine ⟨0#u64, by simp [hbe], fun k hk => ?_⟩
        rw [bitAt_or loW 0#u64 k (by rw [vtake] at hk; omega), hlo_bit k (by rw [vtake] at hk; omega)]
        have hk64 : k < 64 := by rw [vtake] at hk; omega
        have hdiv : (sackBase.val + k) / 64 = sackBase.val / 64 := by omega
        have hmod : (sackBase.val + k) % 64 = k := by omega
        simp [bitAt, hbit0, hk64, hdiv, hmod]
      · have hbe : UScalar.cast .U32 (sackBase &&& 63#u64) ≠ 0#u32 :=
          fun h => hbit0 (by rw [← hb32, h]; rfl)
        by_cases hle : takeU.val ≤ 64 - sackBase.val % 64
        · have hle' : takeU ≤ inf := by rw [UScalar.le_equiv, vinf]; exact hle
          refine ⟨0#u64, by simp [hbe, hle'], fun k hk => ?_⟩
          rw [bitAt_or loW 0#u64 k (by rw [vtake] at hk; omega), hlo_bit k (by rw [vtake] at hk; omega)]
          have hsum : k + sackBase.val % 64 < 64 := by omega
          have hdiv : (sackBase.val + k) / 64 = sackBase.val / 64 := by omega
          have hmod : (sackBase.val + k) % 64 = k + sackBase.val % 64 := by omega
          simp [bitAt, hsum, hdiv, hmod]
        · have hgt : ¬ takeU ≤ inf := by rw [UScalar.le_equiv, vinf]; omega
          obtain ⟨i6, hi6, vi6⟩ := success (Usize.add_spec (x := UScalar.cast .Usize w) (y := 1#usize) (by
            have := (Slice.len words).hBounds; rw [Slice.len_val] at this; scalar_tac))
          rw [show (1#usize).val = 1 from rfl] at vi6
          set w1U := if i6 = Slice.len words then 0#usize else i6
          have hw1_ite : (if i6 = Slice.len words then ok 0#usize else ok i6) = ok w1U := by
            dsimp only [w1U]; split <;> rfl
          have vw1 : w1U.val = (sackBase.val / 64 + 1) % words.length := by
            dsimp only [w1U]
            have hmod := Nat.mod_lt (sackBase.val / 64) hinv.1
            split
            · rename_i heq
              rw [UScalar.eq_equiv, vi6, hwusz, Slice.len_val] at heq
              have : (sackBase.val / 64 + 1) % words.length = 0 := by
                rw [Nat.add_mod, show 1 % words.length = if words.length = 1 then 0 else 1 by
                  by_cases h1 : words.length = 1
                  · simp [h1]
                  · simp [h1, Nat.mod_eq_of_lt (by omega : 1 < words.length)]]
                by_cases h1 : words.length = 1
                · simp [h1, Nat.mod_one]
                · simp only [h1, ↓reduceIte]; rw [heq, Nat.mod_self]
              exact this.symm
            · rename_i hne
              rw [UScalar.eq_equiv, vi6, hwusz, Slice.len_val] at hne
              rw [vi6, hwusz]
              have hlt1 : (sackBase.val / 64) % words.length + 1 < words.length := by omega
              have : (sackBase.val / 64 + 1) % words.length = (sackBase.val / 64) % words.length + 1 := by
                rw [Nat.add_mod, Nat.mod_eq_of_lt (by omega : 1 < words.length), Nat.mod_eq_of_lt hlt1]
              exact this.symm
          have hw1lt : w1U.val < words.length := by rw [vw1]; exact Nat.mod_lt _ hinv.1
          obtain ⟨word1, hidx1, vidx1⟩ := success (Slice.index_usize_spec words w1U hw1lt)
          obtain ⟨sh, hsh, vsh, _⟩ := success (U32.sub_spec (x := 64#u32) (y := UScalar.cast .U32 (sackBase &&& 63#u64)) (by
            rw [hb32]; change _ ≤ 64; omega))
          rw [hb32, show (64#u32).val = 64 from rfl] at vsh
          obtain ⟨hiW, hhiW, bhiW⟩ := success (U64.ShiftLeft_spec word1 sh (by rw [vsh]; omega))
          have hword1 : word1.val = wordVal words ((sackBase.val / 64 + 1) % words.length) :=
            vidx1 ▸ wordVal_eq_getElem words hw1lt vw1
          have hhi_bit : ∀ k < 64, bitAt hiW.val k =
              if k < 64 - sackBase.val % 64 then false
              else sliceBit words ((sackBase.val / 64 + 1) % words.length) (k - (64 - sackBase.val % 64)) := by
            intro k hk
            have vhi : hiW.val = (word1.val * 2 ^ (64 - sackBase.val % 64)) % 2 ^ 64 := by
              have := bhiW.1; rw [vsh, Nat.shiftLeft_eq, u64_size_eq] at this; exact this
            unfold bitAt sliceBit
            rw [vhi, ← hword1]
            have hmod_div : ∀ n, (n % 2 ^ 64 / 2 ^ k) % 2 = (n / 2 ^ k) % 2 := by
              intro n
              have h1 : 2 ^ 64 = 2 ^ k * 2 ^ (64 - k) := by rw [← Nat.pow_add, Nat.add_sub_cancel' (Nat.le_of_lt hk)]
              have h2 : n % (2 ^ k * 2 ^ (64 - k)) / 2 ^ k = (n / 2 ^ k) % 2 ^ (64 - k) := by
                rw [Nat.mod_mul, Nat.add_comm, Nat.mul_add_div (Nat.pow_pos (by decide)),
                  Nat.div_eq_of_lt (Nat.mod_lt n (Nat.pow_pos (by decide))), Nat.add_zero]
              rw [h1, h2]
              have hd2 : 2 ∣ 2 ^ (64 - k) := by
                rw [show 64 - k = (63 - k) + 1 by omega, Nat.pow_succ]; exact Nat.dvd_mul_left 2 _
              exact Nat.mod_mod_of_dvd _ hd2
            rw [hmod_div]
            by_cases hkl : k < 64 - sackBase.val % 64
            · have hdiv : word1.val * 2 ^ (64 - sackBase.val % 64) / 2 ^ k =
                  word1.val * 2 ^ (64 - sackBase.val % 64 - k) := by
                conv_lhs => rw [show 64 - sackBase.val % 64 = k + (64 - sackBase.val % 64 - k) by omega,
                  Nat.pow_add, ← Nat.mul_assoc, Nat.mul_comm word1.val (2 ^ k), Nat.mul_assoc,
                  Nat.mul_div_cancel_left _ (Nat.pow_pos (by decide))]
              have hev : 2 ^ (64 - sackBase.val % 64 - k) % 2 = 0 := by
                rw [show 64 - sackBase.val % 64 - k = (64 - sackBase.val % 64 - k - 1) + 1 by omega,
                  Nat.pow_succ]; omega
              rw [hdiv, Nat.mul_mod, hev]; simp [hkl]
            · have hdiv : word1.val * 2 ^ (64 - sackBase.val % 64) / 2 ^ k =
                  word1.val / 2 ^ (k - (64 - sackBase.val % 64)) := by
                conv_lhs => rw [show k = (64 - sackBase.val % 64) + (k - (64 - sackBase.val % 64)) by omega,
                  Nat.pow_add, Nat.mul_comm word1.val, Nat.mul_div_mul_left _ _ (Nat.pow_pos (by decide))]
              rw [hdiv]; simp [hkl]; rfl
          refine ⟨hiW, by simp [hbe, hgt, hi6, hw1_ite, hidx1, hsh, hhiW], fun k hk => ?_⟩
          have hk64 : k < 64 := by rw [vtake] at hk; omega
          rw [bitAt_or loW hiW k hk64, hlo_bit k hk64, hhi_bit k hk64]
          by_cases hkl : k < 64 - sackBase.val % 64
          · have hdiv : (sackBase.val + k) / 64 = sackBase.val / 64 := by omega
            have hmod : (sackBase.val + k) % 64 = k + sackBase.val % 64 := by omega
            simp [hkl, show k + sackBase.val % 64 < 64 by omega, hdiv, hmod]
          · have hdiv : (sackBase.val + k) / 64 = sackBase.val / 64 + 1 := by omega
            have hmod : (sackBase.val + k) % 64 = k - (64 - sackBase.val % 64) := by omega
            simp [hkl, show ¬ k + sackBase.val % 64 < 64 by omega, hdiv, hmod]
    obtain ⟨hiW, hhi_run, hcomb_bits⟩ := hhi_res
    -- Mask `loW ||| hiW` to `takeU` bits, and match every bit against `encodeSackBits`!
    have hfin_bit : ∀ (out : U64),
        (∀ k < 64, bitAt out.val k =
          if k < takeU.val then sliceBit words (((sackBase.val + k) / 64) % words.length) ((sackBase.val + k) % 64)
          else false) →
        out.val = encodeSackBits (sliceSet words lo hi) sackBase.val limit.val := by
      intro out hout
      apply Nat.eq_of_testBit_eq
      intro k
      rw [testBit_eq_bitAt, testBit_eq_bitAt]
      by_cases hk : k < 64
      · rw [hout k hk]
        unfold bitAt
        rw [encodeSackBits_bit _ _ _ k hk, mem_sliceSet words lo hi (sackBase.val + k) hinv.1]
        by_cases hkt : k < takeU.val
        · have hkl : sackBase.val + k < limit.val := by rw [vtake] at hkt; omega
          have hge_lo : lo ≤ sackBase.val + k := by omega
          by_cases hlt_hi : sackBase.val + k < hi
          · simp [hkt, hkl, hge_lo, hlt_hi]
          · have hf : sliceBit words (((sackBase.val + k) / 64) % words.length) ((sackBase.val + k) % 64) = false := by
              cases hs : sliceBit words (((sackBase.val + k) / 64) % words.length) ((sackBase.val + k) % 64)
              · rfl
              · obtain ⟨x, hx1, hx2, hxw, hxb⟩ :=
                  hinv.2.2.2.2 _ (Nat.mod_lt _ hinv.1) _ (Nat.mod_lt _ (by decide)) hs
                have heq := no_alias_after_wrap hinv.1 (by omega : limit.val - lo ≤ words.length * 64)
                  hx1 (by omega) hge_lo hkl hxw hxb
                omega
            simp [hkt, hkl, hge_lo, hlt_hi, hf]
        · have hnotl : ¬ sackBase.val + k < limit.val := by rw [vtake] at hkt; omega
          simp [hkt, hnotl]
      · unfold bitAt
        rw [Nat.div_eq_of_lt (Nat.lt_of_lt_of_le (u64_val_lt out) (Nat.pow_le_pow_right (by decide) (by omega))),
          Nat.div_eq_of_lt (Nat.lt_of_lt_of_le (encodeSackBits_lt _ _ _) (Nat.pow_le_pow_right (by decide) (by omega)))]
    have hhi_run' :
        (if UScalar.cast .U32 (sackBase &&& 63#u64) = 0#u32 then ok 0#u64
         else if takeU.val ≤ inf.val then ok 0#u64
         else do
           let i6 ← UScalar.cast .Usize w + 1#usize
           let w1 ← if i6 = Slice.len words then ok 0#usize else ok i6
           let i8 ← Slice.index_usize words w1
           let i9 ← 64#u32 - UScalar.cast .U32 (sackBase &&& 63#u64)
           i8 <<< i9) = ok hiW := by
      simpa only [UScalar.le_equiv] using hhi_run
    simp only [havail, htake_ite, lift, hq, hw, hidx0, hloW, hinf, hhi_run', bind_ok]
    by_cases ht64 : takeU = 64#u64
    · simp only [ht64, ↓reduceIte]
      have vt64 : takeU.val = 64 := by rw [ht64]; rfl
      refine ⟨loW ||| hiW, rfl, hfin_bit _ fun k hk => ?_⟩
      simp only [vt64, hk, ↓reduceIte]
      exact hcomb_bits k (by rw [vt64]; exact hk)
    · simp only [ht64, ↓reduceIte]
      have htlt : takeU.val < 64 := by
        have : takeU.val ≠ 64 := fun h => ht64 ((UScalar.eq_equiv takeU 64#u64).mpr h)
        rw [vtake] at this ⊢; omega
      have ht32 : (UScalar.cast .U32 takeU).val = takeU.val := by
        rw [UScalar.cast_val_eq, UScalarTy.U32_numBits_eq]; exact Nat.mod_eq_of_lt (by omega)
      obtain ⟨p2, hp2, vp2, _⟩ := bit_mask_spec (UScalar.cast .U32 takeU) (by omega)
      rw [ht32] at vp2
      obtain ⟨m1, hm1, vm1, _⟩ := success (U64.sub_spec (x := p2) (y := 1#u64) (by
        rw [vp2]; change 1 ≤ 2 ^ takeU.val; exact Nat.one_le_two_pow))
      rw [vp2, show (1#u64).val = 1 from rfl] at vm1
      simp only [hp2, hm1, bind_ok]
      refine ⟨(loW ||| hiW) &&& m1, rfl, hfin_bit _ fun k hk => ?_⟩
      rw [bitAt_and (loW ||| hiW) m1 k hk]
      have hm1b : bitAt m1.val k = decide (k < takeU.val) := by
        unfold bitAt; rw [vm1]
        by_cases hkt : k < takeU.val
        · have h1 : (2 ^ takeU.val - 1) / 2 ^ k = 2 ^ (takeU.val - k) - 1 := by
            have hp : 2 ^ takeU.val = 2 ^ k * 2 ^ (takeU.val - k) := by
              rw [← Nat.pow_add, Nat.add_sub_cancel' (Nat.le_of_lt hkt)]
            have hpos : 0 < 2 ^ k := Nat.pow_pos (by decide)
            have hge1 : 1 ≤ 2 ^ (takeU.val - k) := Nat.one_le_two_pow
            have hlet : 2 ^ k ≤ 2 ^ takeU.val := by rw [hp]; exact Nat.le_mul_of_pos_right _ hge1
            have heq : 2 ^ takeU.val - 1 = 2 ^ k * (2 ^ (takeU.val - k) - 1) + (2 ^ k - 1) := by
              rw [Nat.mul_sub, Nat.mul_one, ← hp]; omega
            rw [heq, Nat.mul_add_div hpos, Nat.div_eq_of_lt (by omega), Nat.add_zero]
          have hodd : (2 ^ (takeU.val - k) - 1) % 2 = 1 := by
            rw [show takeU.val - k = (takeU.val - k - 1) + 1 by omega, Nat.pow_succ]
            have : 1 ≤ 2 ^ (takeU.val - k - 1) := Nat.one_le_two_pow; omega
          rw [h1, hodd]; simp [hkt]
        · have hlt_m : 2 ^ takeU.val - 1 < 2 ^ k := by
            have := Nat.pow_le_pow_right (by decide : 0 < 2) (show takeU.val ≤ k by omega)
            have : 1 ≤ 2 ^ takeU.val := Nat.one_le_two_pow; omega
          rw [Nat.div_eq_of_lt hlt_m]; simp [hkt]
      rw [hm1b]
      by_cases hkt : k < takeU.val
      · simp only [hkt, decide_true, Bool.and_true, ↓reduceIte]; exact hcomb_bits k hkt
      · simp [hkt]

/-! ## `ring_find_first_set` -/

theorem ring_find_first_set_refines (words : Slice U64) (startOrd limitOrd : U64) {lo hi : Nat}
    (hinv : RingInv words lo hi)
    (hlo : lo ≤ startOrd.val) (hhi : limitOrd.val ≤ hi) :
    ∃ r, ring_find_first_set words startOrd limitOrd = ok r ∧
      match r with
      | some ord =>
          startOrd.val ≤ ord.val ∧ ord.val < limitOrd.val ∧
            mem ord.val (sliceSet words lo hi) = true ∧
            ∀ x, startOrd.val ≤ x → x < ord.val → mem x (sliceSet words lo hi) = false
      | none =>
          ∀ x, startOrd.val ≤ x → x < limitOrd.val → mem x (sliceSet words lo hi) = false := by
  unfold ring_find_first_set
  have hb : core.slice.Slice.is_empty words = ok false := by
    simp [core.slice.Slice.is_empty, show words.length ≠ 0 by have := hinv.1; omega]
  simp only [hb, bind_ok, Bool.false_eq_true, ↓reduceIte, ge_iff_le, UScalar.le_equiv]
  by_cases hge : limitOrd.val ≤ startOrd.val
  · simp only [hge, ↓reduceIte]
    exact ⟨none, rfl, fun x h1 h2 => by omega⟩
  · simp only [hge, ↓reduceIte, lift, bind_ok]
    have hloop : ∀ k (cur : U64), limitOrd.val - cur.val = k → lo ≤ cur.val → cur.val ≤ limitOrd.val →
        ∃ r, ring_find_first_set_loop words limitOrd (UScalar.cast .U64 (Slice.len words)) cur = ok r ∧
          match r with
          | some ord =>
              cur.val ≤ ord.val ∧ ord.val < limitOrd.val ∧
                mem ord.val (sliceSet words lo hi) = true ∧
                ∀ x, cur.val ≤ x → x < ord.val → mem x (sliceSet words lo hi) = false
          | none =>
              ∀ x, cur.val ≤ x → x < limitOrd.val → mem x (sliceSet words lo hi) = false := by
      intro k
      refine Nat.strongRecOn k fun k ih cur hk hclo hcle => ?_
      by_cases hk0 : k = 0
      · rw [ring_find_first_set_loop]
        have hnot : ¬ cur < limitOrd := by rw [UScalar.lt_equiv]; omega
        simp only [hnot, ↓reduceIte]
        exact ⟨none, rfl, fun x h1 h2 => by omega⟩
      · have hlt : cur.val < limitOrd.val := by omega
        have hlt' : cur < limitOrd := by rw [UScalar.lt_equiv]; exact hlt
        rw [ring_find_first_set_loop]
        obtain ⟨q, w, hq, hw, hcnt, hwusz, hwlt, hb32, hblt⟩ := ord_index_math words cur hinv.1 hinv.2.1
        obtain ⟨rem, hrem, vrem, _⟩ := success (U64.sub_spec (x := limitOrd) (y := cur) (by omega))
        have hbit64 : (UScalar.cast .U64 (UScalar.cast .U32 (cur &&& 63#u64))).val = cur.val % 64 := by
          rw [UScalar.cast_val_eq, hb32, UScalarTy.U64_numBits_eq]; exact Nat.mod_eq_of_lt (by omega)
        obtain ⟨inw, hinw, vinw, _⟩ := success (U64.sub_spec
          (x := 64#u64) (y := UScalar.cast .U64 (UScalar.cast .U32 (cur &&& 63#u64))) (by rw [hbit64]; change _ ≤ 64; omega))
        rw [hbit64, show (64#u64).val = 64 from rfl] at vinw
        set takeU := if inw < rem then inw else rem
        have htake_ite : (if inw < rem then ok inw else ok rem) = ok takeU := by
          dsimp only [takeU]; split <;> rfl
        have vtake : takeU.val = min (64 - cur.val % 64) (limitOrd.val - cur.val) := by
          dsimp only [takeU]; split
          · rename_i h; rw [UScalar.lt_equiv, vinw, vrem] at h; rw [vinw, Nat.min_eq_left (Nat.le_of_lt h)]
          · rename_i h; rw [UScalar.lt_equiv, vinw, vrem] at h; rw [vrem, Nat.min_eq_right (by omega)]
        obtain ⟨word, hidx, vidx⟩ := success (Slice.index_usize_spec words (UScalar.cast .Usize w) hwlt)
        obtain ⟨shifted, hsh, bsh⟩ := success (U64.ShiftRight_spec word (UScalar.cast .U32 (cur &&& 63#u64)) hblt)
        have hword : word.val = wordVal words ((cur.val / 64) % words.length) :=
          vidx ▸ wordVal_eq_getElem words hwlt hwusz
        have hmasked_res : ∃ masked : U64,
            (if takeU = 64#u64 then ok shifted
             else do
               let s ← 1#u64 <<< UScalar.cast .U32 takeU
               let s1 ← s - 1#u64
               ok (shifted &&& s1)) = ok masked ∧
            ∀ j < 64, bitAt masked.val j =
              if j < takeU.val then sliceBit words ((cur.val / 64) % words.length) (cur.val % 64 + j)
              else false := by
          have hsh_bit : ∀ j < 64, bitAt shifted.val j =
              if cur.val % 64 + j < 64 then sliceBit words ((cur.val / 64) % words.length) (cur.val % 64 + j)
              else false := by
            intro j hj
            have vs : shifted.val = word.val / 2 ^ (cur.val % 64) := by
              rw [bsh.1, hb32, Nat.shiftRight_eq_div_pow]
            unfold bitAt sliceBit
            rw [vs, Nat.div_div_eq_div_mul, ← Nat.pow_add, hword]
            by_cases hsum : cur.val % 64 + j < 64
            · simp [hsum]; rfl
            · have hlt64 : wordVal words ((cur.val / 64) % words.length) < 2 ^ 64 := by
                rw [← hword]; exact u64_val_lt word
              rw [Nat.div_eq_of_lt (Nat.lt_of_lt_of_le hlt64 (Nat.pow_le_pow_right (by decide) (by omega)))]
              simp [hsum]
          by_cases ht64 : takeU = 64#u64
          · have vt64 : takeU.val = 64 := by rw [ht64]; rfl
            have hmod0 : cur.val % 64 = 0 := by rw [vtake] at vt64; omega
            refine ⟨shifted, by simp [ht64], fun j hj => by rw [hsh_bit j hj]; simp [vt64, hj, hmod0]⟩
          · have htlt : takeU.val < 64 := by
              have : takeU.val ≠ 64 := fun h => ht64 ((UScalar.eq_equiv takeU 64#u64).mpr h)
              rw [vtake] at this ⊢; omega
            have ht32 : (UScalar.cast .U32 takeU).val = takeU.val := by
              rw [UScalar.cast_val_eq, UScalarTy.U32_numBits_eq]; exact Nat.mod_eq_of_lt (by omega)
            obtain ⟨p2, hp2, vp2, _⟩ := bit_mask_spec (UScalar.cast .U32 takeU) (by omega)
            rw [ht32] at vp2
            obtain ⟨m1, hm1, vm1, _⟩ := success (U64.sub_spec (x := p2) (y := 1#u64) (by
              rw [vp2]; change 1 ≤ 2 ^ takeU.val; exact Nat.one_le_two_pow))
            rw [vp2, show (1#u64).val = 1 from rfl] at vm1
            refine ⟨shifted &&& m1, by simp [ht64, hp2, hm1], fun j hj => ?_⟩
            rw [bitAt_and shifted m1 j hj, hsh_bit j hj]
            have hm1b : bitAt m1.val j = decide (j < takeU.val) := by
              unfold bitAt; rw [vm1]
              by_cases hjt : j < takeU.val
              · have h1 : (2 ^ takeU.val - 1) / 2 ^ j = 2 ^ (takeU.val - j) - 1 := by
                  have hp : 2 ^ takeU.val = 2 ^ j * 2 ^ (takeU.val - j) := by
                    rw [← Nat.pow_add, Nat.add_sub_cancel' (Nat.le_of_lt hjt)]
                  have hpos : 0 < 2 ^ j := Nat.pow_pos (by decide)
                  have hge1 : 1 ≤ 2 ^ (takeU.val - j) := Nat.one_le_two_pow
                  have hlet : 2 ^ j ≤ 2 ^ takeU.val := by rw [hp]; exact Nat.le_mul_of_pos_right _ hge1
                  have heq : 2 ^ takeU.val - 1 = 2 ^ j * (2 ^ (takeU.val - j) - 1) + (2 ^ j - 1) := by
                    rw [Nat.mul_sub, Nat.mul_one, ← hp]; omega
                  rw [heq, Nat.mul_add_div hpos, Nat.div_eq_of_lt (by omega), Nat.add_zero]
                have hodd : (2 ^ (takeU.val - j) - 1) % 2 = 1 := by
                  rw [show takeU.val - j = (takeU.val - j - 1) + 1 by omega, Nat.pow_succ]
                  have : 1 ≤ 2 ^ (takeU.val - j - 1) := Nat.one_le_two_pow; omega
                rw [h1, hodd]; simp [hjt]
              · have hlt_m : 2 ^ takeU.val - 1 < 2 ^ j := by
                  have := Nat.pow_le_pow_right (by decide : 0 < 2) (show takeU.val ≤ j by omega)
                  have : 1 ≤ 2 ^ takeU.val := Nat.one_le_two_pow; omega
                rw [Nat.div_eq_of_lt hlt_m]; simp [hjt]
            rw [hm1b]
            by_cases hjt : j < takeU.val
            · have hsum : cur.val % 64 + j < 64 := by rw [vtake] at hjt; omega
              simp [hjt, hsum]
            · simp [hjt]
        obtain ⟨masked, hmasked, hmbits⟩ := hmasked_res
        simp only [hlt', ↓reduceIte, lift, hrem, hinw, htake_ite, hq, hw, hidx, hsh, hmasked, bind_ok]
        by_cases hnz : masked != 0#u64
        · obtain ⟨z, hz, hzle, hz0, hz1, hz64⟩ := ctz64_spec masked
          have hmnz : masked.val ≠ 0 := by
            intro h0; have : masked = 0#u64 := (UScalar.eq_equiv masked 0#u64).mpr h0; rw [this] at hnz; simp at hnz
          have hzlt64 : z.val < 64 := by have := hz64.mp; omega
          have hzbit := hz1 hzlt64
          rw [hmbits z.val hzlt64] at hzbit
          have hzlt_take : z.val < takeU.val := by
            by_contra hge'; simp [hge'] at hzbit
          have hz64v : (UScalar.cast .U64 z).val = z.val := by
            rw [UScalar.cast_val_eq, UScalarTy.U64_numBits_eq]; exact Nat.mod_eq_of_lt (by omega)
          obtain ⟨res, hres, vres⟩ := success (U64.add_spec (x := cur) (y := UScalar.cast .U64 z) (by
            have := u64_val_lt limitOrd; rw [U64.max_eq, hz64v]; rw [vtake] at hzlt_take; omega))
          rw [hz64v] at vres
          simp only [hnz, ↓reduceIte, hz, hres, bind_ok]
          refine ⟨some res, rfl, by omega, by rw [vres]; rw [vtake] at hzlt_take; omega, ?_, ?_⟩
          · rw [mem_sliceSet words lo hi res.val hinv.1]
            have hdiv : res.val / 64 = cur.val / 64 := by rw [vres]; rw [vtake] at hzlt_take; omega
            have hmod : res.val % 64 = cur.val % 64 + z.val := by rw [vres]; rw [vtake] at hzlt_take; omega
            rw [hdiv, hmod]; simp [hzlt_take] at hzbit
            have hlt_lim : res.val < limitOrd.val := by rw [vres]; rw [vtake] at hzlt_take; omega
            simp [show lo ≤ res.val by omega, show res.val < hi by omega, hzbit]
          · intro x hx1 hx2
            rw [mem_sliceSet words lo hi x hinv.1]
            set j := x - cur.val
            have hjlt : j < z.val := by omega
            have hdiv : x / 64 = cur.val / 64 := by rw [vtake] at hzlt_take; omega
            have hmod : x % 64 = cur.val % 64 + j := by rw [vtake] at hzlt_take; omega
            have hzf := hz0 j hjlt
            rw [hmbits j (by omega)] at hzf
            simp [show j < takeU.val by omega] at hzf
            rw [hdiv, hmod, hzf]; simp
        · have hz : masked = 0#u64 := u64_eq_zero_of_not_bne hnz
          obtain ⟨cur1, hcur1, vcur1⟩ := success (U64.add_spec (x := cur) (y := takeU) (by
            have := u64_val_lt limitOrd; rw [U64.max_eq, vtake]; omega))
          simp only [hnz, Bool.false_eq_true, ↓reduceIte, hcur1, bind_ok]
          obtain ⟨r, hr, hspec⟩ := ih (limitOrd.val - cur1.val) (by rw [vcur1, vtake]; omega) cur1 rfl (by omega) (by rw [vcur1, vtake]; omega)
          refine ⟨r, hr, ?_⟩
          have hchunk0 : ∀ x, cur.val ≤ x → x < cur1.val → mem x (sliceSet words lo hi) = false := by
            intro x hx1 hx2
            rw [mem_sliceSet words lo hi x hinv.1]
            set j := x - cur.val
            have hjt : j < takeU.val := by rw [vcur1] at hx2; omega
            have hdiv : x / 64 = cur.val / 64 := by rw [vtake] at hjt; omega
            have hmod : x % 64 = cur.val % 64 + j := by rw [vtake] at hjt; omega
            have h0 := (u64_eq_zero_iff_bits _).mp hz j (by rw [vtake] at hjt; omega)
            rw [hmbits j (by rw [vtake] at hjt; omega)] at h0
            simp [hjt] at h0
            rw [hdiv, hmod, h0]; simp
          cases r with
          | none =>
            intro x hx1 hx2
            by_cases hlt1 : x < cur1.val
            · exact hchunk0 x hx1 hlt1
            · exact hspec x (by omega) hx2
          | some ord =>
            refine ⟨by omega, hspec.2.1, hspec.2.2.1, fun x hx1 hx2 => ?_⟩
            by_cases hlt1 : x < cur1.val
            · exact hchunk0 x hx1 hlt1
            · exact hspec.2.2.2 x (by omega) hx2
    exact hloop (limitOrd.val - startOrd.val) startOrd rfl hlo (by omega)

/-! ## `ring_clear_range`, `ring_close_prefix`, `ring_or_sack`, and `ring_fill_unacked` -/

open Classical in
theorem ring_clear_range_refines (words : Slice U64) (fromOrd toOrd : U64) {lo hi : Nat}
    (hinv : RingInv words lo hi)
    (hfrom : fromOrd.val = lo) (hto : lo ≤ toOrd.val) :
    ∃ cleared words1, ring_clear_range words fromOrd toOrd = ok (cleared, words1) ∧
      words1.length = words.length ∧
      RingInv words1 (min toOrd.val hi) hi ∧
      sliceSet words1 (min toOrd.val hi) hi = filterGe toOrd.val (sliceSet words lo hi) ∧
      cleared.val + (sliceSet words1 (min toOrd.val hi) hi).length = (sliceSet words lo hi).length := by
  unfold ring_clear_range
  by_cases hle : toOrd.val ≤ fromOrd.val
  · have hle' : toOrd ≤ fromOrd := by rw [UScalar.le_equiv]; exact hle
    have hmin : min toOrd.val hi = lo := by have := hinv.2.2.1; omega
    refine ⟨0#u32, words, by simp [hle'], rfl, by rw [hmin]; exact hinv, ?_, ?_⟩
    · apply sortedNodup_ext (sliceSet_sorted words (min toOrd.val hi) hi)
        (filterGe_sorted toOrd.val (sliceSet_sorted words lo hi))
      intro x
      rw [hmin, mem_filterGe, mem_sliceSet words lo hi x hinv.1]
      by_cases hx : lo ≤ x ∧ x < hi <;> simp [hx, show lo ≤ x → toOrd.val ≤ x by omega]
    · have hfilt : sliceSet words (min toOrd.val hi) hi = sliceSet words lo hi := by rw [hmin]
      rw [hfilt]; simp
  · have hlt : fromOrd.val < toOrd.val := by omega
    have hnotle : ¬ toOrd ≤ fromOrd := by rw [UScalar.le_equiv]; omega
    have hb : core.slice.Slice.is_empty words = ok false := by
      simp [core.slice.Slice.is_empty, show words.length ≠ 0 by have := hinv.1; omega]
    have hcnt : (UScalar.cast .U64 (Slice.len words)).val = words.length := by
      rw [UScalar.cast_val_eq, Slice.len_val, UScalarTy.U64_numBits_eq]
      have := hinv.2.1; exact Nat.mod_eq_of_lt (by omega)
    obtain ⟨rbits, hrbits, vrbits⟩ := success (U64.mul_spec
      (x := UScalar.cast .U64 (Slice.len words)) (y := 64#u64) (by
        rw [hcnt, U64.max_eq, show (64#u64).val = 64 from rfl]; have := hinv.2.1; omega))
    rw [hcnt, show (64#u64).val = 64 from rfl] at vrbits
    obtain ⟨span, hspan, vspan, _⟩ := success (U64.sub_spec (x := toOrd) (y := fromOrd) (by omega))
    simp only [hnotle, ↓reduceIte, hb, bind_ok, Bool.false_eq_true, lift, hrbits, hspan,
      ge_iff_le, UScalar.le_equiv, vrbits, vspan]
    by_cases hfull : words.length * 64 ≤ toOrd.val - fromOrd.val
    · -- Full-ring clear: zeroes every word and returns exact total popcount!
      simp only [hfull, ↓reduceIte]
      have hmin : min toOrd.val hi = hi := by have := hinv.2.2.2.1; omega
      have hloop0 : ∀ k (ws : Slice U64) (cl : U32) (i : Usize),
          ws.length = words.length → ws.length - i.val = k → i.val ≤ ws.length →
          cl.val + slicePopcount ws = slicePopcount words →
          (∀ w < i.val, wordVal ws w = 0) →
          ∃ cl' ws', ring_clear_range_loop0 ws cl i = ok (cl', ws') ∧
            ws'.length = words.length ∧ cl'.val = slicePopcount words ∧
            ∀ w < ws'.length, wordVal ws' w = 0 := by
        intro k
        induction k with
        | zero =>
          intro ws cl i hwl hk hi_le hsum hz
          rw [ring_clear_range_loop0]
          have hnot : ¬ i < Slice.len ws := by rw [UScalar.lt_equiv, Slice.len_val]; omega
          simp only [hnot, ↓reduceIte]
          have hpc0 : slicePopcount ws = 0 := by
            have : ∀ (l : List U64), (∀ j < l.length, (l[j]?.map (·.val)).getD 0 = 0) →
                l.foldl (fun acc w => acc + popcountNat 64 w.val) 0 = 0 := by
              intro l hl
              induction l with
              | nil => rfl
              | cons a rest ihl =>
                simp only [List.foldl_cons, Nat.zero_add]
                rw [foldl_popcount_add]
                have ha0 : a.val = 0 := by simpa using hl 0 (by simp)
                rw [ha0, popcountNat_zero, ihl (fun j hj => by simpa using hl (j + 1) (by simpa using hj))]
            exact this ws.val (fun j hj => hz j (by rw [← Slice.length] at hj; omega))
          exact ⟨cl, ws, rfl, hwl, by omega, fun w hw => hz w (by omega)⟩
        | succ k ih =>
          intro ws cl i hwl hk hi_le hsum hz
          have hlti : i.val < ws.length := by omega
          have hlti' : i < Slice.len ws := by rw [UScalar.lt_equiv, Slice.len_val]; exact hlti
          rw [ring_clear_range_loop0]
          obtain ⟨w, hidx, vidx⟩ := success (Slice.index_usize_spec ws i hlti)
          obtain ⟨pc, hpc, vpc⟩ := popcount64_refines w
          have hcl_le : cl.val + pc.val ≤ U32.max := by
            have := slicePopcount_le words
            have h1 : popcountNat 64 w.val ≤ slicePopcount ws := by
              have hmem : ∀ (l : List U64) (idx : Nat) (h : idx < l.length),
                  popcountNat 64 l[idx].val ≤ l.foldl (fun acc x => acc + popcountNat 64 x.val) 0 := by
                intro l; induction l with
                | nil => intro _ h; simp at h
                | cons a rest ihl =>
                  intro idx h
                  rw [foldl_popcount_cons a rest]
                  cases idx with
                  | zero => simp
                  | succ idx' =>
                    simp only [List.getElem_cons_succ]
                    have := ihl idx' (by simpa using h); omega
              simpa [vidx, slicePopcount] using hmem ws.val i.val hlti
            rw [U32.max_eq, vpc]; have := hinv.2.1; omega
          obtain ⟨cl1, hcl1, vcl1⟩ := success (U32.add_spec (x := cl) (y := pc) hcl_le)
          obtain ⟨ws1, hupd, hlen1, hval1⟩ := slice_update_ok ws i 0#u64 hlti
          obtain ⟨i1, hi1, vi1⟩ := success (Usize.add_spec (x := i) (y := 1#usize) (by
            have := (Slice.len ws).hBounds; rw [Slice.len_val] at this; scalar_tac))
          rw [show (1#usize).val = 1 from rfl] at vi1
          simp only [hlti', ↓reduceIte, hidx, hpc, hcl1, hupd, hi1, bind_ok]
          have hpc_drop : slicePopcount ws1 + popcountNat 64 w.val = slicePopcount ws := by
            have hset_sum : ∀ (l : List U64) (idx : Nat) (h : idx < l.length),
                (l.set idx 0#u64).foldl (fun acc x => acc + popcountNat 64 x.val) 0 + popcountNat 64 l[idx].val =
                  l.foldl (fun acc x => acc + popcountNat 64 x.val) 0 := by
              intro l; induction l with
              | nil => intro _ h; simp at h
              | cons a rest ihl =>
                intro idx h
                cases idx with
                | zero =>
                  simp only [List.set_cons_zero, List.getElem_cons_zero]
                  rw [foldl_popcount_cons 0#u64 rest, foldl_popcount_cons a rest,
                    show (0#u64).val = 0 from rfl, popcountNat_zero]
                  omega
                | succ idx' =>
                  simp only [List.set_cons_succ, List.getElem_cons_succ]
                  rw [foldl_popcount_cons a (rest.set idx' 0#u64), foldl_popcount_cons a rest]
                  have := ihl idx' (by simpa using h); omega
            unfold slicePopcount; rw [hval1, vidx]; exact hset_sum ws.val i.val hlti
          apply ih ws1 cl1 i1 (by omega) (by omega) (by omega) (by omega)
          intro wj hwj
          rw [wordVal_of_set ws ws1 i.val 0#u64 hval1 wj (by omega)]
          by_cases hwi : i.val = wj
          · simp [hwi]
          · simp [hwi, hz wj (by omega)]
      obtain ⟨cl', ws', hrun, hlen', hcl', hz'⟩ := hloop0 words.length words 0#u32 0#usize rfl (by simp) (by simp) (by simp) (fun _ h => by simp [show (0#usize).val = 0 from rfl] at h)
      have hinv' : RingInv ws' hi hi := by
        have := hinv.1; have := hinv.2.1
        exact ⟨by omega, by omega, Nat.le_refl _, by simp, fun w hw b hb hset => by
          have := hz' w (by omega); simp [sliceBit, this, bitAt] at hset⟩
      have hempty' : sliceSet ws' hi hi = [] := by
        apply sortedNodup_ext (sliceSet_sorted ws' hi hi) rfl
        intro x; rw [mem_sliceSet ws' hi hi x hinv'.1]; simp [mem]
      refine ⟨cl', ws', hrun, hlen', by rw [hmin]; exact hinv', ?_, ?_⟩
      · rw [hmin, hempty']
        apply sortedNodup_ext rfl (filterGe_sorted toOrd.val (sliceSet_sorted words lo hi))
        intro x
        rw [mem_filterGe, mem_sliceSet words lo hi x hinv.1]
        have : ∀ a, toOrd.val ≤ a → ¬ (lo ≤ a ∧ a < hi) := by
          intro a ha; have := hinv.2.2.2.1; omega
        by_cases ha : toOrd.val ≤ x
        · simp [ha, this x ha, mem]
        · simp [ha, mem]
      · rw [hmin, hempty', List.length_nil, Nat.add_zero, hcl', slicePopcount_eq_card words lo hi hinv]
    · -- Partial-ring clear: loop clears `[fromOrd, toOrd)` word-chunk by word-chunk!
      simp only [hfull, ↓reduceIte]
      have hloop1 : ∀ k (ws : Slice U64) (cl : U32) (cur : U64),
          toOrd.val - cur.val = k → lo ≤ cur.val → cur.val ≤ toOrd.val →
          ws.length = words.length →
          cl.val + slicePopcount ws = slicePopcount words →
          (∀ w < ws.length, ∀ b < 64, sliceBit ws w b =
            if (∃ ord, lo ≤ ord ∧ ord < cur.val ∧ (ord / 64) % words.length = w ∧ ord % 64 = b) then false
            else sliceBit words w b) →
          ∃ cl' ws', ring_clear_range_loop1 ws toOrd (UScalar.cast .U64 (Slice.len words)) cl cur = ok (cl', ws') ∧
            ws'.length = words.length ∧
            cl'.val + slicePopcount ws' = slicePopcount words ∧
            (∀ w < ws'.length, ∀ b < 64, sliceBit ws' w b =
              if (∃ ord, lo ≤ ord ∧ ord < toOrd.val ∧ (ord / 64) % words.length = w ∧ ord % 64 = b) then false
              else sliceBit words w b) := by
        intro k
        refine Nat.strongRecOn k fun k ih ws cl cur hk hclo hcle hwl hsum hbits => ?_
        by_cases hk0 : k = 0
        · rw [ring_clear_range_loop1]
          have hnot : ¬ cur < toOrd := by rw [UScalar.lt_equiv]; omega
          simp only [hnot, ↓reduceIte]
          have hce : cur.val = toOrd.val := by omega
          exact ⟨cl, ws, rfl, hwl, hsum, fun w hw b hb => by simpa [hce] using hbits w hw b hb⟩
        · have hltc : cur.val < toOrd.val := by omega
          have hltc' : cur < toOrd := by rw [UScalar.lt_equiv]; exact hltc
          rw [ring_clear_range_loop1]
          obtain ⟨q, w, hq, hw, hcnt', hwusz, hwlt, hb32, hblt⟩ := ord_index_math ws cur (by have := hinv.1; omega) (by have := hinv.2.1; omega)
          have hcast_eq : UScalar.cast .U64 (Slice.len words) = UScalar.cast .U64 (Slice.len ws) :=
            (UScalar.eq_equiv _ _).mpr (by rw [hcnt, hcnt', hwl])
          rw [← hcast_eq] at hw
          obtain ⟨rem, hrem, vrem, _⟩ := success (U64.sub_spec (x := toOrd) (y := cur) (by omega))
          have hbit64 : (UScalar.cast .U64 (UScalar.cast .U32 (cur &&& 63#u64))).val = cur.val % 64 := by
            rw [UScalar.cast_val_eq, hb32, UScalarTy.U64_numBits_eq]; exact Nat.mod_eq_of_lt (by omega)
          obtain ⟨inw, hinw, vinw, _⟩ := success (U64.sub_spec
            (x := 64#u64) (y := UScalar.cast .U64 (UScalar.cast .U32 (cur &&& 63#u64))) (by rw [hbit64]; change _ ≤ 64; omega))
          rw [hbit64, show (64#u64).val = 64 from rfl] at vinw
          set takeU := if inw < rem then inw else rem
          have htake_ite : (if inw < rem then ok inw else ok rem) = ok takeU := by
            dsimp only [takeU]; split <;> rfl
          have vtake : takeU.val = min (64 - cur.val % 64) (toOrd.val - cur.val) := by
            dsimp only [takeU]; split
            · rename_i h; rw [UScalar.lt_equiv, vinw, vrem] at h; rw [vinw, Nat.min_eq_left (Nat.le_of_lt h)]
            · rename_i h; rw [UScalar.lt_equiv, vinw, vrem] at h; rw [vrem, Nat.min_eq_right (by omega)]
          obtain ⟨mask, hmask, hmbits⟩ := range_mask_spec (cur.val % 64) takeU.val
            (Nat.mod_lt _ (by decide)) (by rw [vtake]; omega) (by rw [vtake]; omega)
            (UScalar.cast .U32 (cur &&& 63#u64)) takeU hb32 rfl
          obtain ⟨word, hidx, vidx⟩ := success (Slice.index_usize_spec ws (UScalar.cast .Usize w) hwlt)
          obtain ⟨pc, hpc, vpc⟩ := popcount64_refines (word &&& mask)
          have hpop_split_w : popcountNat 64 word.val =
              popcountNat 64 (word &&& (~~~ mask)).val + popcountNat 64 (word &&& mask).val := by
            have haux : ∀ m ≤ 64,
                popcountNat m word.val =
                  popcountNat m (word &&& (~~~ mask)).val + popcountNat m (word &&& mask).val := by
              intro m; induction m with
              | zero => intro _; simp [popcountNat]
              | succ m ihm =>
                intro hm
                unfold popcountNat
                rw [ihm (by omega), bitAt_and word (~~~ mask) m (by omega),
                  bitAt_not mask m (by omega), bitAt_and word mask m (by omega)]
                cases bitAt word.val m <;> cases bitAt mask.val m <;> simp <;> omega
            exact haux 64 (Nat.le_refl 64)
          have hpc_le : popcountNat 64 (word &&& mask).val ≤ slicePopcount ws := by
            have hmem : ∀ (l : List U64) (idx : Nat) (h : idx < l.length),
                popcountNat 64 l[idx].val ≤ l.foldl (fun acc x => acc + popcountNat 64 x.val) 0 := by
              intro l; induction l with
              | nil => intro _ h; simp at h
              | cons a rest ihl =>
                intro idx h; rw [foldl_popcount_cons a rest]
                cases idx with
                | zero => simp
                | succ idx' =>
                  simp only [List.getElem_cons_succ]
                  have := ihl idx' (by simpa using h); omega
            have h1 : popcountNat 64 word.val ≤ slicePopcount ws := by
              simpa [vidx, slicePopcount] using hmem ws.val (UScalar.cast .Usize w).val hwlt
            omega
          obtain ⟨cl1, hcl1, vcl1⟩ := success (U32.add_spec (x := cl) (y := pc) (by
            have := slicePopcount_le words; rw [U32.max_eq, vpc]; have := hinv.2.1; omega))
          obtain ⟨ws1, hupd, hlen1, hval1⟩ := slice_update_ok ws (UScalar.cast .Usize w) (word &&& (~~~ mask)) hwlt
          obtain ⟨cur1, hcur1, vcur1⟩ := success (U64.add_spec (x := cur) (y := takeU) (by
            have := u64_val_lt toOrd; rw [U64.max_eq, vtake]; omega))
          simp only [hltc', ↓reduceIte, lift, hrem, hinw, htake_ite, hmask, hq, hw, hidx, hpc,
            hcl1, hupd, hcur1, bind_ok]
          have hsum1 : cl1.val + slicePopcount ws1 = slicePopcount words := by
            have hset_sum : ∀ (l : List U64) (idx : Nat) (h : idx < l.length) (newW : U64),
                (l.set idx newW).foldl (fun acc x => acc + popcountNat 64 x.val) 0 + popcountNat 64 l[idx].val =
                  l.foldl (fun acc x => acc + popcountNat 64 x.val) 0 + popcountNat 64 newW.val := by
              intro l; induction l with
              | nil => intro _ h _; simp at h
              | cons a rest ihl =>
                intro idx h newW; cases idx with
                | zero =>
                  simp only [List.set_cons_zero, List.getElem_cons_zero]
                  rw [foldl_popcount_cons newW rest, foldl_popcount_cons a rest]; omega
                | succ idx' =>
                  simp only [List.set_cons_succ, List.getElem_cons_succ]
                  rw [foldl_popcount_cons a (rest.set idx' newW), foldl_popcount_cons a rest]
                  have := ihl idx' (by simpa using h) newW; omega
            have h1 := hset_sum ws.val (UScalar.cast .Usize w).val hwlt (word &&& (~~~ mask))
            unfold slicePopcount at hsum ⊢; rw [hval1]; rw [← vidx] at h1; omega
          apply ih (toOrd.val - cur1.val) (by rw [vcur1, vtake]; omega) ws1 cl1 cur1 rfl (by omega) (by rw [vcur1, vtake]; omega) (by omega) hsum1
          intro wi hwi bi hbi
          have hltw1 : wi < ws1.val.length := by rw [← Slice.length]; exact hwi
          have hltw : wi < ws.val.length := by rw [← Slice.length, ← hlen1]; exact hwi
          have hbit_ws1 : sliceBit ws1 wi bi =
              if wi = (cur.val / 64) % words.length ∧ cur.val % 64 ≤ bi ∧ bi < cur.val % 64 + takeU.val then false
              else sliceBit ws wi bi := by
            unfold sliceBit
            rw [wordVal_of_set ws ws1 (UScalar.cast .Usize w).val (word &&& (~~~ mask)) hval1 wi (by omega)]
            by_cases hweq : (UScalar.cast .Usize w).val = wi
            · simp only [hweq, ↓reduceIte]
              rw [bitAt_and word (~~~ mask) bi hbi, bitAt_not mask bi hbi, hmbits bi hbi]
              have hwe : wi = (cur.val / 64) % words.length := by rw [← hweq, hwusz, hwl]
              have hword_w : word.val = wordVal ws wi := vidx ▸ wordVal_eq_getElem ws hwlt hweq
              rw [hword_w]
              by_cases hbr : cur.val % 64 ≤ bi ∧ bi < cur.val % 64 + takeU.val <;> simp [hwe, hbr]
            · have hwn : wi ≠ (cur.val / 64) % words.length := by intro he; apply hweq; rw [hwusz, hwl]; exact he.symm
              rw [ite_eq_right (fun h => absurd h hweq), ite_eq_right (fun h => absurd h.1 hwn)]
          rw [hbit_ws1, hbits wi (by omega) bi hbi]
          by_cases hex1 : ∃ ord, lo ≤ ord ∧ ord < cur1.val ∧ (ord / 64) % words.length = wi ∧ ord % 64 = bi
          · simp only [hex1, ↓reduceIte]
            obtain ⟨ord, ho1, ho2, how, hob⟩ := hex1
            by_cases hlt_cur : ord < cur.val
            · have hex0 : ∃ ord, lo ≤ ord ∧ ord < cur.val ∧ (ord / 64) % words.length = wi ∧ ord % 64 = bi :=
                ⟨ord, ho1, hlt_cur, how, hob⟩
              split <;> simp
            · have hdiv : ord / 64 = cur.val / 64 := by rw [vcur1, vtake] at ho2; omega
              have hbr : cur.val % 64 ≤ bi ∧ bi < cur.val % 64 + takeU.val := by rw [vcur1, vtake] at ho2; omega
              have hwe : wi = (cur.val / 64) % words.length := by rw [← how, hdiv]
              simp [hwe, hbr]
          · simp only [hex1, ↓reduceIte]
            have hnot_cur : ¬ (wi = (cur.val / 64) % words.length ∧ cur.val % 64 ≤ bi ∧ bi < cur.val % 64 + takeU.val) := by
              rintro ⟨hwe, hbr1, hbr2⟩
              apply hex1
              refine ⟨cur.val + (bi - cur.val % 64), by omega, by rw [vcur1]; omega, ?_, ?_⟩
              · have : (cur.val + (bi - cur.val % 64)) / 64 = cur.val / 64 := by rw [vtake] at hbr2; omega
                rw [this, hwe]
              · rw [vtake] at hbr2; omega
            have hnot_prev : ¬ (∃ ord, lo ≤ ord ∧ ord < cur.val ∧ (ord / 64) % words.length = wi ∧ ord % 64 = bi) := by
              rintro ⟨ord, ho1, ho2, how, hob⟩
              exact hex1 ⟨ord, ho1, by rw [vcur1, vtake]; omega, how, hob⟩
            simp [hnot_cur, hnot_prev]
      obtain ⟨cl', ws', hrun, hlen', hsum', hbits'⟩ := hloop1 (toOrd.val - fromOrd.val) words 0#u32 fromOrd
        rfl (by omega) (by omega) rfl (by simp) (fun w hw b hb => by
          have : ¬ (∃ ord, lo ≤ ord ∧ ord < fromOrd.val ∧ (ord / 64) % words.length = w ∧ ord % 64 = b) := by
            rintro ⟨ord, h1, h2, _, _⟩; omega
          simp [this])
      have hinv' : RingInv ws' (min toOrd.val hi) hi := by
        have := hinv.1; have := hinv.2.1; have := hinv.2.2.2.1
        refine ⟨by omega, by omega, Nat.min_le_right _ _, by omega, fun w hw b hb hset => ?_⟩
        rw [hbits' w hw b hb] at hset
        by_cases hex : ∃ ord, lo ≤ ord ∧ ord < toOrd.val ∧ (ord / 64) % words.length = w ∧ ord % 64 = b
        · simp [hex] at hset
        · simp only [hex, ↓reduceIte] at hset
          obtain ⟨ord, ho1, ho2, how, hob⟩ := hinv.2.2.2.2 w (by omega) b hb hset
          have hge_to : toOrd.val ≤ ord := by
            by_contra hlt_to; exact hex ⟨ord, ho1, by omega, how, hob⟩
          exact ⟨ord, by omega, ho2, by rw [hlen']; exact how, hob⟩
      refine ⟨cl', ws', hrun, hlen', hinv', ?_, ?_⟩
      · apply sortedNodup_ext (sliceSet_sorted ws' (min toOrd.val hi) hi)
          (filterGe_sorted toOrd.val (sliceSet_sorted words lo hi))
        intro x
        rw [mem_sliceSet ws' (min toOrd.val hi) hi x hinv'.1, mem_filterGe, mem_sliceSet words lo hi x hinv.1]
        by_cases hx : toOrd.val ≤ x ∧ x < hi
        · rw [hlen', hbits' ((x / 64) % words.length) (by rw [hlen']; exact Nat.mod_lt _ hinv.1) (x % 64) (Nat.mod_lt _ (by decide))]
          have hnot_ex : ¬ (∃ ord, lo ≤ ord ∧ ord < toOrd.val ∧ (ord / 64) % words.length = (x / 64) % words.length ∧ ord % 64 = x % 64) := by
            rintro ⟨ord, ho1, ho2, how, hob⟩
            have heq := no_alias_after_wrap hinv.1 hinv.2.2.2.1 ho1 (by omega) (by omega) hx.2 how hob
            omega
          simp [hx, show min toOrd.val hi ≤ x by omega, show lo ≤ x by omega, hnot_ex]
        · by_cases hlt_hi : x < hi
          · simp [hlt_hi, show ¬ toOrd.val ≤ x by omega]
          · simp [hlt_hi]
      · rw [← slicePopcount_eq_card ws' (min toOrd.val hi) hi hinv',
          ← slicePopcount_eq_card words lo hi hinv]
        exact hsum'

set_option maxHeartbeats 800000 in
theorem ring_close_prefix_refines (words : Slice U64) (baseOrd limitOrd : U64)
    (hinv : RingInv words baseOrd.val limitOrd.val) :
    ∃ newBase words1, ring_close_prefix words baseOrd limitOrd = ok (newBase, words1) ∧
      words1.length = words.length ∧
      (newBase.val, sliceSet words1 newBase.val limitOrd.val) =
        closePrefix baseOrd.val limitOrd.val (sliceSet words baseOrd.val limitOrd.val) ∧
      RingInv words1 newBase.val limitOrd.val := by
  unfold ring_close_prefix
  have hb : core.slice.Slice.is_empty words = ok false := by
    simp [core.slice.Slice.is_empty, show words.length ≠ 0 by have := hinv.1; omega]
  have hcnt : (UScalar.cast .U64 (Slice.len words)).val = words.length := by
    rw [UScalar.cast_val_eq, Slice.len_val, UScalarTy.U64_numBits_eq]
    have := hinv.2.1; exact Nat.mod_eq_of_lt (by omega)
  simp only [hb, bind_ok, Bool.false_eq_true, ↓reduceIte, lift]
  set cp := closePrefix baseOrd.val limitOrd.val (sliceSet words baseOrd.val limitOrd.val)
  have hcp := closePrefix_spec baseOrd.val limitOrd.val (sliceSet words baseOrd.val limitOrd.val)
    (sliceSet_sorted words baseOrd.val limitOrd.val) hinv.2.2.1
  -- Loop invariant: `cur` advances from `baseOrd` toward `cp.1`, clearing `[baseOrd, cur)`,
  -- and stops when `cur = cp.1` (setting `done1 = true` or reaching `limitOrd`).
  have hloop : ∀ k (ws : Slice U64) (cur : U64) (done1 : Bool),
      (if done1 then 0 else limitOrd.val - cur.val + 1) = k →
      baseOrd.val ≤ cur.val → cur.val ≤ cp.1 →
      (done1 = true → cur.val = cp.1) →
      ws.length = words.length →
      RingInv ws cur.val limitOrd.val →
      (∀ x, cur.val ≤ x → x < limitOrd.val →
        mem x (sliceSet ws cur.val limitOrd.val) = mem x (sliceSet words baseOrd.val limitOrd.val)) →
      ∃ newBase ws', ring_close_prefix_loop ws limitOrd (UScalar.cast .U64 (Slice.len words)) cur done1 =
          ok (newBase, ws') ∧
        ws'.length = words.length ∧
        newBase.val = cp.1 ∧
        RingInv ws' cp.1 limitOrd.val ∧
        sliceSet ws' cp.1 limitOrd.val = cp.2 := by
    intro k
    refine Nat.strongRecOn k fun k ih ws cur done1 hk hbc hccp hdone hwl hwi hagree => ?_
    cases done1 with
    | true =>
      rw [ring_close_prefix_loop]
      have hce : cur.val = cp.1 := hdone rfl
      simp only [↓reduceIte]
      refine ⟨cur, ws, rfl, hwl, hce, by rw [← hce]; exact hwi, ?_⟩
      apply sortedNodup_ext (sliceSet_sorted ws cp.1 limitOrd.val) hcp.2.2.2.2.1
      intro x
      rw [hcp.2.2.2.2.2 x]
      by_cases hxr : cp.1 ≤ x ∧ x < limitOrd.val
      · rw [← hce, hagree x (by omega) hxr.2]; simp only [hxr.1, hce, decide_true, Bool.true_and]
      · rw [mem_sliceSet ws cp.1 limitOrd.val x (by have := hinv.1; omega),
          mem_sliceSet words baseOrd.val limitOrd.val x hinv.1]
        by_cases hlt_l : x < limitOrd.val
        · have hnot_cp : ¬ cp.1 ≤ x := by omega
          have hnot_cp' : ¬ (closePrefix baseOrd.val limitOrd.val (sliceSet words baseOrd.val limitOrd.val)).1 ≤ x := hnot_cp
          simp [hlt_l, hnot_cp, hnot_cp']
        · simp [hlt_l]
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at hk
      by_cases hlt : cur.val < limitOrd.val
      · have hlt' : cur < limitOrd := by rw [UScalar.lt_equiv]; exact hlt
        rw [ring_close_prefix_loop]
        obtain ⟨q, w, hq, hw, hcnt', hwusz, hwlt, hb32, hblt⟩ := ord_index_math ws cur hwi.1 hwi.2.1
        have hcast_eq : UScalar.cast .U64 (Slice.len words) = UScalar.cast .U64 (Slice.len ws) :=
          (UScalar.eq_equiv _ _).mpr (by rw [hcnt, hcnt', hwl])
        rw [← hcast_eq] at hw
        obtain ⟨word, hidx, vidx⟩ := success (Slice.index_usize_spec ws (UScalar.cast .Usize w) hwlt)
        obtain ⟨shifted, hsh, bsh⟩ := success (U64.ShiftRight_spec word (UScalar.cast .U32 (cur &&& 63#u64)) hblt)
        obtain ⟨avail, havail, vavail, _⟩ := success (U64.sub_spec (x := limitOrd) (y := cur) (by omega))
        have hbit64 : (UScalar.cast .U64 (UScalar.cast .U32 (cur &&& 63#u64))).val = cur.val % 64 := by
          rw [UScalar.cast_val_eq, hb32, UScalarTy.U64_numBits_eq]; exact Nat.mod_eq_of_lt (by omega)
        obtain ⟨inw, hinw, vinw, _⟩ := success (U64.sub_spec
          (x := 64#u64) (y := UScalar.cast .U64 (UScalar.cast .U32 (cur &&& 63#u64))) (by rw [hbit64]; change _ ≤ 64; omega))
        rw [hbit64, show (64#u64).val = 64 from rfl] at vinw
        set capU := if avail < inw then avail else inw
        have hcap_ite : (if avail < inw then ok avail else ok inw) = ok capU := by
          dsimp only [capU]; split <;> rfl
        have vcap : capU.val = min (limitOrd.val - cur.val) (64 - cur.val % 64) := by
          dsimp only [capU]; split
          · rename_i h; rw [UScalar.lt_equiv, vavail, vinw] at h; rw [vavail, Nat.min_eq_left (Nat.le_of_lt h)]
          · rename_i h; rw [UScalar.lt_equiv, vavail, vinw] at h; rw [vinw, Nat.min_eq_right (by omega)]
        obtain ⟨run32, hrun32, hrun_le, hrun_ones, hrun_zero⟩ := cto64_spec shifted
        have vrun : (UScalar.cast .U64 run32).val = run32.val := by
          rw [UScalar.cast_val_eq, UScalarTy.U64_numBits_eq]; exact Nat.mod_eq_of_lt (by omega)
        set advU := if UScalar.cast .U64 run32 < capU then UScalar.cast .U64 run32 else capU
        have hadv_ite : (if UScalar.cast .U64 run32 < capU then ok (UScalar.cast .U64 run32) else ok capU) = ok advU := by
          dsimp only [advU]; split <;> rfl
        have vadv : advU.val = min run32.val capU.val := by
          dsimp only [advU]; split
          · rename_i h; rw [UScalar.lt_equiv, vrun] at h; rw [vrun, Nat.min_eq_left (Nat.le_of_lt h)]
          · rename_i h; rw [UScalar.lt_equiv, vrun] at h; exact (Nat.min_eq_right (by omega)).symm
        have hword : word.val = wordVal ws ((cur.val / 64) % ws.length) :=
          vidx ▸ wordVal_eq_getElem ws hwlt hwusz
        have hsh_mem : ∀ j < capU.val,
            bitAt shifted.val j = mem (cur.val + j) (sliceSet words baseOrd.val limitOrd.val) := by
          intro j hj
          have hlt_lim : cur.val + j < limitOrd.val := by rw [vcap] at hj; omega
          have hsum64 : cur.val % 64 + j < 64 := by rw [vcap] at hj; omega
          have hdiv : (cur.val + j) / 64 = cur.val / 64 := by omega
          have hmod : (cur.val + j) % 64 = cur.val % 64 + j := by omega
          have vs : shifted.val = word.val / 2 ^ (cur.val % 64) := by
            rw [bsh.1, hb32, Nat.shiftRight_eq_div_pow]
          rw [← hagree (cur.val + j) (by omega) hlt_lim, mem_sliceSet ws cur.val limitOrd.val _ hwi.1]
          simp only [show cur.val ≤ cur.val + j by omega, hlt_lim, and_self, decide_true, Bool.true_and,
            hdiv, hmod]
          unfold bitAt sliceBit
          rw [vs, Nat.div_div_eq_div_mul, ← Nat.pow_add, hword]; rfl
        have hadv_le_cp : cur.val + advU.val ≤ cp.1 := by
          by_contra hgt
          have hlt_lim : cp.1 < limitOrd.val := by have := hcp.2.1; omega
          have hcp_f := hcp.2.2.2.1 hlt_lim
          set j := cp.1 - cur.val
          have hj_adv : j < advU.val := by omega
          have hj_cap : j < capU.val := by rw [vadv] at hj_adv; omega
          have hj_run : j < run32.val := by rw [vadv] at hj_adv; omega
          have h1 := hrun_ones j hj_run
          rw [hsh_mem j hj_cap, show cur.val + j = cp.1 by omega, hcp_f] at h1
          simp at h1
        have hadv_stop : advU.val < capU.val → cur.val + advU.val = cp.1 := by
          intro hlt_cap
          have hrun_eq : advU.val = run32.val := by rw [vadv] at hlt_cap ⊢; omega
          have hrun_lt64 : run32.val < 64 := by rw [vcap] at hlt_cap; omega
          have h0 := hrun_zero hrun_lt64
          rw [hsh_mem run32.val (by omega)] at h0
          by_contra hne
          have hlt_cp : cur.val + run32.val < cp.1 := by omega
          have h1 := hcp.2.2.1 (cur.val + run32.val) ⟨by omega, hlt_cp⟩
          rw [h1] at h0; simp at h0
        simp only [Bool.false_eq_true, ↓reduceIte, hlt', lift, hq, hw, hidx, hsh, havail, hinw,
          hcap_ite, hrun32, hadv_ite, bind_ok]
        by_cases hadv0 : advU = 0#u64
        · have vadv0 : advU.val = 0 := by rw [hadv0]; rfl
          have hce : cur.val = cp.1 := by
            have := hadv_stop (by rw [vadv0, vcap]; omega); omega
          simp only [hadv0, ↓reduceIte]
          exact ih 0 (by omega) ws cur true rfl hbc hccp (fun _ => hce) hwl hwi hagree
        · have vadv_pos : 1 ≤ advU.val := by
            have : advU.val ≠ 0 := fun h => hadv0 ((UScalar.eq_equiv advU 0#u64).mpr h); omega
          simp only [hadv0, ↓reduceIte]
          obtain ⟨mask, hmask, hmbits⟩ := range_mask_spec (cur.val % 64) advU.val
            (Nat.mod_lt _ (by decide)) vadv_pos (by rw [vadv, vcap]; omega)
            (UScalar.cast .U32 (cur &&& 63#u64)) advU hb32 rfl
          obtain ⟨_, back, hmut, _, vmut⟩ := slice_index_mut_ok ws (UScalar.cast .Usize w) hwlt
          obtain ⟨cur1, hcur1, vcur1⟩ := success (U64.add_spec (x := cur) (y := advU) (by
            have := u64_val_lt limitOrd; rw [U64.max_eq, vadv, vcap]; omega))
          have hlen1 : (back (word &&& (~~~ mask))).length = ws.length := (vmut _).1
          have hval1 : (back (word &&& (~~~ mask))).val = ws.val.set (UScalar.cast .Usize w).val (word &&& (~~~ mask)) := (vmut _).2
          simp only [hmask, hmut, hcur1, bind_ok]
          change ∃ newBase ws',
            (if advU < inw
             then ring_close_prefix_loop (back (word &&& (~~~ mask))) limitOrd (UScalar.cast .U64 (Slice.len words)) cur1 true
             else ring_close_prefix_loop (back (word &&& (~~~ mask))) limitOrd (UScalar.cast .U64 (Slice.len words)) cur1 false) =
              ok (newBase, ws') ∧
            ws'.length = words.length ∧ newBase.val = cp.1 ∧
            RingInv ws' cp.1 limitOrd.val ∧ sliceSet ws' cp.1 limitOrd.val = cp.2
          generalize back (word &&& (~~~ mask)) = ws1 at hlen1 hval1 ⊢
          have hws1_bits : ∀ wi < ws1.length, ∀ bi < 64, sliceBit ws1 wi bi =
              if wi = (cur.val / 64) % ws.length ∧ cur.val % 64 ≤ bi ∧ bi < cur.val % 64 + advU.val then false
              else sliceBit ws wi bi := by
            intro wi hwi' bi hbi
            unfold sliceBit
            rw [wordVal_of_set ws ws1 (UScalar.cast .Usize w).val (word &&& (~~~ mask)) hval1 wi (by omega)]
            by_cases hweq : (UScalar.cast .Usize w).val = wi
            · simp only [hweq, ↓reduceIte]
              have hword_w : word.val = wordVal ws wi := vidx ▸ wordVal_eq_getElem ws hwlt hweq
              rw [bitAt_and word (~~~ mask) bi hbi, bitAt_not mask bi hbi, hmbits bi hbi, hword_w]
              have hwe : wi = (cur.val / 64) % ws.length := by rw [← hweq, hwusz]
              by_cases hbr : cur.val % 64 ≤ bi ∧ bi < cur.val % 64 + advU.val <;> simp [hwe, hbr]
            · have hwn : wi ≠ (cur.val / 64) % ws.length := by intro he; apply hweq; rw [hwusz]; exact he.symm
              rw [ite_eq_right (fun h => absurd h hweq), ite_eq_right (fun h => absurd h.1 hwn)]
          have hwi1 : RingInv ws1 cur1.val limitOrd.val := by
            have := hwi.1; have := hwi.2.1; have := hwi.2.2.2.1
            refine ⟨by omega, by omega, by rw [vcur1, vadv, vcap]; omega, by omega,
              fun wi hwi' bi hbi hset => ?_⟩
            rw [hws1_bits wi hwi' bi hbi] at hset
            by_cases hc : wi = (cur.val / 64) % ws.length ∧ cur.val % 64 ≤ bi ∧ bi < cur.val % 64 + advU.val
            · simp [hc] at hset
            · simp only [hc, ↓reduceIte] at hset
              obtain ⟨ord, ho1, ho2, how, hob⟩ := hwi.2.2.2.2 wi (by omega) bi hbi hset
              have hge1 : cur1.val ≤ ord := by
                by_contra hlt1
                have hdiv : ord / 64 = cur.val / 64 := by rw [vcur1, vadv, vcap] at hlt1; omega
                have hbr : cur.val % 64 ≤ bi ∧ bi < cur.val % 64 + advU.val := by rw [vcur1] at hlt1; omega
                exact hc ⟨by rw [← how, hdiv], hbr⟩
              exact ⟨ord, hge1, ho2, by rw [hlen1]; exact how, hob⟩
          have hagree1 : ∀ x, cur1.val ≤ x → x < limitOrd.val →
              mem x (sliceSet ws1 cur1.val limitOrd.val) = mem x (sliceSet words baseOrd.val limitOrd.val) := by
            intro x hx1 hx2
            have hcur_le_cur1 : cur.val ≤ cur1.val := by rw [vcur1]; exact Nat.le_add_right _ _
            have hx_cur : cur.val ≤ x := Nat.le_trans hcur_le_cur1 hx1
            have hmod_w : (x / 64) % ws.length < ws1.length := by rw [hlen1]; exact Nat.mod_lt _ hwi.1
            have hmod_64 : x % 64 < 64 := Nat.mod_lt _ (by decide)
            have hnot_c : ¬ ((x / 64) % ws.length = (cur.val / 64) % ws.length ∧
                cur.val % 64 ≤ x % 64 ∧ x % 64 < cur.val % 64 + advU.val) := by
              rintro ⟨hwe, hb1, hb2⟩
              let ord := cur.val + (x % 64 - cur.val % 64)
              have ho_div : ord / 64 = cur.val / 64 := by rw [vadv, vcap] at hb2; omega
              have ho_mod : ord % 64 = x % 64 := by rw [vadv, vcap] at hb2; omega
              have ho_lt : ord < limitOrd.val := by rw [vadv, vcap] at hb2; omega
              have heq := no_alias_after_wrap hwi.1 hwi.2.2.2.1 hx_cur hx2
                (Nat.le_add_right _ _) ho_lt
                (hwe.trans (congrArg (· % ws.length) ho_div.symm)) ho_mod.symm
              have : ord < cur1.val := by rw [vcur1]; omega
              omega
            rw [← hagree x hx_cur hx2, mem_sliceSet ws1 cur1.val limitOrd.val x hwi1.1,
              mem_sliceSet ws cur.val limitOrd.val x hwi.1, hlen1,
              hws1_bits ((x / 64) % ws.length) hmod_w (x % 64) hmod_64, ite_eq_right (fun h => absurd h hnot_c)]
            simp only [hx1, hx2, hx_cur, and_self, decide_true]
          by_cases hlt_inw : advU < inw
          · simp only [hlt_inw, ↓reduceIte]
            have hce1 : cur1.val = cp.1 := by
              by_cases hlt_cap : advU.val < capU.val
              · rw [vcur1]; exact hadv_stop hlt_cap
              · have hlim_eq : cur1.val = limitOrd.val := by
                  rw [UScalar.lt_equiv, vinw] at hlt_inw
                  rw [vcap] at hlt_cap
                  rw [vcur1]; omega
                have hcp_le : cp.1 ≤ limitOrd.val := hcp.2.1; omega
            exact ih 0 (by omega) ws1 cur1 true rfl (by omega) (by omega) (fun _ => hce1) (by omega) hwi1 hagree1
          · simp only [hlt_inw, ↓reduceIte]
            exact ih (limitOrd.val - cur1.val + 1) (by rw [vcur1]; omega) ws1 cur1 false rfl
              (by omega) (by omega) (fun h => by cases h) (by omega) hwi1 hagree1
      · rw [ring_close_prefix_loop]
        have hcl : cur.val = limitOrd.val := by have := hwi.2.2.1; omega
        have hcp_le : cp.1 ≤ limitOrd.val := hcp.2.1
        have hce : cur.val = cp.1 := by omega
        have hnot : ¬ cur < limitOrd := by rw [UScalar.lt_equiv]; omega
        simp only [Bool.false_eq_true, ↓reduceIte, hnot]
        refine ⟨cur, ws, rfl, hwl, hce, by rw [← hce]; exact hwi, ?_⟩
        apply sortedNodup_ext (sliceSet_sorted ws cp.1 limitOrd.val) hcp.2.2.2.2.1
        intro x
        rw [hcp.2.2.2.2.2 x, mem_sliceSet ws cp.1 limitOrd.val x (by have := hinv.1; omega),
          mem_sliceSet words baseOrd.val limitOrd.val x hinv.1]
        have hcp_lim : cp.1 = limitOrd.val := by omega
        have hcp_lim' : (closePrefix baseOrd.val limitOrd.val (sliceSet words baseOrd.val limitOrd.val)).1 = limitOrd.val := hcp_lim
        by_cases hlt_l : x < limitOrd.val
        · simp [hcp_lim, hcp_lim', hlt_l, show ¬ limitOrd.val ≤ x by omega]
        · simp [hcp_lim, hcp_lim', hlt_l]
  obtain ⟨nb, ws', hrun, hlen', hnb, hinv', hset'⟩ :=
    hloop (limitOrd.val - baseOrd.val + 1) words baseOrd false rfl (Nat.le_refl _) hcp.1
      (fun h => by cases h) rfl hinv (fun _ _ _ => rfl)
  refine ⟨nb, ws', hrun, hlen', ?_, by rw [hnb]; exact hinv'⟩
  rw [hnb, hset']

/-! ## Disjointness helper, `RingInv` weakening, `ring_or_sack`, and `ring_fill_unacked` -/

theorem RingInv.weaken_lo {ws : Slice U64} {lo lo' hi : Nat}
    (hinv : RingInv ws lo hi) (hlo : lo' ≤ lo) (hspan : hi - lo' ≤ ws.length * 64) :
    RingInv ws lo' hi :=
  ⟨hinv.1, hinv.2.1, Nat.le_trans hlo hinv.2.2.1, hspan, fun w hw b hb hset =>
    let ⟨ord, h1, h2, h3, h4⟩ := hinv.2.2.2.2 w hw b hb hset
    ⟨ord, Nat.le_trans hlo h1, h2, h3, h4⟩⟩

theorem sliceSet_weaken_lo {ws : Slice U64} {lo lo' hi : Nat}
    (hinv : RingInv ws lo hi) (hlo : lo' ≤ lo) (hspan : hi - lo' ≤ ws.length * 64) :
    sliceSet ws lo' hi = sliceSet ws lo hi := by
  apply sortedNodup_ext (sliceSet_sorted ws lo' hi) (sliceSet_sorted ws lo hi)
  intro x
  rw [mem_sliceSet ws lo' hi x hinv.1, mem_sliceSet ws lo hi x hinv.1]
  by_cases hxr : lo ≤ x ∧ x < hi
  · simp [hxr, show lo' ≤ x by omega]
  · by_cases hxr' : lo' ≤ x ∧ x < hi
    · cases hs : sliceBit ws ((x / 64) % ws.length) (x % 64)
      · simp [hxr']
      · obtain ⟨ord, ho1, ho2, how, hob⟩ := hinv.2.2.2.2 _ (Nat.mod_lt _ hinv.1) _ (Nat.mod_lt _ (by decide)) hs
        have heq := no_alias_after_wrap hinv.1 hspan hxr'.1 hxr'.2 (Nat.le_trans hlo ho1) ho2 how.symm hob.symm
        omega
    · simp [hxr, hxr']

theorem sliceSet_disjoint_of_SliceDisjoint {a b : Slice U64} {lo hi : Nat}
    (ha : RingInv a lo hi) (hd : SliceDisjoint a b) :
    ∀ x, mem x (sliceSet a lo hi) = true → mem x (sliceSet b lo hi) = false := by
  intro x hma
  rw [mem_sliceSet a lo hi x ha.1] at hma
  rw [mem_sliceSet b lo hi x (by rw [← hd.1]; exact ha.1)]
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hma
  have hdis := hd.2 ((x / 64) % a.length) (Nat.mod_lt _ ha.1) (x % 64) (Nat.mod_lt _ (by decide))
  rw [hma.2, Bool.true_and] at hdis
  have hbf : sliceBit b ((x / 64) % a.length) (x % 64) = false := by
    cases h : sliceBit b ((x / 64) % a.length) (x % 64) <;> simp_all
  rw [← hd.1, hbf]; simp

private theorem popcountNat_split_mask (m : Nat) (hm : m ≤ 64) (word mask : U64) :
    popcountNat m word.val =
      popcountNat m (word &&& (~~~ mask)).val + popcountNat m (word &&& mask).val := by
  induction m with
  | zero => simp [popcountNat]
  | succ m ih =>
    unfold popcountNat
    rw [ih (by omega), bitAt_and word (~~~ mask) m (by omega),
      bitAt_not mask m (by omega), bitAt_and word mask m (by omega)]
    cases bitAt word.val m <;> cases bitAt mask.val m <;> simp <;> omega

private theorem popcountNat_or_disjoint (m : Nat) (hm : m ≤ 64) (a b : U64)
    (hdisj : ∀ j < m, !(bitAt a.val j && bitAt b.val j) = true) :
    popcountNat m (a ||| b).val = popcountNat m a.val + popcountNat m b.val := by
  induction m with
  | zero => simp [popcountNat]
  | succ m ih =>
    unfold popcountNat
    rw [ih (by omega) (fun j hj => hdisj j (Nat.lt_succ_of_lt hj)), bitAt_or a b m (by omega)]
    have hd := hdisj m (Nat.lt_succ_self m)
    cases h1 : bitAt a.val m <;> cases h2 : bitAt b.val m <;> simp [h1, h2] at hd ⊢ <;> omega

private theorem slicePopcount_set_word (ws : Slice U64) (idx : Nat) (hidx : idx < ws.length)
    (ws1 : Slice U64) (newW : U64) (hval : ws1.val = ws.val.set idx newW) :
    slicePopcount ws1 + popcountNat 64 (ws.val[idx]'hidx).val =
      slicePopcount ws + popcountNat 64 newW.val := by
  have haux : ∀ (l : List U64) (i : Nat) (hi : i < l.length),
      (l.set i newW).foldl (fun acc x => acc + popcountNat 64 x.val) 0 + popcountNat 64 l[i].val =
        l.foldl (fun acc x => acc + popcountNat 64 x.val) 0 + popcountNat 64 newW.val := by
    intro l; induction l with
    | nil => intro _ hi; simp at hi
    | cons a rest ih =>
      intro i hi; cases i with
      | zero =>
        simp only [List.set_cons_zero, List.getElem_cons_zero]
        rw [foldl_popcount_cons newW rest, foldl_popcount_cons a rest]; omega
      | succ i' =>
        simp only [List.set_cons_succ, List.getElem_cons_succ]
        rw [foldl_popcount_cons a (rest.set i' newW), foldl_popcount_cons a rest]
        have := ih i' (by simpa using hi); omega
  unfold slicePopcount; rw [hval]; exact haux ws.val idx hidx

private theorem word_popcount_le_slicePopcount (ws : Slice U64) (idx : Nat) (hidx : idx < ws.length) :
    popcountNat 64 (ws.val[idx]'hidx).val ≤ slicePopcount ws := by
  have haux : ∀ (l : List U64) (i : Nat) (hi : i < l.length),
      popcountNat 64 l[i].val ≤ l.foldl (fun acc x => acc + popcountNat 64 x.val) 0 := by
    intro l; induction l with
    | nil => intro _ hi; simp at hi
    | cons a rest ih =>
      intro i hi; rw [foldl_popcount_cons a rest]
      cases i with
      | zero => simp
      | succ i' =>
        simp only [List.getElem_cons_succ]
        have := ih i' (by simpa using hi); omega
  exact haux ws.val idx hidx

/-- Single-word mask step used twice inside `ring_or_sack`. -/
private theorem word_mask_or_clear_step (acked repairs : Slice U64) (rc : U32)
    (w : Usize) (mask : U64)
    (hw : w.val < acked.length) (hlen : acked.length = repairs.length)
    (hrc : rc.val = slicePopcount repairs)
    (acked1 repairs1 : Slice U64)
    (ha1 : acked1.val = acked.val.set w.val ((acked.val[w.val]'hw) ||| mask))
    (hr1 : repairs1.val = repairs.val.set w.val ((repairs.val[w.val]'(by change w.val < repairs.length; rw [← hlen]; exact hw)) &&& (~~~ mask))) :
    acked1.length = acked.length ∧
    repairs1.length = repairs.length ∧
    popcountNat 64 ((repairs.val[w.val]'(by change w.val < repairs.length; rw [← hlen]; exact hw)) &&& mask).val ≤ rc.val ∧
    rc.val - popcountNat 64 ((repairs.val[w.val]'(by change w.val < repairs.length; rw [← hlen]; exact hw)) &&& mask).val = slicePopcount repairs1 ∧
    (∀ wi < acked1.length, ∀ bi < 64, sliceBit acked1 wi bi =
      if wi = w.val ∧ bitAt mask.val bi = true then true else sliceBit acked wi bi) ∧
    (∀ wi < repairs1.length, ∀ bi < 64, sliceBit repairs1 wi bi =
      if wi = w.val ∧ bitAt mask.val bi = true then false else sliceBit repairs wi bi) := by
  have hw_r : w.val < repairs.length := by rw [← hlen]; exact hw
  have hlena : acked1.length = acked.length := by simp [Slice.length, ha1]
  have hlenr : repairs1.length = repairs.length := by simp [Slice.length, hr1]
  have hsplit := popcountNat_split_mask 64 (Nat.le_refl 64) (repairs.val[w.val]'hw_r) mask
  have hle_w := word_popcount_le_slicePopcount repairs w.val hw_r
  have hset_r := slicePopcount_set_word repairs w.val hw_r repairs1
    ((repairs.val[w.val]'hw_r) &&& (~~~ mask)) hr1
  refine ⟨hlena, hlenr, by omega, by omega, ?_, ?_⟩
  · intro wi hwi bi hbi
    unfold sliceBit
    rw [wordVal_of_set acked acked1 w.val ((acked.val[w.val]'hw) ||| mask) ha1 wi (by omega)]
    by_cases hweq : w.val = wi
    · subst hweq; simp only [↓reduceIte]
      rw [bitAt_or _ mask bi hbi, wordVal_eq_getElem acked hw rfl]
      cases bitAt mask.val bi <;> simp
    · have hwn : wi ≠ w.val := Ne.symm hweq; simp [hweq, hwn]
  · intro wi hwi bi hbi
    unfold sliceBit
    rw [wordVal_of_set repairs repairs1 w.val ((repairs.val[w.val]'hw_r) &&& (~~~ mask)) hr1 wi (by omega)]
    by_cases hweq : w.val = wi
    · subst hweq; simp only [↓reduceIte]
      rw [bitAt_and _ (~~~ mask) bi hbi, bitAt_not mask bi hbi, wordVal_eq_getElem repairs hw_r rfl]
      cases bitAt mask.val bi <;> simp
    · have hwn : wi ≠ w.val := Ne.symm hweq; simp [hweq, hwn]

set_option maxHeartbeats 800000 in
open Classical in
theorem ring_or_sack_refines (acked repairs : Slice U64) (repairCount : U32)
    (sackBase sackBitmap unaOrd highOrd : U64)
    (ha : RingInv acked unaOrd.val highOrd.val)
    (hr : RingInv repairs unaOrd.val highOrd.val)
    (hdisj : SliceDisjoint acked repairs)
    (hrc : repairCount.val = (sliceSet repairs unaOrd.val highOrd.val).length) :
    ∃ acked1 repairs1 rc1,
      ring_or_sack acked repairs repairCount sackBase sackBitmap unaOrd highOrd = ok (acked1, repairs1, rc1) ∧
      acked1.length = acked.length ∧
      repairs1.length = repairs.length ∧
      RingInv acked1 unaOrd.val highOrd.val ∧
      RingInv repairs1 unaOrd.val highOrd.val ∧
      SliceDisjoint acked1 repairs1 ∧
      sliceSet acked1 unaOrd.val highOrd.val =
        unionOrd (sliceSet acked unaOrd.val highOrd.val)
          ((decodeSackBits sackBase.val sackBitmap.val).filter (fun x => decide (unaOrd.val ≤ x ∧ x < highOrd.val))) ∧
      sliceSet repairs1 unaOrd.val highOrd.val =
        diffOrd (sliceSet repairs unaOrd.val highOrd.val)
          ((decodeSackBits sackBase.val sackBitmap.val).filter (fun x => decide (unaOrd.val ≤ x ∧ x < highOrd.val))) ∧
      rc1.val = (sliceSet repairs1 unaOrd.val highOrd.val).length := by
  set S := (decodeSackBits sackBase.val sackBitmap.val).filter (fun x => decide (unaOrd.val ≤ x ∧ x < highOrd.val))
  have hS_sorted : isSortedNodup S = true := by
    rw [isSortedNodup_iff_pairwise]
    exact ((isSortedNodup_iff_pairwise _).mp (decodeSackBits_sorted sackBase.val sackBitmap.val)).filter _
  have hS_mem : ∀ x, mem x S = true ↔
      unaOrd.val ≤ x ∧ x < highOrd.val ∧ sackBase.val ≤ x ∧ x < sackBase.val + 64 ∧
      bitAt sackBitmap.val (x - sackBase.val) = true := by
    intro x
    rw [mem_iff_in, List.mem_filter, ← mem_iff_in, mem_decodeSackBits]
    simp only [decide_eq_true_eq, bitAt]
    constructor
    · rintro ⟨⟨h3, h4, h5⟩, h1, h2⟩; exact ⟨h1, h2, h3, h4, by simp [h5]⟩
    · rintro ⟨h1, h2, h3, h4, h5⟩; exact ⟨⟨h3, h4, by simpa using h5⟩, h1, h2⟩
  -- Helper for all early-exit paths where `S = []`:
  have hnoop : (∀ x, mem x S = false) →
      acked.length = acked.length ∧ repairs.length = repairs.length ∧
      RingInv acked unaOrd.val highOrd.val ∧ RingInv repairs unaOrd.val highOrd.val ∧
      SliceDisjoint acked repairs ∧
      sliceSet acked unaOrd.val highOrd.val = unionOrd (sliceSet acked unaOrd.val highOrd.val) S ∧
      sliceSet repairs unaOrd.val highOrd.val = diffOrd (sliceSet repairs unaOrd.val highOrd.val) S ∧
      repairCount.val = (sliceSet repairs unaOrd.val highOrd.val).length := by
    intro hempty
    refine ⟨rfl, rfl, ha, hr, hdisj, ?_, ?_, hrc⟩
    · apply sortedNodup_ext (sliceSet_sorted _ _ _) (unionOrd_sorted (sliceSet_sorted _ _ _) hS_sorted)
      intro x; rw [mem_unionOrd, hempty x]; simp
    · apply sortedNodup_ext (sliceSet_sorted _ _ _) (diffOrd_sorted (sliceSet_sorted _ _ _) hS_sorted)
      intro x; rw [mem_diffOrd x (sliceSet_sorted _ _ _) hS_sorted, hempty x]; simp
  unfold ring_or_sack
  have hb : core.slice.Slice.is_empty acked = ok false := by
    simp [core.slice.Slice.is_empty, show acked.length ≠ 0 by have := ha.1; omega]
  have hne_len : (Slice.len acked != Slice.len repairs) = false := by
    simp [UScalar.eq_equiv, hdisj.1]
  simp only [hb, bind_ok, Bool.false_eq_true, ↓reduceIte, hne_len]
  by_cases hbm0 : sackBitmap = 0#u64
  · simp only [hbm0, ↓reduceIte]
    refine ⟨acked, repairs, repairCount, rfl, hnoop fun x => ?_⟩
    cases hm : mem x S
    · rfl
    · have := ((hS_mem x).mp hm).2.2.2.2; rw [hbm0] at this; simp [bitAt] at this
  · simp only [hbm0, ↓reduceIte, UScalar.le_equiv, ge_iff_le]
    by_cases hhi : highOrd.val ≤ unaOrd.val
    · simp only [hhi, ↓reduceIte]
      refine ⟨acked, repairs, repairCount, rfl, hnoop fun x => ?_⟩
      cases hm : mem x S
      · rfl
      · have := (hS_mem x).mp hm; omega
    · simp only [hhi, ↓reduceIte]
      by_cases hsb : highOrd.val ≤ sackBase.val
      · simp only [hsb, ↓reduceIte]
        refine ⟨acked, repairs, repairCount, rfl, hnoop fun x => ?_⟩
        cases hm : mem x S
        · rfl
        · have := (hS_mem x).mp hm; omega
      · simp only [hsb, ↓reduceIte]
        have hskip_res : ∃ skipU : U64,
            (if sackBase < unaOrd then unaOrd - sackBase else ok 0#u64) = ok skipU ∧
            skipU.val = unaOrd.val - sackBase.val := by
          by_cases hlt : sackBase.val < unaOrd.val
          · have hlt' : sackBase < unaOrd := by rw [UScalar.lt_equiv]; exact hlt
            obtain ⟨d, hd, vd, _⟩ := success (U64.sub_spec (x := unaOrd) (y := sackBase) (by omega))
            exact ⟨d, by simp [hlt', hd], vd⟩
          · have hnot : ¬ sackBase < unaOrd := by rw [UScalar.lt_equiv]; omega
            exact ⟨0#u64, by simp [hnot], by rw [show (0#u64).val = 0 from rfl]; omega⟩
        obtain ⟨skipU, hskip_run, vskip⟩ := hskip_res
        simp only [hskip_run, bind_ok, vskip, show (64#u64).val = 64 from rfl]
        by_cases hsk64 : 64 ≤ unaOrd.val - sackBase.val
        · simp only [hsk64, ↓reduceIte]
          refine ⟨acked, repairs, repairCount, rfl, hnoop fun x => ?_⟩
          cases hm : mem x S
          · rfl
          · have := (hS_mem x).mp hm; omega
        · simp only [hsk64, ↓reduceIte]
          have hskip_lt : skipU.val < 64 := by omega
          obtain ⟨startU, hstart, vstart⟩ := success (U64.add_spec (x := sackBase) (y := skipU) (by
            have := u64_val_lt highOrd; rw [U64.max_eq]; omega))
          have hstart_eq : startU.val = max sackBase.val unaOrd.val := by rw [vstart, vskip]; omega
          have hsk32 : (UScalar.cast .U32 skipU).val = skipU.val := by
            rw [UScalar.cast_val_eq, UScalarTy.U32_numBits_eq]; exact Nat.mod_eq_of_lt (by omega)
          obtain ⟨shifted, hsh, bsh⟩ := success (U64.ShiftRight_spec sackBitmap (UScalar.cast .U32 skipU) (by omega))
          obtain ⟨avail, havail, vavail, _⟩ := success (U64.sub_spec (x := highOrd) (y := startU) (by omega))
          have hclip_res : ∃ clipped : U64,
              (if avail >= 64#u64 then ok shifted
               else do
                 let i4 ← 1#u64 <<< UScalar.cast .U32 avail
                 let i5 ← i4 - 1#u64
                 ok (shifted &&& i5)) = ok clipped ∧
              ∀ j < 64, bitAt clipped.val j =
                decide (j < avail.val ∧ skipU.val + j < 64 ∧ bitAt sackBitmap.val (skipU.val + j) = true) := by
            have hsh_b : ∀ j < 64, bitAt shifted.val j =
                if skipU.val + j < 64 then bitAt sackBitmap.val (skipU.val + j) else false := by
              intro j hj
              have vs : shifted.val = sackBitmap.val / 2 ^ skipU.val := by
                rw [bsh.1, hsk32, Nat.shiftRight_eq_div_pow]
              unfold bitAt; rw [vs, Nat.div_div_eq_div_mul, ← Nat.pow_add]
              by_cases hsum : skipU.val + j < 64
              · simp [hsum]
              · rw [Nat.div_eq_of_lt (Nat.lt_of_lt_of_le (u64_val_lt sackBitmap) (Nat.pow_le_pow_right (by omega) (by omega)))]
                simp [hsum]
            by_cases hav64 : 64 ≤ avail.val
            · have hav64' : avail ≥ 64#u64 := by rw [ge_iff_le, UScalar.le_equiv, show (64#u64).val = 64 from rfl]; exact hav64
              refine ⟨shifted, by simp [hav64'], fun j hj => ?_⟩
              rw [hsh_b j hj]
              by_cases hsum : skipU.val + j < 64
              · simp [hsum, show j < avail.val by omega]
              · simp [hsum]
            · have hnot : ¬ avail ≥ 64#u64 := by rw [ge_iff_le, UScalar.le_equiv, show (64#u64).val = 64 from rfl]; omega
              have hav32 : (UScalar.cast .U32 avail).val = avail.val := by
                rw [UScalar.cast_val_eq, UScalarTy.U32_numBits_eq]; exact Nat.mod_eq_of_lt (by omega)
              obtain ⟨p2, hp2, vp2, _⟩ := bit_mask_spec (UScalar.cast .U32 avail) (by omega)
              rw [hav32] at vp2
              obtain ⟨m1, hm1, vm1, _⟩ := success (U64.sub_spec (x := p2) (y := 1#u64) (by
                rw [vp2]; change 1 ≤ 2 ^ avail.val; exact Nat.one_le_two_pow))
              rw [vp2, show (1#u64).val = 1 from rfl] at vm1
              refine ⟨shifted &&& m1, by simp [hnot, hp2, hm1], fun j hj => ?_⟩
              rw [bitAt_and shifted m1 j hj, hsh_b j hj]
              have hm1b : bitAt m1.val j = decide (j < avail.val) := by
                unfold bitAt; rw [vm1]
                by_cases hja : j < avail.val
                · have h1 : (2 ^ avail.val - 1) / 2 ^ j = 2 ^ (avail.val - j) - 1 := by
                    have hp : 2 ^ avail.val = 2 ^ j * 2 ^ (avail.val - j) := by
                      rw [← Nat.pow_add, Nat.add_sub_cancel' (Nat.le_of_lt hja)]
                    have hpos : 0 < 2 ^ j := Nat.pow_pos (by decide)
                    have hge1 : 1 ≤ 2 ^ (avail.val - j) := Nat.one_le_two_pow
                    have hlet : 2 ^ j ≤ 2 ^ avail.val := by rw [hp]; exact Nat.le_mul_of_pos_right _ hge1
                    have heq : 2 ^ avail.val - 1 = 2 ^ j * (2 ^ (avail.val - j) - 1) + (2 ^ j - 1) := by
                      rw [Nat.mul_sub, Nat.mul_one, ← hp]; omega
                    rw [heq, Nat.mul_add_div hpos, Nat.div_eq_of_lt (by omega), Nat.add_zero]
                  have hodd : (2 ^ (avail.val - j) - 1) % 2 = 1 := by
                    rw [show avail.val - j = (avail.val - j - 1) + 1 by omega, Nat.pow_succ]
                    have : 1 ≤ 2 ^ (avail.val - j - 1) := Nat.one_le_two_pow; omega
                  rw [h1, hodd]; simp [hja]
                · have hlt_m : 2 ^ avail.val - 1 < 2 ^ j := by
                    have := Nat.pow_le_pow_right (by decide : 0 < 2) (show avail.val ≤ j by omega)
                    have : 1 ≤ 2 ^ avail.val := Nat.one_le_two_pow; omega
                  rw [Nat.div_eq_of_lt hlt_m]; simp [hja]
              rw [hm1b]
              by_cases hja : j < avail.val <;> by_cases hsum : skipU.val + j < 64 <;> simp [hja, hsum]
          obtain ⟨clipped, hclip_run, hclip_bits⟩ := hclip_res
          have hS_eq_clip : ∀ x, mem x S = true ↔
              startU.val ≤ x ∧ x < startU.val + 64 ∧ bitAt clipped.val (x - startU.val) = true := by
            intro x
            rw [hS_mem x]
            constructor
            · rintro ⟨h1, h2, h3, h4, h5⟩
              have hj : x - startU.val < 64 := by omega
              refine ⟨by omega, by omega, ?_⟩
              rw [hclip_bits (x - startU.val) hj]
              have hsum : skipU.val + (x - startU.val) = x - sackBase.val := by omega
              simp [hsum, show x - startU.val < avail.val by omega, show x - sackBase.val < 64 by omega, h5]
            · rintro ⟨h1, h2, h3⟩
              rw [hclip_bits (x - startU.val) (by omega)] at h3
              simp only [decide_eq_true_eq] at h3
              have hsum : skipU.val + (x - startU.val) = x - sackBase.val := by omega
              exact ⟨by omega, by omega, by omega, by omega, by rw [← hsum]; exact h3.2.2⟩
          have hclip_run' :
              (if 64 ≤ avail.val then ok shifted
               else do
                 let i4 ← 1#u64 <<< UScalar.cast .U32 avail
                 let i5 ← i4 - 1#u64
                 ok (shifted &&& i5)) = ok clipped := by
            simpa only [ge_iff_le, UScalar.le_equiv, show (64#u64).val = 64 from rfl] using hclip_run
          simp only [hstart, lift, hsh, havail, hclip_run', bind_ok]
          by_cases hcl0 : clipped = 0#u64
          · simp only [hcl0, ↓reduceIte]
            refine ⟨acked, repairs, repairCount, rfl, hnoop fun x => ?_⟩
            cases hm : mem x S
            · rfl
            · have := ((hS_eq_clip x).mp hm).2.2; rw [hcl0] at this; simp [bitAt] at this
          · simp only [hcl0, ↓reduceIte]
            obtain ⟨q, w0, hq, hw0, hcnt, hw0usz, hw0lt, hb32, hblt⟩ := ord_index_math acked startU ha.1 ha.2.1
            obtain ⟨loMask, hloMask, bloMask⟩ := success (U64.ShiftLeft_spec clipped (UScalar.cast .U32 (startU &&& 63#u64)) hblt)
            have hlo_bits : ∀ b < 64, bitAt loMask.val b =
                if startU.val % 64 ≤ b then bitAt clipped.val (b - startU.val % 64) else false := by
              intro b hb64
              have vlo : loMask.val = (clipped.val * 2 ^ (startU.val % 64)) % 2 ^ 64 := by
                have := bloMask.1; rw [hb32, Nat.shiftLeft_eq, u64_size_eq] at this; exact this
              unfold bitAt; rw [vlo]
              have hmd : ∀ n, (n % 2 ^ 64 / 2 ^ b) % 2 = (n / 2 ^ b) % 2 := by
                intro n
                have h1 : 2 ^ 64 = 2 ^ b * 2 ^ (64 - b) := by rw [← Nat.pow_add, Nat.add_sub_cancel' (Nat.le_of_lt hb64)]
                have h2 : n % (2 ^ b * 2 ^ (64 - b)) / 2 ^ b = (n / 2 ^ b) % 2 ^ (64 - b) := by
                  rw [Nat.mod_mul, Nat.add_comm, Nat.mul_add_div (Nat.pow_pos (by omega)),
                    Nat.div_eq_of_lt (Nat.mod_lt n (Nat.pow_pos (by omega))), Nat.add_zero]
                rw [h1, h2]
                have hd2 : 2 ∣ 2 ^ (64 - b) := by
                  rw [show 64 - b = (63 - b) + 1 by omega, Nat.pow_succ]; exact Nat.dvd_mul_left 2 _
                exact Nat.mod_mod_of_dvd _ hd2
              rw [hmd]
              by_cases hge : startU.val % 64 ≤ b
              · have hdiv : clipped.val * 2 ^ (startU.val % 64) / 2 ^ b = clipped.val / 2 ^ (b - startU.val % 64) := by
                  conv_lhs => rw [show b = startU.val % 64 + (b - startU.val % 64) by omega,
                    Nat.pow_add, Nat.mul_comm clipped.val, Nat.mul_div_mul_left _ _ (Nat.pow_pos (by omega))]
                rw [hdiv]; simp [hge]
              · have hdiv : clipped.val * 2 ^ (startU.val % 64) / 2 ^ b =
                    clipped.val * 2 ^ (startU.val % 64 - b) := by
                  conv_lhs => rw [show startU.val % 64 = b + (startU.val % 64 - b) by omega,
                    Nat.pow_add, ← Nat.mul_assoc, Nat.mul_comm clipped.val (2 ^ b), Nat.mul_assoc,
                    Nat.mul_div_cancel_left _ (Nat.pow_pos (by omega))]
                have hev : 2 ^ (startU.val % 64 - b) % 2 = 0 := by
                  rw [show startU.val % 64 - b = (startU.val % 64 - b - 1) + 1 by omega, Nat.pow_succ]; omega
                rw [hdiv, Nat.mul_mod, hev]; simp [hge]
            -- Step 1: update word `w0` with `loMask`:
            obtain ⟨aw0, haw0, vaw0⟩ := success (Slice.index_usize_spec acked (UScalar.cast .Usize w0) hw0lt)
            obtain ⟨_, backa, hma, _, vma⟩ := slice_index_mut_ok acked (UScalar.cast .Usize w0) hw0lt
            have hw0lt_r : (UScalar.cast .Usize w0).val < repairs.length := by rw [← hdisj.1]; exact hw0lt
            obtain ⟨rw0, hrw0, vrw0⟩ := success (Slice.index_usize_spec repairs (UScalar.cast .Usize w0) hw0lt_r)
            obtain ⟨c0, hc0, vc0⟩ := popcount64_refines (rw0 &&& loMask)
            obtain ⟨_, backr, hmr, _, vmr⟩ := slice_index_mut_ok repairs (UScalar.cast .Usize w0) hw0lt_r
            have ha1_val : (backa (aw0 ||| loMask)).val = acked.val.set (UScalar.cast .Usize w0).val ((acked.val[(UScalar.cast .Usize w0).val]'hw0lt) ||| loMask) := by
              rw [(vma _).2, vaw0]
            have hr1_val : (backr (rw0 &&& (~~~ loMask))).val = repairs.val.set (UScalar.cast .Usize w0).val ((repairs.val[(UScalar.cast .Usize w0).val]'hw0lt_r) &&& (~~~ loMask)) := by
              rw [(vmr _).2, vrw0]
            have hrc_pc : repairCount.val = slicePopcount repairs := by
              rw [hrc, ← slicePopcount_eq_card repairs unaOrd.val highOrd.val hr]
            simp only [hq, hw0, hloMask, haw0, hma, hrw0, hc0, hmr, bind_ok]
            change ∃ acked1 repairs1 rc1,
              (do
                let repair_count1 ← repairCount - c0
                if UScalar.cast .U32 (startU &&& 63#u64) > 0#u32 then
                  let i13 ← 64#u32 - UScalar.cast .U32 (startU &&& 63#u64)
                  let hi_mask ← clipped >>> i13
                  if hi_mask != 0#u64 then
                    let i14 ← UScalar.cast .Usize w0 + 1#usize
                    let w1 ← if i14 = Slice.len (backa (aw0 ||| loMask)) then ok 0#usize else ok i14
                    let i16 ← Slice.index_usize (backa (aw0 ||| loMask)) w1
                    let acked2 ← Slice.update (backa (aw0 ||| loMask)) w1 (i16 ||| hi_mask)
                    let i18 ← Slice.index_usize (backr (rw0 &&& ~~~loMask)) w1
                    let c1 ← popcount64 (i18 &&& hi_mask)
                    let repairs2 ← Slice.update (backr (rw0 &&& ~~~loMask)) w1 (i18 &&& ~~~hi_mask)
                    let repair_count2 ← repair_count1 - c1
                    ok (acked2, repairs2, repair_count2)
                  else ok (backa (aw0 ||| loMask), backr (rw0 &&& ~~~loMask), repair_count1)
                else ok (backa (aw0 ||| loMask), backr (rw0 &&& ~~~loMask), repair_count1)) =
                ok (acked1, repairs1, rc1) ∧
              acked1.length = acked.length ∧ repairs1.length = repairs.length ∧
              RingInv acked1 unaOrd.val highOrd.val ∧ RingInv repairs1 unaOrd.val highOrd.val ∧
              SliceDisjoint acked1 repairs1 ∧
              sliceSet acked1 unaOrd.val highOrd.val = unionOrd (sliceSet acked unaOrd.val highOrd.val) S ∧
              sliceSet repairs1 unaOrd.val highOrd.val = diffOrd (sliceSet repairs unaOrd.val highOrd.val) S ∧
              rc1.val = (sliceSet repairs1 unaOrd.val highOrd.val).length
            generalize backa (aw0 ||| loMask) = acked1 at ha1_val ⊢
            generalize backr (rw0 &&& (~~~ loMask)) = repairs1 at hr1_val ⊢
            have hstep1 := word_mask_or_clear_step acked repairs repairCount (UScalar.cast .Usize w0) loMask
              hw0lt hdisj.1 hrc_pc acked1 repairs1 ha1_val hr1_val
            obtain ⟨rc1, hrc1, vrc1, _⟩ := success (U32.sub_spec (x := repairCount) (y := c0) (by
              rw [vc0, vrw0]; exact hstep1.2.2.1))
            have hrc1_pc : rc1.val = slicePopcount repairs1 := by
              rw [vrc1, vc0, vrw0]; exact hstep1.2.2.2.1
            -- Finalizer given `(ackedF, repairsF, rcF)` whose bits match `S`:
            have hfinish : ∀ (ackedF repairsF : Slice U64) (rcF : U32),
                ackedF.length = acked.length → repairsF.length = repairs.length →
                rcF.val = slicePopcount repairsF →
                (∀ wi < ackedF.length, ∀ bi < 64, sliceBit ackedF wi bi =
                  if (∃ x, mem x S = true ∧ (x / 64) % acked.length = wi ∧ x % 64 = bi) then true
                  else sliceBit acked wi bi) →
                (∀ wi < repairsF.length, ∀ bi < 64, sliceBit repairsF wi bi =
                  if (∃ x, mem x S = true ∧ (x / 64) % acked.length = wi ∧ x % 64 = bi) then false
                  else sliceBit repairs wi bi) →
                ackedF.length = acked.length ∧ repairsF.length = repairs.length ∧
                RingInv ackedF unaOrd.val highOrd.val ∧ RingInv repairsF unaOrd.val highOrd.val ∧
                SliceDisjoint ackedF repairsF ∧
                sliceSet ackedF unaOrd.val highOrd.val = unionOrd (sliceSet acked unaOrd.val highOrd.val) S ∧
                sliceSet repairsF unaOrd.val highOrd.val = diffOrd (sliceSet repairs unaOrd.val highOrd.val) S ∧
                rcF.val = (sliceSet repairsF unaOrd.val highOrd.val).length := by
              intro aF rF rcF hla hlr hpcF hba hbr
              have haF : RingInv aF unaOrd.val highOrd.val := by
                have := ha.1; have := ha.2.1; have := ha.2.2.2.1
                refine ⟨by omega, by omega, ha.2.2.1, by omega, fun wi hwi bi hbi hset => ?_⟩
                rw [hba wi hwi bi hbi] at hset
                by_cases hex : ∃ x, mem x S = true ∧ (x / 64) % acked.length = wi ∧ x % 64 = bi
                · obtain ⟨x, hx, hxw, hxb⟩ := hex
                  have hxS := (hS_mem x).mp hx
                  exact ⟨x, hxS.1, hxS.2.1, by rw [hla]; exact hxw, hxb⟩
                · simp only [hex, ↓reduceIte] at hset
                  obtain ⟨x, hx1, hx2, hxw, hxb⟩ := ha.2.2.2.2 wi (by omega) bi hbi hset
                  exact ⟨x, hx1, hx2, by rw [hla]; exact hxw, hxb⟩
              have hrF : RingInv rF unaOrd.val highOrd.val := by
                have := hr.1; have := hr.2.1; have := hr.2.2.2.1
                refine ⟨by omega, by omega, hr.2.2.1, by omega, fun wi hwi bi hbi hset => ?_⟩
                rw [hbr wi hwi bi hbi] at hset
                by_cases hex : ∃ x, mem x S = true ∧ (x / 64) % acked.length = wi ∧ x % 64 = bi
                · simp [hex] at hset
                · simp only [hex, ↓reduceIte] at hset
                  obtain ⟨x, hx1, hx2, hxw, hxb⟩ := hr.2.2.2.2 wi (by omega) bi hbi hset
                  exact ⟨x, hx1, hx2, by rw [hlr]; exact hxw, hxb⟩
              have hdF : SliceDisjoint aF rF := by
                have := hdisj.1
                refine ⟨by omega, fun wi hwi bi hbi => ?_⟩
                rw [hba wi hwi bi hbi, hbr wi (by omega) bi hbi]
                by_cases hex : ∃ x, mem x S = true ∧ (x / 64) % acked.length = wi ∧ x % 64 = bi
                · simp [hex]
                · simp only [hex, ↓reduceIte]; exact hdisj.2 wi (by omega) bi hbi
              refine ⟨hla, hlr, haF, hrF, hdF, ?_, ?_, ?_⟩
              · apply sortedNodup_ext (sliceSet_sorted aF _ _) (unionOrd_sorted (sliceSet_sorted acked _ _) hS_sorted)
                intro x
                rw [mem_sliceSet aF _ _ x haF.1, mem_unionOrd,
                  mem_sliceSet acked _ _ x ha.1]
                by_cases hxr : unaOrd.val ≤ x ∧ x < highOrd.val
                · rw [hla, hba ((x / 64) % acked.length) (by rw [hla]; exact Nat.mod_lt _ ha.1) (x % 64) (Nat.mod_lt _ (by decide))]
                  have hiff : (∃ y, mem y S = true ∧ (y / 64) % acked.length = (x / 64) % acked.length ∧ y % 64 = x % 64) ↔
                      mem x S = true := by
                    constructor
                    · rintro ⟨y, hy, hyw, hyb⟩
                      have hyS := (hS_mem y).mp hy
                      have heq := no_alias_after_wrap ha.1 ha.2.2.2.1 hyS.1 hyS.2.1 hxr.1 hxr.2 hyw hyb
                      rw [← heq]; exact hy
                    · intro hx; exact ⟨x, hx, rfl, rfl⟩
                  by_cases hm : mem x S = true
                  · simp [hxr, hm, hiff.mpr hm]
                  · have hnot : ¬ (∃ y, mem y S = true ∧ (y / 64) % acked.length = (x / 64) % acked.length ∧ y % 64 = x % 64) :=
                      mt hiff.mp hm
                    have hmf : mem x S = false := by cases h : mem x S <;> simp_all
                    simp [hxr, hmf, hnot]
                · have hmf : mem x S = false := by
                    cases h : mem x S
                    · rfl
                    · have := (hS_mem x).mp h; omega
                  simp [hxr, hmf]
              · apply sortedNodup_ext (sliceSet_sorted rF _ _) (diffOrd_sorted (sliceSet_sorted repairs _ _) hS_sorted)
                intro x
                rw [mem_sliceSet rF _ _ x hrF.1, mem_diffOrd x (sliceSet_sorted repairs _ _) hS_sorted,
                  mem_sliceSet repairs _ _ x hr.1]
                by_cases hxr : unaOrd.val ≤ x ∧ x < highOrd.val
                · rw [hlr, hbr ((x / 64) % repairs.length) (by rw [hlr]; exact Nat.mod_lt _ hr.1) (x % 64) (Nat.mod_lt _ (by decide))]
                  have hiff : (∃ y, mem y S = true ∧ (y / 64) % acked.length = (x / 64) % repairs.length ∧ y % 64 = x % 64) ↔
                      mem x S = true := by
                    rw [← hdisj.1]
                    constructor
                    · rintro ⟨y, hy, hyw, hyb⟩
                      have hyS := (hS_mem y).mp hy
                      have heq := no_alias_after_wrap ha.1 ha.2.2.2.1 hyS.1 hyS.2.1 hxr.1 hxr.2 hyw hyb
                      rw [← heq]; exact hy
                    · intro hx; exact ⟨x, hx, rfl, rfl⟩
                  by_cases hm : mem x S = true
                  · simp [hxr, hm, hiff.mpr hm]
                  · have hnot : ¬ (∃ y, mem y S = true ∧ (y / 64) % acked.length = (x / 64) % repairs.length ∧ y % 64 = x % 64) :=
                      mt hiff.mp hm
                    have hmf : mem x S = false := by cases h : mem x S <;> simp_all
                    simp [hxr, hmf, hnot]
                · simp [hxr]
              · rw [hpcF, slicePopcount_eq_card rF unaOrd.val highOrd.val hrF]
            -- Helper: characterize membership in `S` for the low-word part:
            have hlo_iff : ∀ wi < acked.length, ∀ bi < 64,
                (wi = (UScalar.cast .Usize w0).val ∧ bitAt loMask.val bi = true) ↔
                (∃ x, mem x S = true ∧ x < startU.val + (64 - startU.val % 64) ∧
                  (x / 64) % acked.length = wi ∧ x % 64 = bi) := by
              intro wi hwi bi hbi
              rw [hw0usz, hlo_bits bi hbi]
              constructor
              · rintro ⟨rfl, hbl⟩
                by_cases hge : startU.val % 64 ≤ bi
                · simp only [hge, ↓reduceIte] at hbl
                  let x := startU.val + (bi - startU.val % 64)
                  have hx_sub : x - startU.val = bi - startU.val % 64 := by omega
                  have hxS : mem x S = true := (hS_eq_clip x).mpr ⟨by omega, by omega, by rw [hx_sub]; exact hbl⟩
                  have hx_div : x / 64 = startU.val / 64 := by omega
                  exact ⟨x, hxS, by omega, by rw [hx_div], by omega⟩
                · simp [hge] at hbl
              · rintro ⟨x, hx, hxlt, hxw, hxb⟩
                have hxC := (hS_eq_clip x).mp hx
                have hdiv : x / 64 = startU.val / 64 := by omega
                have hge : startU.val % 64 ≤ bi := by omega
                have hsub : x - startU.val = bi - startU.val % 64 := by omega
                refine ⟨by rw [← hxw, hdiv], ?_⟩
                simp only [hge, ↓reduceIte, ← hsub]; exact hxC.2.2
            simp only [hrc1, bind_ok, gt_iff_lt, UScalar.lt_equiv, hb32,
              show (0#u32).val = 0 from rfl]
            by_cases hbit0 : 0 < startU.val % 64
            · simp only [hbit0, ↓reduceIte]
              obtain ⟨sh, hsh2, vsh2, _⟩ := success (U32.sub_spec (x := 64#u32) (y := UScalar.cast .U32 (startU &&& 63#u64)) (by
                rw [hb32]; change _ ≤ 64; omega))
              rw [hb32, show (64#u32).val = 64 from rfl] at vsh2
              obtain ⟨hiMask, hhiMask, bhiMask⟩ := success (U64.ShiftRight_spec clipped sh (by rw [vsh2]; omega))
              have hhi_bits : ∀ b < 64, bitAt hiMask.val b =
                  if b < startU.val % 64 then bitAt clipped.val (64 - startU.val % 64 + b) else false := by
                intro b hb64
                have vhi : hiMask.val = clipped.val / 2 ^ (64 - startU.val % 64) := by
                  rw [bhiMask.1, vsh2, Nat.shiftRight_eq_div_pow]
                unfold bitAt; rw [vhi, Nat.div_div_eq_div_mul, ← Nat.pow_add]
                by_cases hbl : b < startU.val % 64
                · simp [hbl]
                · rw [Nat.div_eq_of_lt (Nat.lt_of_lt_of_le (u64_val_lt clipped) (Nat.pow_le_pow_right (by omega) (by omega)))]
                  simp [hbl]
              simp only [hsh2, hhiMask, bind_ok]
              by_cases hhinz : hiMask != 0#u64
              · simp only [hhinz, ↓reduceIte]
                obtain ⟨i14, hi14, vi14⟩ := success (Usize.add_spec (x := UScalar.cast .Usize w0) (y := 1#usize) (by
                  have := (Slice.len acked).hBounds; rw [Slice.len_val] at this; scalar_tac))
                rw [show (1#usize).val = 1 from rfl] at vi14
                set w1U := if i14 = Slice.len acked1 then 0#usize else i14
                have hw1_ite : (if i14 = Slice.len acked1 then ok 0#usize else ok i14) = ok w1U := by
                  dsimp only [w1U]; split <;> rfl
                have vw1 : w1U.val = (startU.val / 64 + 1) % acked.length := by
                  dsimp only [w1U]
                  have hmod := Nat.mod_lt (startU.val / 64) ha.1
                  split
                  · rename_i heq
                    rw [UScalar.eq_equiv, vi14, hw0usz, Slice.len_val, hstep1.1] at heq
                    by_cases h1 : acked.length = 1
                    · simp [h1, Nat.mod_one]
                    · have : (startU.val / 64 + 1) % acked.length = 0 := by
                        rw [Nat.add_mod, Nat.mod_eq_of_lt (by omega : 1 < acked.length), heq, Nat.mod_self]
                      exact this.symm
                  · rename_i hne
                    rw [UScalar.eq_equiv, vi14, hw0usz, Slice.len_val, hstep1.1] at hne
                    rw [vi14, hw0usz]
                    have hlt1 : (startU.val / 64) % acked.length + 1 < acked.length := by omega
                    have : (startU.val / 64 + 1) % acked.length = (startU.val / 64) % acked.length + 1 := by
                      rw [Nat.add_mod, Nat.mod_eq_of_lt (by omega : 1 < acked.length), Nat.mod_eq_of_lt hlt1]
                    exact this.symm
                have hw1lt_a : w1U.val < acked1.length := by rw [hstep1.1, vw1]; exact Nat.mod_lt _ ha.1
                have hw1lt_r : w1U.val < repairs1.length := by rw [hstep1.2.1, ← hdisj.1, vw1]; exact Nat.mod_lt _ ha.1
                obtain ⟨aw1, haw1, vaw1⟩ := success (Slice.index_usize_spec acked1 w1U hw1lt_a)
                obtain ⟨acked2, hupda, _, ha2val⟩ := slice_update_ok acked1 w1U (aw1 ||| hiMask) hw1lt_a
                obtain ⟨rw1, hrw1, vrw1⟩ := success (Slice.index_usize_spec repairs1 w1U hw1lt_r)
                obtain ⟨c1, hc1, vc1⟩ := popcount64_refines (rw1 &&& hiMask)
                obtain ⟨repairs2, hupdr, _, hr2val⟩ := slice_update_ok repairs1 w1U (rw1 &&& (~~~ hiMask)) hw1lt_r
                have hlen_ar1 : acked1.length = repairs1.length := by
                  rw [hstep1.1, hstep1.2.1, hdisj.1]
                have hstep2 := word_mask_or_clear_step acked1 repairs1 rc1 w1U hiMask
                  hw1lt_a hlen_ar1 hrc1_pc acked2 repairs2
                  (by rw [ha2val, vaw1]) (by rw [hr2val, vrw1])
                obtain ⟨rc2, hrc2, vrc2, _⟩ := success (U32.sub_spec (x := rc1) (y := c1) (by
                  rw [vc1, vrw1]; exact hstep2.2.2.1))
                have hrc2_pc : rc2.val = slicePopcount repairs2 := by
                  rw [vrc2, vc1, vrw1]; exact hstep2.2.2.2.1
                have hhi_iff : ∀ wi < acked.length, ∀ bi < 64,
                    (wi = w1U.val ∧ bitAt hiMask.val bi = true) ↔
                    (∃ x, mem x S = true ∧ startU.val + (64 - startU.val % 64) ≤ x ∧
                      (x / 64) % acked.length = wi ∧ x % 64 = bi) := by
                  intro wi hwi bi hbi
                  rw [vw1, hhi_bits bi hbi]
                  constructor
                  · rintro ⟨rfl, hbh⟩
                    by_cases hbl : bi < startU.val % 64
                    · simp only [hbl, ↓reduceIte] at hbh
                      let x := startU.val + (64 - startU.val % 64 + bi)
                      have hx_sub : x - startU.val = 64 - startU.val % 64 + bi := by omega
                      have hxS : mem x S = true := (hS_eq_clip x).mpr ⟨by omega, by omega, by rw [hx_sub]; exact hbh⟩
                      have hx_div : x / 64 = startU.val / 64 + 1 := by omega
                      exact ⟨x, hxS, by omega, by rw [hx_div], by omega⟩
                    · simp [hbl] at hbh
                  · rintro ⟨x, hx, hxge, hxw, hxb⟩
                    have hxC := (hS_eq_clip x).mp hx
                    have hdiv : x / 64 = startU.val / 64 + 1 := by omega
                    have hbl : bi < startU.val % 64 := by omega
                    have hsub : x - startU.val = 64 - startU.val % 64 + bi := by omega
                    refine ⟨by rw [← hxw, hdiv], ?_⟩
                    simp only [hbl, ↓reduceIte, ← hsub]; exact hxC.2.2
                simp only [hi14, hw1_ite, haw1, hupda, hrw1, hc1, hupdr, hrc2, bind_ok]
                refine ⟨acked2, repairs2, rc2, rfl, hfinish acked2 repairs2 rc2
                  (hstep2.1.trans hstep1.1) (hstep2.2.1.trans hstep1.2.1) hrc2_pc ?_ ?_⟩
                · intro wi hwi bi hbi
                  have hwi1 : wi < acked1.length := hstep2.1 ▸ hwi
                  have hwi0 : wi < acked.length := hstep1.1 ▸ hwi1
                  rw [hstep2.2.2.2.2.1 wi hwi bi hbi, hstep1.2.2.2.2.1 wi hwi1 bi hbi]
                  have hl := hlo_iff wi hwi0 bi hbi
                  have hh := hhi_iff wi hwi0 bi hbi
                  split
                  · rename_i h2
                    split
                    · rfl
                    · rename_i hnot
                      obtain ⟨x, hx, _, hxw, hxb⟩ := hh.mp h2
                      exact absurd ⟨x, hx, hxw, hxb⟩ hnot
                  · rename_i h2
                    split
                    · rename_i h1
                      split
                      · rfl
                      · rename_i hnot
                        obtain ⟨x, hx, _, hxw, hxb⟩ := hl.mp h1
                        exact absurd ⟨x, hx, hxw, hxb⟩ hnot
                    · rename_i h1
                      split
                      · rename_i hex
                        obtain ⟨x, hx, hxw, hxb⟩ := hex
                        by_cases hlt' : x < startU.val + (64 - startU.val % 64)
                        · exact absurd (hl.mpr ⟨x, hx, hlt', hxw, hxb⟩) h1
                        · exact absurd (hh.mpr ⟨x, hx, by omega, hxw, hxb⟩) h2
                      · rfl
                · intro wi hwi bi hbi
                  have hwi1 : wi < repairs1.length := hstep2.2.1 ▸ hwi
                  have hwi0 : wi < acked.length := hdisj.1.symm ▸ hstep1.2.1 ▸ hwi1
                  rw [hstep2.2.2.2.2.2 wi hwi bi hbi, hstep1.2.2.2.2.2 wi hwi1 bi hbi]
                  have hl := hlo_iff wi hwi0 bi hbi
                  have hh := hhi_iff wi hwi0 bi hbi
                  split
                  · rename_i h2
                    split
                    · rfl
                    · rename_i hnot
                      obtain ⟨x, hx, _, hxw, hxb⟩ := hh.mp h2
                      exact absurd ⟨x, hx, hxw, hxb⟩ hnot
                  · rename_i h2
                    split
                    · rename_i h1
                      split
                      · rfl
                      · rename_i hnot
                        obtain ⟨x, hx, _, hxw, hxb⟩ := hl.mp h1
                        exact absurd ⟨x, hx, hxw, hxb⟩ hnot
                    · rename_i h1
                      split
                      · rename_i hex
                        obtain ⟨x, hx, hxw, hxb⟩ := hex
                        by_cases hlt' : x < startU.val + (64 - startU.val % 64)
                        · exact absurd (hl.mpr ⟨x, hx, hlt', hxw, hxb⟩) h1
                        · exact absurd (hh.mpr ⟨x, hx, by omega, hxw, hxb⟩) h2
                      · rfl
              · have hhi0 : hiMask = 0#u64 := u64_eq_zero_of_not_bne hhinz
                simp only [hhinz, Bool.false_eq_true, ↓reduceIte]
                have hall_lo : ∀ x, mem x S = true → x < startU.val + (64 - startU.val % 64) := by
                  intro x hx
                  have hxC := (hS_eq_clip x).mp hx
                  by_contra hge
                  let b := x - startU.val - (64 - startU.val % 64)
                  have hb64 : b < startU.val % 64 := by omega
                  have h0 := hhi_bits b (by omega)
                  rw [hhi0] at h0
                  have h0f : bitAt (0#u64).val b = false := by simp [bitAt, show (0#u64).val = 0 from rfl]
                  rw [h0f] at h0
                  simp only [hb64, ↓reduceIte] at h0
                  have hsub : 64 - startU.val % 64 + b = x - startU.val := by omega
                  rw [hsub, hxC.2.2] at h0
                  cases h0
                refine ⟨acked1, repairs1, rc1, rfl, hfinish acked1 repairs1 rc1 hstep1.1 hstep1.2.1 hrc1_pc ?_ ?_⟩
                · intro wi hwi bi hbi
                  have hwi0 : wi < acked.length := hstep1.1 ▸ hwi
                  rw [hstep1.2.2.2.2.1 wi hwi bi hbi]
                  have hl := hlo_iff wi hwi0 bi hbi
                  have heqv : (wi = (UScalar.cast .Usize w0).val ∧ bitAt loMask.val bi = true) ↔
                      (∃ x, mem x S = true ∧ (x / 64) % acked.length = wi ∧ x % 64 = bi) := by
                    rw [hl]; exact ⟨fun ⟨x, hx, _, h1, h2⟩ => ⟨x, hx, h1, h2⟩,
                      fun ⟨x, hx, h1, h2⟩ => ⟨x, hx, hall_lo x hx, h1, h2⟩⟩
                  split <;> split
                  · rfl
                  · exact absurd (heqv.mp ‹_›) ‹_›
                  · exact absurd (heqv.mpr ‹_›) ‹_›
                  · rfl
                · intro wi hwi bi hbi
                  have hwi0 : wi < acked.length := hdisj.1.symm ▸ hstep1.2.1 ▸ hwi
                  rw [hstep1.2.2.2.2.2 wi hwi bi hbi]
                  have hl := hlo_iff wi hwi0 bi hbi
                  have heqv : (wi = (UScalar.cast .Usize w0).val ∧ bitAt loMask.val bi = true) ↔
                      (∃ x, mem x S = true ∧ (x / 64) % acked.length = wi ∧ x % 64 = bi) := by
                    rw [hl]; exact ⟨fun ⟨x, hx, _, h1, h2⟩ => ⟨x, hx, h1, h2⟩,
                      fun ⟨x, hx, h1, h2⟩ => ⟨x, hx, hall_lo x hx, h1, h2⟩⟩
                  split <;> split
                  · rfl
                  · exact absurd (heqv.mp ‹_›) ‹_›
                  · exact absurd (heqv.mpr ‹_›) ‹_›
                  · rfl
            · simp only [hbit0, ↓reduceIte]
              have hmod0 : startU.val % 64 = 0 := by omega
              have hall_lo : ∀ x, mem x S = true → x < startU.val + (64 - startU.val % 64) := by
                intro x hx; have hxC := (hS_eq_clip x).mp hx; omega
              refine ⟨acked1, repairs1, rc1, rfl, hfinish acked1 repairs1 rc1 hstep1.1 hstep1.2.1 hrc1_pc ?_ ?_⟩
              · intro wi hwi bi hbi
                have hwi0 : wi < acked.length := hstep1.1 ▸ hwi
                rw [hstep1.2.2.2.2.1 wi hwi bi hbi]
                have hl := hlo_iff wi hwi0 bi hbi
                have heqv : (wi = (UScalar.cast .Usize w0).val ∧ bitAt loMask.val bi = true) ↔
                    (∃ x, mem x S = true ∧ (x / 64) % acked.length = wi ∧ x % 64 = bi) := by
                  rw [hl]; exact ⟨fun ⟨x, hx, _, h1, h2⟩ => ⟨x, hx, h1, h2⟩,
                    fun ⟨x, hx, h1, h2⟩ => ⟨x, hx, hall_lo x hx, h1, h2⟩⟩
                split <;> split
                · rfl
                · exact absurd (heqv.mp ‹_›) ‹_›
                · exact absurd (heqv.mpr ‹_›) ‹_›
                · rfl
              · intro wi hwi bi hbi
                have hwi0 : wi < acked.length := hdisj.1.symm ▸ hstep1.2.1 ▸ hwi
                rw [hstep1.2.2.2.2.2 wi hwi bi hbi]
                have hl := hlo_iff wi hwi0 bi hbi
                have heqv : (wi = (UScalar.cast .Usize w0).val ∧ bitAt loMask.val bi = true) ↔
                    (∃ x, mem x S = true ∧ (x / 64) % acked.length = wi ∧ x % 64 = bi) := by
                  rw [hl]; exact ⟨fun ⟨x, hx, _, h1, h2⟩ => ⟨x, hx, h1, h2⟩,
                    fun ⟨x, hx, h1, h2⟩ => ⟨x, hx, hall_lo x hx, h1, h2⟩⟩
                split <;> split
                · rfl
                · exact absurd (heqv.mp ‹_›) ‹_›
                · exact absurd (heqv.mpr ‹_›) ‹_›
                · rfl

open Classical in
theorem ring_fill_unacked_refines (acked repairs : Slice U64) (unaOrd highOrd : U64)
    (ha : RingInv acked unaOrd.val highOrd.val)
    (hlen : acked.length = repairs.length) :
    ∃ count repairs1, ring_fill_unacked acked repairs unaOrd highOrd = ok (count, repairs1) ∧
      repairs1.length = repairs.length ∧
      RingInv repairs1 unaOrd.val highOrd.val ∧
      SliceDisjoint acked repairs1 ∧
      sliceSet repairs1 unaOrd.val highOrd.val =
        diffOrd (rangeOrd unaOrd.val highOrd.val) (sliceSet acked unaOrd.val highOrd.val) ∧
      count.val = (sliceSet repairs1 unaOrd.val highOrd.val).length := by
  unfold ring_fill_unacked
  -- Loop 0 zeroes all words of `repairs`:
  have hloop0 : ∀ k (rs : Slice U64) (i : Usize),
      rs.length = repairs.length → rs.length - i.val = k → i.val ≤ rs.length →
      (∀ w < i.val, wordVal rs w = 0) →
      ∃ rs', ring_fill_unacked_loop0 rs i = ok rs' ∧
        rs'.length = repairs.length ∧ ∀ w < rs'.length, wordVal rs' w = 0 := by
    intro k
    induction k with
    | zero =>
      intro rs i hrl hk hi hz
      rw [ring_fill_unacked_loop0]
      have hnot : ¬ i < Slice.len rs := by rw [UScalar.lt_equiv, Slice.len_val]; omega
      simp only [hnot, ↓reduceIte]
      exact ⟨rs, rfl, hrl, fun w hw => hz w (by omega)⟩
    | succ k ih =>
      intro rs i hrl hk hi hz
      have hlt : i.val < rs.length := by omega
      have hlt' : i < Slice.len rs := by rw [UScalar.lt_equiv, Slice.len_val]; exact hlt
      rw [ring_fill_unacked_loop0]
      obtain ⟨rs1, hupd, hlen1, hval1⟩ := slice_update_ok rs i 0#u64 hlt
      obtain ⟨i1, hi1, vi1⟩ := success (Usize.add_spec (x := i) (y := 1#usize) (by
        have := (Slice.len rs).hBounds; rw [Slice.len_val] at this; scalar_tac))
      rw [show (1#usize).val = 1 from rfl] at vi1
      simp only [hlt', ↓reduceIte, hupd, hi1, bind_ok]
      apply ih rs1 i1 (by omega) (by omega) (by omega)
      intro w hw
      rw [wordVal_of_set rs rs1 i.val 0#u64 hval1 w (by omega)]
      by_cases hwi : i.val = w
      · simp [hwi]
      · simp [hwi, hz w (by omega)]
  obtain ⟨r0, hr0, hlen0, hz0⟩ := hloop0 repairs.length repairs 0#usize rfl (by simp) (by simp) (fun _ h => by simp [show (0#usize).val = 0 from rfl] at h)
  have hb : core.slice.Slice.is_empty acked = ok false := by
    simp [core.slice.Slice.is_empty, show acked.length ≠ 0 by have := ha.1; omega]
  have hne_len : (Slice.len acked != Slice.len r0) = false := by
    simp [UScalar.eq_equiv, hlen, hlen0]
  simp only [hr0, hb, bind_ok, Bool.false_eq_true, ↓reduceIte, hne_len, UScalar.le_equiv]
  by_cases hle : highOrd.val ≤ unaOrd.val
  · simp only [hle, ↓reduceIte]
    have hinv0 : RingInv r0 unaOrd.val highOrd.val := by
      have := ha.1; have := ha.2.1; have := ha.2.2.2.1
      exact ⟨by omega, by omega, ha.2.2.1, by omega, fun w hw b hb hset => by
        have := hz0 w hw; simp [sliceBit, this, bitAt] at hset⟩
    have hd0 : SliceDisjoint acked r0 := ⟨by omega, fun w hw b hb => by
      have := hz0 w (by omega); simp [sliceBit, this, bitAt]⟩
    have hempty : sliceSet r0 unaOrd.val highOrd.val = [] := by
      apply sortedNodup_ext (sliceSet_sorted _ _ _) rfl
      intro x; rw [mem_sliceSet r0 _ _ x hinv0.1]; simp [mem, show ¬ (unaOrd.val ≤ x ∧ x < highOrd.val) by omega]
    refine ⟨0#u32, r0, rfl, hlen0, hinv0, hd0, ?_, by rw [hempty]; rfl⟩
    rw [hempty]
    apply sortedNodup_ext rfl (diffOrd_sorted (rangeOrd_sorted _ _) (sliceSet_sorted _ _ _))
    intro x; rw [mem_diffOrd x (rangeOrd_sorted _ _) (sliceSet_sorted _ _ _), mem_rangeOrd]
    simp [mem, show ¬ (unaOrd.val ≤ x ∧ x < highOrd.val) by omega]
  · simp only [hle, ↓reduceIte, lift, bind_ok]
    have hcnt : (UScalar.cast .U64 (Slice.len acked)).val = acked.length := by
      rw [UScalar.cast_val_eq, Slice.len_val, UScalarTy.U64_numBits_eq]
      have := ha.2.1; exact Nat.mod_eq_of_lt (by omega)
    have hpc0 : slicePopcount r0 = 0 := by
      have haux : ∀ (l : List U64), (∀ j < l.length, (l[j]?.map (·.val)).getD 0 = 0) →
          l.foldl (fun acc x => acc + popcountNat 64 x.val) 0 = 0 := by
        intro l hl; induction l with
        | nil => rfl
        | cons a rest ih =>
          simp only [List.foldl_cons, Nat.zero_add]; rw [foldl_popcount_add]
          have ha0 : a.val = 0 := by simpa using hl 0 (by simp)
          rw [ha0, popcountNat_zero, ih (fun j hj => by simpa using hl (j + 1) (by simpa using hj))]
      exact haux r0.val (fun j hj => hz0 j (by rw [← Slice.length] at hj; exact hj))
    -- Loop 1 fills `[unaOrd, highOrd) \ acked`:
    have hloop1 : ∀ k (rs : Slice U64) (tot : U32) (cur : U64),
        highOrd.val - cur.val = k → unaOrd.val ≤ cur.val → cur.val ≤ highOrd.val →
        rs.length = acked.length →
        tot.val = slicePopcount rs →
        (∀ wi < rs.length, ∀ bi < 64, sliceBit rs wi bi =
          decide (∃ ord, unaOrd.val ≤ ord ∧ ord < cur.val ∧
            (ord / 64) % acked.length = wi ∧ ord % 64 = bi ∧ sliceBit acked wi bi = false)) →
        ∃ tot' rs', ring_fill_unacked_loop1 acked rs highOrd (UScalar.cast .U64 (Slice.len acked)) tot cur =
            ok (tot', rs') ∧
          rs'.length = acked.length ∧
          tot'.val = slicePopcount rs' ∧
          (∀ wi < rs'.length, ∀ bi < 64, sliceBit rs' wi bi =
            decide (∃ ord, unaOrd.val ≤ ord ∧ ord < highOrd.val ∧
              (ord / 64) % acked.length = wi ∧ ord % 64 = bi ∧ sliceBit acked wi bi = false)) := by
      intro k
      refine Nat.strongRecOn k fun k ih rs tot cur hk hclo hcle hrl htot hbits => ?_
      by_cases hk0 : k = 0
      · rw [ring_fill_unacked_loop1]
        have hnot : ¬ cur < highOrd := by rw [UScalar.lt_equiv]; omega
        simp only [hnot, ↓reduceIte]
        have hce : cur.val = highOrd.val := by omega
        exact ⟨tot, rs, rfl, hrl, htot, fun wi hwi bi hbi => by simpa [hce] using hbits wi hwi bi hbi⟩
      · have hltc : cur.val < highOrd.val := by omega
        have hltc' : cur < highOrd := by rw [UScalar.lt_equiv]; exact hltc
        rw [ring_fill_unacked_loop1]
        obtain ⟨q, w, hq, hw, _, hwusz, hwlt, hb32, hblt⟩ := ord_index_math acked cur ha.1 ha.2.1
        obtain ⟨rem, hrem, vrem, _⟩ := success (U64.sub_spec (x := highOrd) (y := cur) (by omega))
        have hbit64 : (UScalar.cast .U64 (UScalar.cast .U32 (cur &&& 63#u64))).val = cur.val % 64 := by
          rw [UScalar.cast_val_eq, hb32, UScalarTy.U64_numBits_eq]; exact Nat.mod_eq_of_lt (by omega)
        obtain ⟨inw, hinw, vinw, _⟩ := success (U64.sub_spec
          (x := 64#u64) (y := UScalar.cast .U64 (UScalar.cast .U32 (cur &&& 63#u64))) (by rw [hbit64]; change _ ≤ 64; omega))
        rw [hbit64, show (64#u64).val = 64 from rfl] at vinw
        set takeU := if inw < rem then inw else rem
        have htake_ite : (if inw < rem then ok inw else ok rem) = ok takeU := by
          dsimp only [takeU]; split <;> rfl
        have vtake : takeU.val = min (64 - cur.val % 64) (highOrd.val - cur.val) := by
          dsimp only [takeU]; split
          · rename_i h; rw [UScalar.lt_equiv, vinw, vrem] at h; rw [vinw, Nat.min_eq_left (Nat.le_of_lt h)]
          · rename_i h; rw [UScalar.lt_equiv, vinw, vrem] at h; rw [vrem, Nat.min_eq_right (by omega)]
        obtain ⟨mask, hmask, hmbits⟩ := range_mask_spec (cur.val % 64) takeU.val
          (Nat.mod_lt _ (by decide)) (by rw [vtake]; omega) (by rw [vtake]; omega)
          (UScalar.cast .U32 (cur &&& 63#u64)) takeU hb32 rfl
        obtain ⟨aw, haw, vaw⟩ := success (Slice.index_usize_spec acked (UScalar.cast .Usize w) hwlt)
        have hwlt_r : (UScalar.cast .Usize w).val < rs.length := by rw [hrl]; exact hwlt
        obtain ⟨rw0, hrw, vrw⟩ := success (Slice.index_usize_spec rs (UScalar.cast .Usize w) hwlt_r)
        set bits := mask &&& (~~~ aw)
        obtain ⟨rs1, hupd, hlen1, hval1⟩ := slice_update_ok rs (UScalar.cast .Usize w) (rw0 ||| bits) hwlt_r
        obtain ⟨pc, hpc, vpc⟩ := popcount64_refines bits
        -- Show `rw0` and `bits` are bit-disjoint (no prior ordinal in `[unaOrd, cur)` aliases `[cur, cur + takeU)`):
        have hdisj_w : ∀ j < 64, !(bitAt rw0.val j && bitAt bits.val j) = true := by
          intro j hj
          cases h1 : bitAt rw0.val j
          · simp
          · cases h2 : bitAt bits.val j
            · simp
            · rw [bitAt_and mask (~~~ aw) j hj, hmbits j hj] at h2
              simp only [Bool.and_eq_true, decide_eq_true_eq] at h2
              have hrb : sliceBit rs ((cur.val / 64) % acked.length) j = true := by
                have hrw_eq : rw0.val = wordVal rs ((cur.val / 64) % acked.length) :=
                  vrw ▸ wordVal_eq_getElem rs hwlt_r hwusz
                unfold sliceBit; rw [← hrw_eq]; exact h1
              rw [hbits _ (by rw [hrl]; exact Nat.mod_lt _ ha.1) j hj, decide_eq_true_eq] at hrb
              obtain ⟨ord0, ho01, ho02, ho0w, ho0b, _⟩ := hrb
              set ord1 := cur.val + (j - cur.val % 64)
              have h1div : ord1 / 64 = cur.val / 64 := by rw [vtake] at h2; omega
              have h1mod : ord1 % 64 = j := by rw [vtake] at h2; omega
              have heq := no_alias_after_wrap ha.1 ha.2.2.2.1 ho01 (by omega)
                (by omega : unaOrd.val ≤ ord1) (by rw [vtake] at h2; omega : ord1 < highOrd.val)
                (ho0w.trans (congrArg (· % acked.length) h1div.symm)) (ho0b.trans h1mod.symm)
              omega
        have hpc_rs1 : slicePopcount rs1 = slicePopcount rs + popcountNat 64 bits.val := by
          have h1 := slicePopcount_set_word rs (UScalar.cast .Usize w).val hwlt_r rs1 (rw0 ||| bits) hval1
          rw [popcountNat_or_disjoint 64 (Nat.le_refl 64) rw0 bits hdisj_w, vrw] at h1
          omega
        obtain ⟨tot1, htot1, vtot1⟩ := success (U32.add_spec (x := tot) (y := pc) (by
          have hle1 := slicePopcount_le rs1
          rw [U32.max_eq, vpc]; have := ha.2.1; omega))
        obtain ⟨cur1, hcur1, vcur1⟩ := success (U64.add_spec (x := cur) (y := takeU) (by
          have := u64_val_lt highOrd; rw [U64.max_eq, vtake]; omega))
        simp only [hltc', ↓reduceIte, lift, hrem, hinw, htake_ite, hmask, hq, hw, haw, hrw,
          bits, hupd, hpc, htot1, hcur1, bind_ok]
        apply ih (highOrd.val - cur1.val) (by rw [vcur1, vtake]; omega) rs1 tot1 cur1 rfl (by omega)
          (by rw [vcur1, vtake]; omega) (by omega) (by rw [vtot1, vpc, hpc_rs1, htot])
        intro wi hwi bi hbi
        have hbit1 : sliceBit rs1 wi bi =
            if wi = (cur.val / 64) % acked.length ∧ cur.val % 64 ≤ bi ∧ bi < cur.val % 64 + takeU.val ∧
              sliceBit acked wi bi = false
            then true else sliceBit rs wi bi := by
          unfold sliceBit
          rw [wordVal_of_set rs rs1 (UScalar.cast .Usize w).val (rw0 ||| bits) hval1 wi (by omega)]
          by_cases hweq : (UScalar.cast .Usize w).val = wi
          · simp only [hweq, ↓reduceIte]
            rw [bitAt_or rw0 bits bi hbi, bitAt_and mask (~~~ aw) bi hbi, bitAt_not aw bi hbi, hmbits bi hbi]
            have hwe : wi = (cur.val / 64) % acked.length := by rw [← hweq, hwusz]
            have haw_eq : aw.val = wordVal acked wi := vaw ▸ wordVal_eq_getElem acked hwlt hweq
            have hrw_eq : rw0.val = wordVal rs wi := vrw ▸ wordVal_eq_getElem rs hwlt_r hweq
            rw [haw_eq, hrw_eq]
            by_cases hbr : cur.val % 64 ≤ bi ∧ bi < cur.val % 64 + takeU.val
            · cases hba : bitAt (wordVal acked wi) bi
              · simp [hwe, hbr]
              · simp [hwe, hbr]
            · rw [ite_eq_right (fun h => absurd ⟨h.2.1, h.2.2.1⟩ hbr)]; simp [hbr]
          · have hwn : wi ≠ (cur.val / 64) % acked.length := by intro he; apply hweq; rw [hwusz]; exact he.symm
            rw [ite_eq_right (fun h => absurd h hweq), ite_eq_right (fun h => absurd h.1 hwn)]
        rw [hbit1, hbits wi (by omega) bi hbi]
        rw [Bool.eq_iff_iff]
        by_cases hnew : wi = (cur.val / 64) % acked.length ∧ cur.val % 64 ≤ bi ∧ bi < cur.val % 64 + takeU.val ∧
            sliceBit acked wi bi = false
        · split
          · simp only [true_iff, decide_eq_true_eq]
            let ord := cur.val + (bi - cur.val % 64)
            refine ⟨ord, by omega, by rw [vcur1]; omega, ?_, ?_, hnew.2.2.2⟩
            · have : ord / 64 = cur.val / 64 := by rw [vtake] at hnew; omega
              rw [this, hnew.1]
            · rw [vtake] at hnew; omega
          · exact absurd hnew ‹_›
        · split
          · exact absurd ‹_› hnew
          · simp only [decide_eq_true_eq]
            constructor
            · rintro ⟨ord, h1, h2, h3, h4, h5⟩; exact ⟨ord, h1, by rw [vcur1, vtake]; omega, h3, h4, h5⟩
            · rintro ⟨ord, h1, h2, h3, h4, h5⟩
              by_cases hlt_cur : ord < cur.val
              · exact ⟨ord, h1, hlt_cur, h3, h4, h5⟩
              · exfalso; apply hnew
                have hdiv : ord / 64 = cur.val / 64 := by rw [vcur1, vtake] at h2; omega
                have hbr : cur.val % 64 ≤ bi ∧ bi < cur.val % 64 + takeU.val := by rw [vcur1, vtake] at h2; omega
                exact ⟨by rw [← h3, hdiv], hbr.1, hbr.2, h5⟩
    obtain ⟨tot', r1, hrun, hlen1, htot', hbits'⟩ :=
      hloop1 (highOrd.val - unaOrd.val) r0 0#u32 unaOrd rfl (Nat.le_refl _) (by omega) (by omega)
        (by rw [hpc0]; rfl) (fun wi hwi bi hbi => by
          have := hz0 wi (by omega)
          have hnot : ¬ (∃ ord, unaOrd.val ≤ ord ∧ ord < unaOrd.val ∧
              (ord / 64) % acked.length = wi ∧ ord % 64 = bi ∧ sliceBit acked wi bi = false) := by
            rintro ⟨ord, h1, h2, _⟩; omega
          rw [decide_eq_false hnot]; simp [sliceBit, this, bitAt])
    have hinv1 : RingInv r1 unaOrd.val highOrd.val := by
      have := ha.1; have := ha.2.1; have := ha.2.2.2.1
      refine ⟨by omega, by omega, ha.2.2.1, by omega, fun wi hwi bi hbi hset => ?_⟩
      rw [hbits' wi hwi bi hbi, decide_eq_true_eq] at hset
      obtain ⟨ord, h1, h2, h3, h4, _⟩ := hset
      exact ⟨ord, h1, h2, by rw [hlen1]; exact h3, h4⟩
    have hdisj1 : SliceDisjoint acked r1 := by
      refine ⟨by omega, fun wi hwi bi hbi => ?_⟩
      rw [hbits' wi (by omega) bi hbi]
      cases hba : sliceBit acked wi bi
      · simp
      · simp
    refine ⟨tot', r1, hrun, by omega, hinv1, hdisj1, ?_, ?_⟩
    · apply sortedNodup_ext (sliceSet_sorted r1 _ _)
        (diffOrd_sorted (rangeOrd_sorted _ _) (sliceSet_sorted acked _ _))
      intro x
      rw [mem_sliceSet r1 _ _ x hinv1.1, mem_diffOrd x (rangeOrd_sorted _ _) (sliceSet_sorted acked _ _),
        mem_rangeOrd, mem_sliceSet acked _ _ x ha.1]
      by_cases hxr : unaOrd.val ≤ x ∧ x < highOrd.val
      · rw [hlen1, hbits' ((x / 64) % acked.length) (by rw [hlen1]; exact Nat.mod_lt _ ha.1) (x % 64) (Nat.mod_lt _ (by decide))]
        cases hba : sliceBit acked ((x / 64) % acked.length) (x % 64)
        · simp only [hxr, and_self, decide_true, Bool.true_and, Bool.and_false, Bool.not_false,
            decide_eq_true_eq]
          exact ⟨x, hxr.1, hxr.2, rfl, rfl, trivial⟩
        · simp [hxr]
      · simp [hxr]
    · rw [htot', slicePopcount_eq_card r1 unaOrd.val highOrd.val hinv1]

end SelectiveProof
