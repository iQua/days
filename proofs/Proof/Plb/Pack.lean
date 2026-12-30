import Proof.Plb.Step

/-!
# The label in the kind word of a device record

The word keeps the kind, the label and what lies around them: `with_label` changes bits 15 to 47 only, and `label_in` reads
back exactly the label.
-/

namespace PlbProof

open Aeneas Aeneas.Std Result Protocols RustTime

private theorem has_label_ok : plb.KIND_HAS_LABEL = ok 32768#u64 := by
  obtain ⟨r, hr, hv, _⟩ := success (U64.ShiftLeft_IScalar_spec 1#u64 15#i32 (by decide) (by decide))
  unfold plb.KIND_HAS_LABEL
  rw [hr, (UScalar.eq_equiv r 32768#u64).mpr (by rw [hv]; simp [U64.size, U64.numBits])]

private theorem shift_val : plb.KIND_LABEL_SHIFT.val = 16 := by simp [plb.KIND_LABEL_SHIFT]

private theorem label_mask_ok : plb.KIND_LABEL_MASK = ok 281474976645120#u64 := by
  obtain ⟨r, hr, hv, _⟩ := success (U64.ShiftLeft_spec 4294967295#u64 plb.KIND_LABEL_SHIFT (by rw [shift_val]; decide))
  unfold plb.KIND_LABEL_MASK
  rw [hr, (UScalar.eq_equiv r 281474976645120#u64).mpr (by rw [hv, shift_val]; simp [U64.size, U64.numBits])]

private theorem testBit_top (x : U64) {i : Nat} (hi : 64 ≤ i) : x.val.testBit i = false := by
  apply Nat.testBit_lt_two_pow
  have := u64_lt x
  calc x.val < 2 ^ 64 := this
    _ ≤ 2 ^ i := Nat.pow_le_pow_right (by decide) hi

private theorem keep_bits : ∀ i < 64, (18446462598732873727 : Nat).testBit i = !decide (15 ≤ i ∧ i < 48) := by decide

private theorem flag_bits (i : Nat) : (32768 : Nat).testBit i = decide (i = 15) := by
  rw [show (32768 : Nat) = 2 ^ 15 from rfl, Nat.testBit_two_pow]
  exact decide_eq_decide.mpr eq_comm

private theorem keep_mask : (~~~(32768#u64 ||| 281474976645120#u64)).val = 18446462598732873727 := by
  simp only [UScalar.val, UScalar.bv_not, UScalar.bv_or]
  rfl

/-- **The kind word with a label, bit by bit**: bit 15 is set, bits 16 to 47 are the label, all others are those of the word
before. -/
theorem with_label_bits (word : U64) (label : U32) :
    ∃ r, plb.with_label word label = ok r ∧
      ∀ i, r.val.testBit i =
        if i = 15 then true else if 16 ≤ i ∧ i < 48 then label.val.testBit (i - 16) else word.val.testBit i := by
  have hl := u32_lt label
  have hwide : (UScalar.cast .U64 label).val = label.val := by
    apply UScalar.cast_val_mod_pow_of_inBounds_eq; scalar_tac
  obtain ⟨high, hhigh, vhigh, _⟩ := success (U64.ShiftLeft_spec (UScalar.cast .U64 label) plb.KIND_LABEL_SHIFT
    (by rw [shift_val]; decide))
  have vhigh' : high.val = label.val <<< 16 := by
    rw [vhigh, hwide, shift_val, Nat.shiftLeft_eq]
    apply Nat.mod_eq_of_lt
    simp only [U64.size, U64.numBits, UScalarTy.U64_numBits_eq]
    omega
  refine ⟨word &&& ~~~(32768#u64 ||| 281474976645120#u64) ||| 32768#u64 ||| high,
    by simp only [plb.with_label, has_label_ok, label_mask_ok, lift, bind_ok, hhigh], ?_⟩
  intro i
  rw [UScalar.val_or, UScalar.val_or, UScalar.val_and, keep_mask, vhigh']
  simp only [Nat.testBit_or, Nat.testBit_and, Nat.testBit_shiftLeft, UScalar.ofNatCore_val_eq, flag_bits]
  by_cases h64 : i < 64
  · rw [keep_bits i h64]
    by_cases h1 : i = 15
    · simp [h1]
    · by_cases h2 : 16 ≤ i
      · by_cases h3 : i < 48
        · have : 15 ≤ i := by omega
          simp [h1, h2, h3, this]
        · have hzero : label.val.testBit (i - 16) = false := by
            apply Nat.testBit_lt_two_pow
            calc label.val < 2 ^ 32 := hl
              _ ≤ 2 ^ (i - 16) := Nat.pow_le_pow_right (by decide) (by omega)
          simp [h1, h3, hzero]
      · have : ¬ 15 ≤ i := by omega
        simp [h1, h2, this]
  · have hzero : label.val.testBit (i - 16) = false := by
      apply Nat.testBit_lt_two_pow
      calc label.val < 2 ^ 32 := hl
        _ ≤ 2 ^ (i - 16) := Nat.pow_le_pow_right (by decide) (by omega)
    simp [testBit_top word (Nat.not_lt.mp h64), hzero, show i ≠ 15 by omega, show ¬ i < 48 by omega]

/-- What `label_in` reads: bit 15 says whether there is a label, bits 16 to 47 are the label. -/
theorem label_in_refines (word : U64) :
    ∃ r, plb.label_in word = ok r ∧
      r.map (·.val) = if word.val.testBit 15 then some (word.val / 2 ^ 16 % 2 ^ 32) else none := by
  have hflag : (word &&& 32768#u64 = 0#u64) ↔ word.val.testBit 15 = false := by
    rw [UScalar.eq_equiv, UScalar.val_and]
    have : (32768#u64).val = 2 ^ 15 := by simp
    rw [this, Nat.and_two_pow]
    cases word.val.testBit 15 <;> simp
  obtain ⟨down, hdown, vdown, _⟩ := success (U64.ShiftRight_spec word plb.KIND_LABEL_SHIFT (by rw [shift_val]; decide))
  unfold plb.label_in
  simp only [has_label_ok, lift, bind_ok]
  by_cases h : word &&& 32768#u64 = 0#u64
  · exact ⟨none, by rw [ite_eq_left h], by simp [hflag.mp h]⟩
  · refine ⟨some (UScalar.cast .U32 down), by rw [ite_eq_right h]; simp only [hdown, bind_ok], ?_⟩
    have hset : word.val.testBit 15 = true := by
      cases hb : word.val.testBit 15 with
      | true => rfl
      | false => exact absurd (hflag.mpr hb) h
    rw [ite_eq_left hset, Option.map_some, UScalar.cast_val_eq, vdown, shift_val, Nat.shiftRight_eq_div_pow]
    rfl

/-- **Packing and unpacking**: the label comes back, whatever the word was before. -/
theorem label_in_with_label (word : U64) (label : U32) :
    ∃ r, plb.with_label word label = ok r ∧ plb.label_in r = ok (some label) := by
  obtain ⟨r, hr, hbits⟩ := with_label_bits word label
  obtain ⟨back, hback, vback⟩ := label_in_refines r
  refine ⟨r, hr, ?_⟩
  rw [hback]
  have hset : r.val.testBit 15 = true := by rw [hbits]; simp
  have hvalue : r.val / 2 ^ 16 % 2 ^ 32 = label.val := by
    apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow, hbits]
    by_cases hi : i < 32
    · simp [hi, show ¬ i + 16 = 15 by omega, show i + 16 < 48 by omega]
    · have : label.val.testBit i = false := by
        apply Nat.testBit_lt_two_pow
        calc label.val < 2 ^ 32 := u32_lt label
          _ ≤ 2 ^ i := Nat.pow_le_pow_right (by decide) (by omega)
      simp [hi, this]
  rw [ite_eq_left hset, hvalue] at vback
  cases back with
  | none => simp at vback
  | some b =>
    simp only [Option.map_some, Option.some.injEq] at vback
    rw [(UScalar.eq_equiv b label).mpr vback]

/-- A packet keeps its kind: the bits below 15 and above 47 stay. -/
theorem with_label_keeps (word : U64) (label : U32) :
    ∃ r, plb.with_label word label = ok r ∧
      r.val % 2 ^ 15 = word.val % 2 ^ 15 ∧ r.val / 2 ^ 48 = word.val / 2 ^ 48 := by
  obtain ⟨r, hr, hbits⟩ := with_label_bits word label
  refine ⟨r, hr, ?_, ?_⟩ <;> apply Nat.eq_of_testBit_eq <;> intro i
  · rw [Nat.testBit_mod_two_pow, Nat.testBit_mod_two_pow, hbits]
    by_cases hi : i < 15
    · simp [hi, show ¬ i = 15 by omega, show ¬ 16 ≤ i by omega]
    · simp [hi]
  · rw [Nat.testBit_div_two_pow, Nat.testBit_div_two_pow, hbits]
    simp [show ¬ i + 48 = 15 by omega]

end PlbProof
