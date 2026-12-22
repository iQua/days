import Proof.Swift.Arith

/-!
# Signal provenance and wire timestamping (Falcon §10.1, Table 16)

Proves exact bit-packing round-trips for `SwiftAckHeader::meta` and exact
refinement of `stamp_data_departure` (`T1`) and `stamp_feedback_departure` (`T3`),
including double-stamp and non-monotone timestamp refusals.
-/

namespace SwiftProof

open Aeneas Aeneas.Std Result Protocols RustSwift SwiftSpec

set_option maxHeartbeats 800000

def refusalOf : swift.SwiftRefusal → SwiftSpec.Refusal
  | .NonMonotoneTimestamp => .nonMonotoneTimestamp
  | .UnstampedPacket => .unstampedPacket
  | .DoubleStampedPacket => .doubleStampedPacket
  | .InconsistentPacket => .inconsistentPacket
  | .InvalidState => .invalidState
  | .TimeOverflow => .timeOverflow
  | .CounterOverflow => .counterOverflow

def feedbackKindOf : swift.SwiftFeedbackKind → SwiftSpec.FeedbackKind
  | .Ack => .ack
  | .Nack => .nack
  | .ResourceNack => .resourceNack

def dataHeaderOf (h : image.SwiftDataHeader) : SwiftSpec.DataHeader :=
  { psn := h.psn.val
    t1Ns := h.t1_ns.val
    retransmission := h.retransmission
    departed := h.departed }

def ackMetaTimeNat (m : Nat) : Nat := m % 2 ^ 56
def ackMetaLevelNat (m : Nat) : Nat := (m / 2 ^ 56) % 32
def ackMetaDepartedNat (m : Nat) : Bool := decide ((m / 2 ^ 61) % 2 = 1)
def ackMetaValidNat (m : Nat) : Bool := decide (m < 2 ^ 62)

def feedbackHeaderOf (k : swift.SwiftFeedbackKind) (h : image.SwiftAckHeader) :
    SwiftSpec.FeedbackHeader :=
  { kind := feedbackKindOf k
    acknowledgment := h.acknowledgment.val
    t1Ns := h.t1_ns.val
    turnaroundOrT2Ns := ackMetaTimeNat h.meta.val
    rxBufferLevel := ackMetaLevelNat h.meta.val
    departed := ackMetaDepartedNat h.meta.val }

theorem nat_testBit_iff_mod (n i : Nat) : n.testBit i = decide ((n / 2 ^ i) % 2 = 1) := by
  rw [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.and_comm 1, Nat.and_one_is_mod]
  have h2 : (n / 2 ^ i) % 2 = 0 ∨ (n / 2 ^ i) % 2 = 1 := by omega
  rcases h2 with e | e <;> simp [e]

private theorem nat_testBit_lt_pow2 {n k : Nat} (h : n < 2 ^ k) {i : Nat} (hi : k ≤ i) :
    n.testBit i = false := by
  rw [nat_testBit_iff_mod]
  have hpow : 2 ^ k ≤ 2 ^ i := Nat.pow_le_pow_right (by omega) hi
  rw [Nat.div_eq_of_lt (by omega)]; rfl

private theorem nat_and_zero_of_disjoint {a b : Nat}
    (h : ∀ i, a.testBit i = true → b.testBit i = false) : a &&& b = 0 := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and, Nat.zero_testBit]
  cases ha : a.testBit i
  · rfl
  · rw [h i ha]; rfl

theorem nat_or_eq_add_of_and_eq_zero : ∀ a b : Nat, a &&& b = 0 → a ||| b = a + b := by
  intro a
  induction a using Nat.strongRecOn with
  | ind a ih =>
    intro b h0
    by_cases ha0 : a = 0
    · subst ha0; simp
    · have hlt : a / 2 < a := Nat.div_lt_self (Nat.pos_of_ne_zero ha0) (by decide)
      have hdiv0 : (a / 2) &&& (b / 2) = 0 := by
        apply Nat.eq_of_testBit_eq
        intro i
        rw [Nat.testBit_and, Nat.zero_testBit, Nat.testBit_div_two, Nat.testBit_div_two]
        have := congrArg (fun x => x.testBit (i + 1)) h0
        simpa [Nat.testBit_and] using this
      have hrec := ih (a / 2) hlt (b / 2) hdiv0
      have hmod0 : (a % 2) &&& (b % 2) = 0 := by
        have := congrArg (fun x => x.testBit 0) h0
        rw [Nat.testBit_and, Nat.zero_testBit, nat_testBit_iff_mod, nat_testBit_iff_mod] at this
        simp only [Nat.pow_zero, Nat.div_one] at this
        have ha2 : a % 2 = 0 ∨ a % 2 = 1 := by omega
        have hb2 : b % 2 = 0 ∨ b % 2 = 1 := by omega
        rcases ha2 with ea | ea <;> rcases hb2 with eb | eb <;> simp_all
      have hdiv_or : (a ||| b) / 2 = (a / 2) ||| (b / 2) := by
        apply Nat.eq_of_testBit_eq
        intro i
        rw [Nat.testBit_div_two, Nat.testBit_or, Nat.testBit_or, Nat.testBit_div_two, Nat.testBit_div_two]
      have hmod_or : (a ||| b) % 2 = (a % 2) ||| (b % 2) := by
        have htb := Nat.testBit_or a b 0
        rw [nat_testBit_iff_mod, nat_testBit_iff_mod, nat_testBit_iff_mod] at htb
        simp only [Nat.pow_zero, Nat.div_one] at htb
        have h1 : (a ||| b) % 2 = 0 ∨ (a ||| b) % 2 = 1 := by omega
        have h2 : a % 2 = 0 ∨ a % 2 = 1 := by omega
        have h3 : b % 2 = 0 ∨ b % 2 = 1 := by omega
        rcases h1 with e1 | e1 <;> rcases h2 with e2 | e2 <;> rcases h3 with e3 | e3 <;> simp_all
      have hlow : (a % 2) ||| (b % 2) = a % 2 + b % 2 := by
        have h2 : a % 2 = 0 ∨ a % 2 = 1 := by omega
        have h3 : b % 2 = 0 ∨ b % 2 = 1 := by omega
        rcases h2 with e2 | e2 <;> rcases h3 with e3 | e3 <;> simp_all
      have hdm := Nat.div_add_mod (a ||| b) 2
      have hdma := Nat.div_add_mod a 2
      have hdmb := Nat.div_add_mod b 2
      omega

theorem nat_or_eq_add_of_disjoint {a b : Nat}
    (h : ∀ i, a.testBit i = true → b.testBit i = false) : a ||| b = a + b :=
  nat_or_eq_add_of_and_eq_zero a b (nat_and_zero_of_disjoint h)

theorem ack_meta_valid_refines (m : U64) :
    swift.ack_meta_valid m = ok (ackMetaValidNat m.val) := by
  unfold swift.ack_meta_valid ackMetaValidNat
  rw [swift_meta_reserved_mask_ok]
  simp only [lift, bind_ok]
  congr 1
  apply decide_eq_decide.mpr
  have hm : m.val < 2 ^ 64 := by
    have := m.hBounds; rw [UScalarTy.U64_numBits_eq] at this; exact this
  have hval : (m &&& U64.ofNat (2 ^ 64 - 2 ^ 62) (by decide)).val =
      m.val &&& (2 ^ 64 - 2 ^ 62) := by
    rw [UScalar.val_and]; rfl
  have hmask_tb : ∀ i, (2 ^ 64 - 2 ^ 62 : Nat).testBit i = decide (62 ≤ i ∧ i < 64) := by
    intro i
    by_cases h62 : i < 62
    · rw [nat_testBit_iff_mod]
      have hsplit : 2 ^ 64 - 2 ^ 62 = 3 * 2 ^ 62 := by decide
      have hpow : 2 ^ 62 = 2 ^ i * 2 ^ (62 - i) := by rw [← pow_add]; congr 1; omega
      have hdiv : (2 ^ 64 - 2 ^ 62) / 2 ^ i = 3 * 2 ^ (62 - i) := by
        rw [hsplit, hpow, ← Nat.mul_assoc, Nat.mul_comm 3 (2 ^ i), Nat.mul_assoc,
          Nat.mul_div_cancel_left _ (by positivity)]
      have heven : 2 ∣ 2 ^ (62 - i) := by
        have : 62 - i = (61 - i) + 1 := by omega
        rw [this, pow_succ]; exact Nat.dvd_mul_left _ _
      have hmod0 : (3 * 2 ^ (62 - i)) % 2 = 0 :=
        Nat.dvd_iff_mod_eq_zero.mp (Nat.dvd_trans heven (Nat.dvd_mul_left _ _))
      rw [hdiv, hmod0]; simp [show ¬ (62 ≤ i) by omega]
    · by_cases h64 : i < 64
      · have hcases : i = 62 ∨ i = 63 := by omega
        rcases hcases with rfl | rfl <;> decide
      · have hlt : 2 ^ 64 - 2 ^ 62 < 2 ^ 64 := by decide
        rw [nat_testBit_lt_pow2 hlt (Nat.not_lt.mp h64)]
        simp [h64]
  constructor
  · intro heq
    have h0 : m.val &&& (2 ^ 64 - 2 ^ 62) = 0 := by rw [← hval, heq]; rfl
    have h62 : m.val.testBit 62 = false := by
      have := congrArg (fun x => x.testBit 62) h0
      rw [Nat.testBit_and, hmask_tb 62] at this; simpa using this
    have h63 : m.val.testBit 63 = false := by
      have := congrArg (fun x => x.testBit 63) h0
      rw [Nat.testBit_and, hmask_tb 63] at this; simpa using this
    rw [nat_testBit_iff_mod] at h62 h63
    simp only [decide_eq_false_iff_not] at h62 h63
    omega
  · intro hlt
    apply UScalar.eq_of_val_eq
    rw [hval, show (0#u64).val = 0 from rfl]
    apply nat_and_zero_of_disjoint
    intro i hi
    rw [hmask_tb i]
    by_cases h62 : i < 62
    · simp [show ¬ (62 ≤ i) by omega]
    · have := nat_testBit_lt_pow2 hlt (Nat.not_lt.mp h62)
      rw [hi] at this; cases this

theorem ack_meta_time_refines (m : U64) :
    ∃ r, swift.ack_meta_time m = ok r ∧ r.val = ackMetaTimeNat m.val := by
  unfold swift.ack_meta_time ackMetaTimeNat
  rw [swift_time_mask_ok]
  simp only [bind_ok]
  refine ⟨m &&& U64.ofNat maxSwiftTimeNs (by decide), rfl, ?_⟩
  rw [UScalar.val_and]
  exact Nat.and_two_pow_sub_one_eq_mod m.val 56

theorem ack_meta_level_refines (m : U64) :
    ∃ r, swift.ack_meta_level m = ok r ∧ r.val = ackMetaLevelNat m.val := by
  unfold swift.ack_meta_level ackMetaLevelNat
  obtain ⟨shifted, hsh, hshv, _⟩ := success (U64.ShiftRight_spec (x := m) (y := swift.SWIFT_LEVEL_SHIFT)
    (by rw [level_shift_val]; decide))
  simp only [hsh, lift, bind_ok]
  have hmask : (shifted &&& swift.SWIFT_LEVEL_MASK).val = (m.val / 2 ^ 56) % 32 := by
    rw [UScalar.val_and, hshv, level_shift_val, level_mask_val, Nat.shiftRight_eq_div_pow]
    exact Nat.and_two_pow_sub_one_eq_mod (m.val / 2 ^ 56) 5
  have hle : (shifted &&& swift.SWIFT_LEVEL_MASK).val ≤ U8.max := by
    rw [hmask, U8.max_eq]; omega
  refine ⟨UScalar.cast .U8 (shifted &&& swift.SWIFT_LEVEL_MASK), rfl, ?_⟩
  rw [cast_u64_u8 hle, hmask]

theorem ack_meta_departed_refines (m : U64) :
    swift.ack_meta_departed m = ok (ackMetaDepartedNat m.val) := by
  unfold swift.ack_meta_departed ackMetaDepartedNat
  rw [swift_departed_bit_ok]
  simp only [lift, bind_ok]
  congr 1
  have hval : (m &&& U64.ofNat (2 ^ 61) (by decide)).val = m.val &&& 2 ^ 61 := by
    rw [UScalar.val_and]; rfl
  have hbit : m.val &&& 2 ^ 61 = if (m.val / 2 ^ 61) % 2 = 1 then 2 ^ 61 else 0 := by
    apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.testBit_and, Nat.testBit_two_pow]
    by_cases hi : i = 61
    · subst hi
      rw [nat_testBit_iff_mod]
      by_cases h1 : (m.val / 2 ^ 61) % 2 = 1
      · rw [ite_eq_left h1, Nat.testBit_two_pow]; simp only [h1, decide_true, Bool.and_self]
      · rw [ite_eq_right h1]; simp only [h1, decide_false, Nat.zero_testBit, Bool.false_and]
    · have hne : decide (61 = i) = false := decide_eq_false (Ne.symm hi)
      rw [hne, Bool.and_false]
      split
      · rw [Nat.testBit_two_pow, hne]
      · simp
  by_cases h1 : (m.val / 2 ^ 61) % 2 = 1
  · simp only [h1, decide_true, bne_iff_ne, ne_eq]
    intro heq
    have : m.val &&& 2 ^ 61 = 0 := by rw [← hval, heq]; rfl
    rw [hbit, ite_eq_left h1] at this; omega
  · simp only [h1, decide_false, bne_eq_false_iff_eq]
    apply UScalar.eq_of_val_eq
    rw [hval, hbit, ite_eq_right h1]; rfl

theorem pack_ack_meta_refines (t : U64) (lvl : U8) (dep : Bool)
    (ht : t.val ≤ SwiftSpec.maxSwiftTimeNs) (hlvl : lvl.val ≤ SwiftSpec.maxRxLevel) :
    ∃ m, swift.pack_ack_meta t lvl dep = ok m ∧
      ackMetaValidNat m.val = true ∧
      ackMetaTimeNat m.val = t.val ∧
      ackMetaLevelNat m.val = lvl.val ∧
      ackMetaDepartedNat m.val = dep := by
  unfold swift.pack_ack_meta
  rw [swift_time_mask_ok]
  simp only [lift, bind_ok]
  obtain ⟨shl, hshl, hshlv, _⟩ := success (U64.ShiftLeft_spec
    (x := UScalar.cast .U64 lvl &&& swift.SWIFT_LEVEL_MASK)
    (y := swift.SWIFT_LEVEL_SHIFT)
    (by rw [level_shift_val]; decide))
  simp only [hshl, bind_ok]
  have hdep : (if dep then swift.SWIFT_DEPARTED_BIT else ok 0#u64) =
      ok (if dep then U64.ofNat (2 ^ 61) (by decide) else 0#u64) := by
    cases dep <;> simp [swift_departed_bit_ok]
  rw [hdep]
  simp only [bind_ok]
  have ht_lt : t.val < 2 ^ 56 := by simp only [SwiftSpec.maxSwiftTimeNs] at ht; omega
  have hl_lt : lvl.val < 32 := by simp only [SwiftSpec.maxRxLevel] at hlvl; omega
  have ht_eq : (t &&& U64.ofNat SwiftSpec.maxSwiftTimeNs (by decide)).val = t.val := by
    rw [UScalar.val_and]
    change t.val &&& (2 ^ 56 - 1) = t.val
    rw [Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt ht_lt]
  have hlvl_mask : (UScalar.cast .U64 lvl &&& swift.SWIFT_LEVEL_MASK).val = lvl.val := by
    rw [UScalar.val_and, cast_u8_u64, level_mask_val]
    rw [Nat.and_two_pow_sub_one_eq_mod lvl.val 5, Nat.mod_eq_of_lt hl_lt]
  have hshl_eq : shl.val = lvl.val * 2 ^ 56 := by
    rw [hshlv, hlvl_mask, level_shift_val, Nat.shiftLeft_eq, U64.size, U64.numBits]
    exact Nat.mod_eq_of_lt (by simp only [UScalarTy.U64_numBits_eq]; omega)
  have h1_disj : ∀ i, t.val.testBit i = true → (lvl.val * 2 ^ 56).testBit i = false := by
    intro i hi
    by_cases h56 : i < 56
    · rw [nat_testBit_iff_mod]
      have hdiv : (lvl.val * 2 ^ 56) / 2 ^ i = lvl.val * 2 ^ (56 - i) := by
        have hsplit : 2 ^ 56 = 2 ^ i * 2 ^ (56 - i) := by rw [← pow_add]; congr 1; omega
        rw [hsplit, ← Nat.mul_assoc, Nat.mul_comm lvl.val (2 ^ i), Nat.mul_assoc,
          Nat.mul_div_cancel_left _ (by positivity)]
      rw [hdiv]
      have heven : 2 ∣ 2 ^ (56 - i) := by
        have : 56 - i = (55 - i) + 1 := by omega
        rw [this, pow_succ]; exact Nat.dvd_mul_left _ _
      have : (lvl.val * 2 ^ (56 - i)) % 2 = 0 :=
        Nat.dvd_iff_mod_eq_zero.mp (Nat.dvd_trans heven (Nat.dvd_mul_left _ _))
      simp [this]
    · have := nat_testBit_lt_pow2 ht_lt (Nat.not_lt.mp h56)
      rw [hi] at this; cases this
  have htl_val : ((t &&& U64.ofNat SwiftSpec.maxSwiftTimeNs (by decide)) ||| shl).val =
      t.val + lvl.val * 2 ^ 56 := by
    rw [UScalar.val_or, ht_eq, hshl_eq]
    exact nat_or_eq_add_of_disjoint h1_disj
  have htl_lt : t.val + lvl.val * 2 ^ 56 < 2 ^ 61 := by omega
  let dval : Nat := if dep then 2 ^ 61 else 0
  have hd_eq : (if dep then U64.ofNat (2 ^ 61) (by decide) else 0#u64).val = dval := by
    cases dep <;> rfl
  have h2_disj : ∀ i, (t.val + lvl.val * 2 ^ 56).testBit i = true → dval.testBit i = false := by
    intro i hi
    by_cases h61 : i < 61
    · cases dep
      · simp [dval]
      · simp only [dval, ↓reduceIte, Nat.testBit_two_pow]; exact decide_eq_false (by omega)
    · have := nat_testBit_lt_pow2 htl_lt (Nat.not_lt.mp h61)
      rw [hi] at this; cases this
  have hm_val : (((t &&& U64.ofNat SwiftSpec.maxSwiftTimeNs (by decide)) ||| shl) |||
      (if dep then U64.ofNat (2 ^ 61) (by decide) else 0#u64)).val =
      t.val + lvl.val * 2 ^ 56 + dval := by
    rw [UScalar.val_or, htl_val, hd_eq]
    exact nat_or_eq_add_of_disjoint h2_disj
  refine ⟨_, rfl, ?_, ?_, ?_, ?_⟩
  · unfold ackMetaValidNat; rw [hm_val]
    cases dep <;> simp only [dval, ↓reduceIte, Bool.false_eq_true, decide_eq_true_eq] <;> omega
  · unfold ackMetaTimeNat; rw [hm_val]
    cases dep <;> simp only [dval, ↓reduceIte, Bool.false_eq_true] <;> omega
  · unfold ackMetaLevelNat; rw [hm_val]
    cases dep <;> simp only [dval, ↓reduceIte, Bool.false_eq_true] <;> omega
  · unfold ackMetaDepartedNat; rw [hm_val]
    cases dep
    · simp only [dval, Bool.false_eq_true, ↓reduceIte, decide_eq_false_iff_not]; omega
    · simp only [dval, ↓reduceIte, decide_eq_true_eq]; omega

/-- `stamp_data_departure` matches `SwiftSpec.stampDataDeparture` on every header and timestamp,
    including double-stamp and out-of-range refusals. -/
theorem stamp_data_departure_refines (h : image.SwiftDataHeader) (now : U64) :
    ∃ res, swift.stamp_data_departure h now = ok res ∧
      match res, SwiftSpec.stampDataDeparture (dataHeaderOf h) now.val with
      | .Ok h', .ok sh' => dataHeaderOf h' = sh'
      | .Err e, .error se => refusalOf e = se
      | _, _ => False := by
  unfold swift.stamp_data_departure SwiftSpec.stampDataDeparture
  cases hd : h.departed
  · rw [swift_max_time_ns_ok]
    simp only [dataHeaderOf, hd, Bool.false_eq_true, ↓reduceIte, bind_ok]
    by_cases hgt : now > U64.ofNat SwiftSpec.maxSwiftTimeNs (by decide)
    · have hgt' : now.val > SwiftSpec.maxSwiftTimeNs := hgt
      exact ⟨.Err .NonMonotoneTimestamp, by simp [hgt], by simp [hgt', refusalOf]⟩
    · have hle' : ¬ now.val > SwiftSpec.maxSwiftTimeNs := hgt
      exact ⟨.Ok { h with t1_ns := now, departed := true }, by simp [hgt], by simp [hle']⟩
  · exact ⟨.Err .DoubleStampedPacket, by simp, by simp [dataHeaderOf, hd, refusalOf]⟩

/-- `stamp_feedback_departure` matches `SwiftSpec.stampFeedbackDeparture` on every valid-metadata
    feedback header (and refuses invalid reserved metadata bits with `InconsistentPacket`). -/
theorem stamp_feedback_departure_refines (k : swift.SwiftFeedbackKind)
    (h : image.SwiftAckHeader) (now : U64) :
    if ackMetaValidNat h.meta.val then
      ∃ res, swift.stamp_feedback_departure h now = ok res ∧
        match res, SwiftSpec.stampFeedbackDeparture (feedbackHeaderOf k h) now.val with
        | .Ok h', .ok sh' => ackMetaValidNat h'.meta.val = true ∧ feedbackHeaderOf k h' = sh'
        | .Err e, .error se => refusalOf e = se
        | _, _ => False
    else
      swift.stamp_feedback_departure h now = ok (.Err .InconsistentPacket) := by
  unfold swift.stamp_feedback_departure
  rw [ack_meta_valid_refines]
  simp only [bind_ok]
  cases hv : ackMetaValidNat h.meta.val
  · simp
  · simp only [↓reduceIte]
    rw [ack_meta_departed_refines]
    simp only [bind_ok]
    unfold SwiftSpec.stampFeedbackDeparture
    cases hdep : ackMetaDepartedNat h.meta.val
    · simp only [feedbackHeaderOf, hdep, Bool.false_eq_true, ↓reduceIte]
      obtain ⟨t2, ht2, ht2v⟩ := ack_meta_time_refines h.meta
      rw [ht2]
      simp only [bind_ok]
      by_cases hlt : now < t2
      · have hlt' : now.val < ackMetaTimeNat h.meta.val := by rw [← ht2v]; exact hlt
        exact ⟨.Err .NonMonotoneTimestamp, by simp [hlt], by simp [hlt', refusalOf]⟩
      · have hge' : ackMetaTimeNat h.meta.val ≤ now.val := by
          rw [← ht2v]; exact Nat.not_lt.mp hlt
        rw [swift_max_time_ns_ok]
        simp only [hlt, ↓reduceIte, bind_ok]
        by_cases hgt : now > U64.ofNat SwiftSpec.maxSwiftTimeNs (by decide)
        · have hgt' : now.val > SwiftSpec.maxSwiftTimeNs := hgt
          exact ⟨.Err .NonMonotoneTimestamp, by simp [hgt], by simp [hgt', refusalOf]⟩
        · have hle' : now.val ≤ SwiftSpec.maxSwiftTimeNs := Nat.not_lt.mp hgt
          obtain ⟨turn, hturn, hturnv, _⟩ := success (U64.sub_spec (x := now) (y := t2)
            (by rw [ht2v]; exact hge'))
          have hturn_le : turn.val ≤ SwiftSpec.maxSwiftTimeNs := by omega
          have hnotgt : ¬ (turn > U64.ofNat SwiftSpec.maxSwiftTimeNs (by decide)) := by
            intro hc; have : turn.val > SwiftSpec.maxSwiftTimeNs := hc; omega
          obtain ⟨lvl, hlvl, hlvlv⟩ := ack_meta_level_refines h.meta
          have hlvl_le : lvl.val ≤ SwiftSpec.maxRxLevel := by
            rw [hlvlv, ackMetaLevelNat, SwiftSpec.maxRxLevel]; omega
          obtain ⟨m', hm', hm'v, hm't, hm'l, hm'd⟩ :=
            pack_ack_meta_refines turn lvl true hturn_le hlvl_le
          refine ⟨.Ok { h with «meta» := m' }, by simp only [hgt, ↓reduceIte, hturn, hnotgt, hlvl, hm', bind_ok], ?_⟩
          simp only [show ¬ (now.val < ackMetaTimeNat h.meta.val ∨ now.val > SwiftSpec.maxSwiftTimeNs) by omega,
            show ¬ (now.val - ackMetaTimeNat h.meta.val > SwiftSpec.maxSwiftTimeNs) by omega, ↓reduceIte]
          refine ⟨hm'v, ?_⟩
          simp only [hm't, hm'l, hm'd, hturnv, ht2v, hlvlv]
    · exact ⟨.Err .DoubleStampedPacket, by simp, by simp [feedbackHeaderOf, hdep, refusalOf]⟩

end SwiftProof
