import Proof.Device.Record

namespace DeviceProof
open Aeneas Aeneas.Std Result RustDevice RustDevice.device_credit

def flag : Nat := 2^63

theorem untagged (x : U64) :
    x &&& 9223372036854775808#u64 = 0#u64 ↔ x.val < flag := by
  rw [UScalar.eq_equiv, UScalar.val_and]
  change (x.val &&& 2^63) = 0 ↔ x.val < 2^63
  constructor
  · intro h
    by_contra! hi
    have bound : x.val < 2^(63+1) := by have := U64.le_max x; omega
    have test := Nat.testBit_of_two_pow_le_and_two_pow_add_one_gt hi bound
    have both := congrArg (fun n : Nat => n.testBit 63) h
    simp only [Nat.testBit_and, Nat.testBit_two_pow_self, test] at both
    contradiction
  · intro lo
    apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.testBit_and, Nat.testBit_two_pow]
    by_cases h : 63 = i
    · subst i
      simp [Nat.testBit_lt_two_pow lo]
    · simp [h]

theorem decode (x : U64) :
    pfc_region_offset x =
      ok (if x.val < flag then some (UScalar.cast .Usize x) else none) ∧
    credit_region_offset x =
      ok (if flag ≤ x.val ∧ x.val < 2^64 - 1
          then some (UScalar.cast .Usize (x &&& 9223372036854775807#u64)) else none) := by
  have flagEq : CREDIT_REGION_FLAG = ok 9223372036854775808#u64 := by
    rw [CREDIT_REGION_FLAG]
    rfl
  have maskEq : CREDIT_REGION_OFFSET_MASK = ok 9223372036854775807#u64 := by
    rw [CREDIT_REGION_OFFSET_MASK, flagEq, bind_ok]
    rfl
  have absent : x = NONE ↔ x.val = 2^64 - 1 := by
    rw [NONE, UScalar.eq_equiv]
    rfl
  have bound : x.val < 2^64 := by have := U64.le_max x; omega
  simp only [pfc_region_offset, credit_region_offset, absent, flagEq, maskEq, bind_ok,
    lift, bne_iff_ne, ne_eq, untagged]
  unfold flag
  split_ifs <;> first | exact ⟨rfl, rfl⟩ | omega

theorem encode (i : Usize) :
    if i.val < flag - 1 then
      ∃ x, encode_credit_region_offset i = ok (.Ok x) ∧ x.val = i.val + flag
    else encode_credit_region_offset i = ok (.Err "device credit region offset collides with tag bit") := by
  have flagEq : CREDIT_REGION_FLAG = ok 9223372036854775808#u64 := by
    rw [CREDIT_REGION_FLAG]
    rfl
  have sub : 9223372036854775808#u64 - 1#u64 = ok 9223372036854775807#u64 := by rfl
  have wide : (UScalar.cast .U64 i).val = i.val := by
    rw [UScalar.cast_val_eq, UScalarTy.U64_numBits_eq, Nat.mod_eq_of_lt]
    have bound : i.val < 2 ^ System.Platform.numBits := BitVec.isLt i.bv
    rcases System.Platform.numBits_eq with h | h <;> rw [h] at bound <;> omega
  simp only [encode_credit_region_offset, U64.Insts.CoreConvertTryFromUsizeTryFromIntError.try_from,
    lift, bind_ok, core.result.Result.map_err, core.result.Result.Insts.CoreOpsTry.branch,
    flagEq, sub, ge_iff_le, UScalar.le_equiv, wide, to_owned_literal]
  split
  next small =>
    rw [ite_eq_right (by change ¬9223372036854775807 ≤ i.val; unfold flag at small; omega)]
    refine ⟨_, rfl, ?_⟩
    rw [UScalar.val_or, wide]
    exact Nat.or_two_pow_eq_add_of_lt (n := 63) (by unfold flag at small; omega)
  next large =>
    rw [ite_eq_left (by change 9223372036854775807 ≤ i.val; unfold flag at large; omega)]

theorem disjoint (x : U64) :
    (pfc_region_offset x = ok none ∨ credit_region_offset x = ok none) ∧
    (pfc_region_offset x = ok none ∧ credit_region_offset x = ok none ↔ x.val = 2^64 - 1) := by
  rw [(decode x).1, (decode x).2]
  have bound := U64.le_max x
  unfold flag
  split_ifs <;> simp <;> omega

theorem round_trip (i : Usize) (x : U64) (enc : encode_credit_region_offset i = ok (.Ok x)) :
    pfc_region_offset x = ok none ∧ credit_region_offset x = ok (some i) := by
  have h := encode i
  split at h
  next small =>
    obtain ⟨a, found, val⟩ := h
    rw [found] at enc
    cases Result.ok_injective enc
    rw [(decode x).1, (decode x).2]
    unfold flag at *
    rw [ite_eq_right (by omega), ite_eq_left (by omega)]
    have low : (x &&& 9223372036854775807#u64).val = i.val := by
      rw [UScalar.val_and, val]
      change ((i.val + 2^63) &&& (2^63 - 1)) = i.val
      rw [Nat.and_two_pow_sub_one_eq_mod, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    refine ⟨rfl, congrArg (fun v => ok (some v)) ?_⟩
    rw [UScalar.eq_equiv, UScalar.cast_val_eq, low]
    exact Nat.mod_eq_of_lt (BitVec.isLt i.bv)
  next =>
    rw [h] at enc
    cases Result.ok_injective enc

end DeviceProof
