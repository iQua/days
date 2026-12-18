import Proof.TcpTimer.Radix
import Proof.Words

namespace TcpTimerProof
open Aeneas.Std Result RustTcpTimer.fel

/-- For timestamps beyond the current floor, the index is the position
    of the highest bit at which the two timestamps differ. -/
def bucket (time floor : U64) := Nat.log 2 (time.val ^^^ floor.val)

private theorem same_high (x y n : Nat) :
    x ^^^ y < 2^n ↔ x / 2^n = y / 2^n := by
  rw [← Nat.div_eq_zero_iff_lt (by positivity)]
  simp only [← Nat.shiftRight_eq_div_pow, Nat.shiftRight_xor_distrib, Nat.xor_eq_zero_iff]

theorem bucket_order {a b floor : U64} (hb : floor.val < b.val)
    (index : bucket a floor < bucket b floor) : a.val < b.val := by
  have high : a.val / 2^(bucket b floor) = floor.val / 2^(bucket b floor) :=
    (same_high _ _ _).mp (Nat.lt_pow_of_log_lt (by decide) index)
  have different : b.val / 2^(bucket b floor) ≠ floor.val / 2^(bucket b floor) := by
    rw [Ne, ← (same_high _ _ _)]
    apply Nat.not_lt.mpr
    exact Nat.pow_log_le_self 2 (by rw [Ne, Nat.xor_eq_zero_iff]; omega)
  by_contra h
  apply different
  apply Nat.le_antisymm _ (Nat.div_le_div_right (Nat.le_of_lt hb))
  exact (Nat.div_le_div_right (Nat.le_of_not_gt h)).trans (Nat.le_of_eq high)

theorem bucket_bound (time floor : U64) : bucket time floor < 64 := by
  unfold bucket
  by_cases h : time.val ^^^ floor.val = 0
  · simp [h]
  apply Nat.log_lt_of_lt_pow h
  have t := U64.le_max time
  have f := U64.le_max floor
  exact Nat.xor_lt_two_pow (by omega) (by omega)

theorem bucket_index (time floor : U64) (later : floor.val < time.val) :
    ∃ i, RadixFutureEvents.bucket_index time floor = ok i ∧
      i.val = bucket time floor ∧ i.val < 64 := by
  have bound := bucket_bound time floor
  have ne : (time ^^^ floor).bv ≠ 0 := by
    intro eq
    have zero : (time ^^^ floor).val = 0 := congrArg BitVec.toNat eq
    rw [UScalar.val_xor, Nat.xor_eq_zero_iff] at zero
    omega
  have leading : (core.num.U64.leading_zeros (time ^^^ floor)).val =
      63 - bucket time floor := by
    change (BitVec.ofNat 32 (Aeneas.Std.BitVec.leadingZeros (time ^^^ floor).bv)).toNat = _
    rw [BitVec.toNat_ofNat, Aeneas.Std.BitVec.leadingZeros, ite_eq_right ne]
    change (64 - Nat.log 2 (time ^^^ floor).val - 1) % 2^32 = _
    rw [UScalar.val_xor]
    unfold bucket at *
    omega
  have fits : (core.num.U64.leading_zeros (time ^^^ floor)).val ≤ (63#u32).val := by
    rw [leading]
    exact Nat.sub_le 63 _
  obtain ⟨i, sub, val, _⟩ := Protocols.success (UScalar.sub_spec fits)
  have cast : (UScalar.cast .Usize i).val = bucket time floor := by
    rw [UScalar.cast_val_eq, val, leading, UScalarTy.Usize_numBits_eq, show (63#u32).val = 63 from rfl]
    rcases System.Platform.numBits_eq with h | h <;> rw [h] <;> omega
  refine ⟨_, ?_, cast, cast.symm ▸ bound⟩
  have gt : time > floor := later
  simp [RadixFutureEvents.bucket_index, massert, gt, lift, sub]

theorem bucket_not_later (time floor : U64) (early : time.val ≤ floor.val) :
    RadixFutureEvents.bucket_index time floor = fail .assertionFailure := by
  have ngt : ¬ time > floor := Nat.not_lt.mpr early
  simp [RadixFutureEvents.bucket_index, massert, ngt]

end TcpTimerProof
