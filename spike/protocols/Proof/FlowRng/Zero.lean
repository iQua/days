import Proof.FlowRng.Draw

namespace FlowRngProof
open Aeneas Aeneas.Std Result RustFlowRng
open LeanGuard.Days SplitMix

private theorem unmix (x k inv : Nat) (h : x < modulus) (unit : wrap (k * inv) = 1)
    (zero : wrap (x * k) = 0) : x = 0 := by
  unfold wrap at *
  have eq := congrArg (fun y => y * inv % modulus) zero
  rw [Nat.mod_mul_mod, Nat.mul_assoc, ← Nat.mul_mod_mod, unit, Nat.mul_one, Nat.mod_eq_of_lt h,
    Nat.zero_mul, Nat.zero_mod] at eq
  exact eq

private theorem clear (x k : Nat) (pos : 0 < k) (h : x ^^^ (x >>> k) = 0) : x = 0 := by
  have eq := congrArg (fun y => x ^^^ y) h
  rw [← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor, Nat.xor_zero, Nat.shiftRight_eq_div_pow] at eq
  by_contra ne
  exact (Nat.div_lt_self (Nat.pos_of_ne_zero ne) (Nat.one_lt_two_pow (Nat.ne_of_gt pos))).ne eq

private theorem small (x k : Nat) (h : x < modulus) : x ^^^ (x >>> k) < modulus := by
  apply Nat.xor_lt_two_pow h
  rw [Nat.shiftRight_eq_div_pow]
  exact lt_of_le_of_lt (Nat.div_le_self _ _) h

/-- Both multipliers are units modulo 2^64. An output of zero therefore
    requires a zero input to the SplitMix finalizer. -/
theorem finish_zero (x : Nat) (h : x < modulus) (zero : finish x = 0) : x = 0 := by
  let a := wrap ((x ^^^ (x >>> 30)) * 0xbf58476d1ce4e5b9)
  let b := wrap ((a ^^^ (a >>> 27)) * 0x94d049bb133111eb)
  have ha : a < modulus := Nat.mod_lt _ (by decide)
  have hb := clear b 31 (by decide) zero
  have h1 := unmix _ 0x94d049bb133111eb 0x319642b2d24d8ec3 (small a 27 ha) (by decide) hb
  have h2 := unmix _ 0xbf58476d1ce4e5b9 0x96de1b173f119089 (small x 30 h) (by decide)
    (clear a 27 (by decide) h1)
  exact clear x 30 (by decide) h2

def advance (x : U64) := core.num.U64.wrapping_add x 11400714819323198485#u64

theorem advance_val (x : U64) : (advance x).val = wrap (x.val + golden) := by
  rw [advance, core.num.U64.wrapping_add_val_eq, UScalar.size_def]
  rfl

theorem adjacent (x : U64) :
    EcmpProof.word x ≠ 0#u64 ∨ EcmpProof.word (advance x) ≠ 0#u64 := by
  by_contra! h
  have a := congrArg UScalar.val h.1
  have b := congrArg UScalar.val h.2
  rw [EcmpProof.word_val, mix, ← advance_val] at a b
  have eq : (advance x).val = 0 := finish_zero _ (advance x).bv.isLt a
  have eq' : (advance (advance x)).val = 0 := finish_zero _ (advance (advance x)).bv.isLt b
  rw [advance_val, eq] at eq'
  exact (by decide : wrap (0 + golden) ≠ 0) eq'
end FlowRngProof
