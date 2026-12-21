import Proof.Trees.Funs
import Proof.Trees.Laws
import Proof.Words

/-! The pre-allocation check and the stripe check use the same byte and
stage limits as the schedule, including the first unrepresentable count. -/

namespace TreeProof

open Aeneas Aeneas.Std Result Protocols RustTrees TreeSpec

theorem widen (x : U32) : (UScalar.cast .U64 x).val = x.val := by
  rw [UScalar.cast_val_mod_pow_of_inBounds_eq]; scalar_tac

theorem max32 : (core.num.U32.MAX).val = 2^32-1 := by
  simp [core.num.U32.MAX]; decide

theorem bounds {p : Profile} (hf : p.fits = true) :
    2 ≤ p.ranks ∧ 2 ≤ p.channels ∧ p.channels % 2 = 0 ∧ p.channels ≤ p.total ∧
    p.total < 2^64 ∧ 2 * (p.ranks - 1) * p.channels < 2^32 ∧
    2 * p.ranks < 2^32 ∧ p.channels < 2^32 := by
  simp only [Profile.fits, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hf
  obtain ⟨⟨⟨⟨⟨⟨hn, _⟩, hc⟩, he⟩, hs⟩, ht⟩, hm⟩ := hf
  have := Nat.mul_le_mul_left (2 * (p.ranks - 1)) hc
  have := Nat.mul_le_mul_right p.channels (show 1 ≤ 2 * (p.ranks - 1) by omega)
  omega

private theorem count_limit (n c : Nat) (hc : 2 ≤ c) :
    n - 1 ≤ (2^32 - 1) / 2 / c ↔ n < 2^32 ∧ 2 * (n - 1) * c < 2^32 := by
  rw [Nat.le_div_iff_mul_le (by omega), Nat.le_div_iff_mul_le (by decide)]
  rw [Nat.mul_assoc, Nat.mul_comm c, ← Nat.mul_assoc, Nat.mul_comm (n-1) 2]
  have := Nat.mul_le_mul_left (2 * (n - 1)) hc
  omega

theorem fits_refines (n : U64) (c : U32) (total : U64) (heads : List Nat) :
    trees.fits n c total = ok (Profile.fits ⟨n.val, heads, c.val, total.val⟩) := by
  have ht : total.val < 2^64 := by scalar_tac
  by_cases hn : 2 ≤ n.val
  · have hnr : n ≥ 2#u64 := by scalar_tac
    by_cases hc : 2 ≤ c.val
    · have hcr : c ≥ 2#u32 := by scalar_tac
      obtain ⟨i, hi, iv⟩ := success (UScalar.rem_spec c (y := 2#u32) (by scalar_tac))
      obtain ⟨x, hx, xv, _⟩ := success (UScalar.sub_spec (x := n) (y := 1#u64) (by scalar_tac))
      obtain ⟨y, hy, yv⟩ := UScalar.div_spec core.num.U32.MAX (y := 2#u32) (by scalar_tac)
      obtain ⟨z, hz, zv⟩ := UScalar.div_spec y (y := c) (by omega)
      have even : i = 0#u32 ↔ c.val % 2 = 0 := by rw [UScalar.eq_equiv, iv]; simp
      have size : UScalar.cast .U64 c ≤ total ↔ c.val ≤ total.val := by
        change (UScalar.cast .U64 c).val ≤ total.val ↔ _; rw [widen]
      have count : x ≤ UScalar.cast .U64 z ↔
          n.val < 2^32 ∧ 2 * (n.val - 1) * c.val < 2^32 := by
        change x.val ≤ (UScalar.cast .U64 z).val ↔ _
        rw [widen, zv, yv, max32, xv]
        exact count_limit n.val c.val hc
      simp only [trees.fits, hnr, hcr, ↓reduceIte, hi, bind_ok, even, lift, size, hx, hy, hz, count]
      by_cases he : c.val % 2 = 0 <;> by_cases hs : c.val ≤ total.val <;>
        simp [Profile.fits, hn, hc, he, hs, show total.val < 18446744073709551616 from ht]
    · have hcr : ¬ c ≥ 2#u32 := by scalar_tac
      simp [trees.fits, hnr, hcr, Profile.fits, hc]
  · have hnr : ¬ n ≥ 2#u64 := by scalar_tac
    simp [trees.fits, hnr, Profile.fits, hn]

end TreeProof
