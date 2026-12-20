import Proof.Dcqcn.CoverageSpec
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Connect the independent rate source in bits to whole quanta. This
works both for integral DCQCN rates and for rational open-loop sources.
There is no upper bound on the deposit or starting balance here. -/

namespace DcqcnProof.Quanta
open SourceSpec

def holder (sent packets balance scale : ℕ) : Rate.Sender :=
  ⟨sent, packets, (balance : ℚ) / scale⟩

variable {r : Rate} {b gain scale : ℕ}

theorem enough (hs : 0 < scale) (hg : r.gain = (gain : ℚ) / scale) (head : ℕ) :
    (8 * (head : ℚ) ≤ (b : ℚ) / scale + r.gain) ↔ head * 8 * scale ≤ b + gain := by
  rw [hg, ← add_div, le_div_iff₀ (by positivity)]
  rw [show 8 * (head : ℚ) * scale = ((head * 8 * scale : ℕ) : ℚ) by push_cast; ring,
    ← Nat.cast_add]
  exact Nat.cast_le

theorem sent (hs : 0 < scale) (hg : r.gain = (gain : ℚ) / scale)
    (a n : ℕ) (ok : r.head a * 8 * scale ≤ b + gain) :
    r.tick (holder a n b scale) =
      (holder (a + r.head a) (n + 1) (b + gain - r.head a * 8 * scale) scale, true) := by
  have ready := (enough hs hg _).mpr ok
  simp only [Rate.tick, holder, ready, ↓reduceIte, Rate.Sender.mk.injEq, Prod.mk.injEq, true_and,
    and_true, Nat.cast_sub ok]
  rw [hg]
  push_cast
  field_simp

theorem blocked (hs : 0 < scale) (hg : r.gain = (gain : ℚ) / scale)
    (a n : ℕ) (no : ¬ r.head a * 8 * scale ≤ b + gain) :
    r.tick (holder a n b scale) = (holder a n (b + gain) scale, false) := by
  have wait := mt (enough hs hg _).mp no
  simp only [Rate.tick, holder, wait, ↓reduceIte]
  rw [hg, ← add_div, Nat.cast_add]

end DcqcnProof.Quanta
