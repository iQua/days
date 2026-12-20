import Proof.Tcp.Spec

/-! RFC 5681 §3.1 byte counting in closed form: the counter left over is below the final
window, the window never shrinks, and every counted byte is either spent on a whole window
(each adding one SMSS, up to the 64-bit limit) or left over. -/

namespace TcpProof

open TcpSpec

/-- The bytes spent while growing from `w` with `n` increments of `smss`. -/
def spent (smss w : ℕ) : ℕ → ℕ
  | 0 => 0
  | n + 1 => max w 1 + spent smss (sat (w + smss)) n

/-- The window after `n` increments. -/
def grown (smss w : ℕ) : ℕ → ℕ
  | 0 => w
  | n + 1 => grown smss (sat (w + smss)) n

theorem count_closed (smss w c : ℕ) :
    ∃ n, count smss w c = (grown smss w n, c - spent smss w n) ∧ spent smss w n ≤ c ∧
      c - spent smss w n < max (grown smss w n) 1 := by
  induction c using Nat.strong_induction_on generalizing w with
  | _ c ih =>
    rw [count]
    split_ifs with h
    · exact ⟨0, rfl, Nat.zero_le _, h⟩
    · obtain ⟨n, e, le, lt⟩ := ih (c - max w 1) (by omega) (sat (w + smss))
      refine ⟨n + 1, ?_, ?_, ?_⟩
      · rw [e]; simp only [grown, spent]; congr 1; omega
      · simp only [spent]; omega
      · simp only [grown, spent]; omega

end TcpProof
