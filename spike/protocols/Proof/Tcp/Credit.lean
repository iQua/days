import Proof.Tcp.Basic
import Proof.Tcp.Total

namespace TcpProof

open Aeneas Aeneas.Std Result Protocols RustTcp.tcp LeanGuard.Days.TcpEventLog

/-- All three inputs may be zero. Charging at least one byte per
    iteration suffices for termination even at a saturated window. -/
theorem credit_refines (m w c : U64) :
    ∃ x y, TcpReno.on_new_ack_loop m w c = ok (x, y) ∧
      Total.consumeRenoCredit w.val c.val m.val = (x.val, y.val) ∧
      y.val < max x.val 1 := by
  rw [TcpReno.on_new_ack_loop.eq_1, Total.consumeRenoCredit.eq_1]
  set bound := core.cmp.impls.OrdU64.max w 1#u64
  have bv : bound.val = max w.val 1 := by
    dsimp only [bound]
    rw [core.cmp.impls.OrdU64.max_val]
    rfl
  simp only [lift, bind_ok, ge_iff_le, UScalar.le_equiv, ← bv]
  by_cases h : bound.val ≤ c.val
  · obtain ⟨next, sub, nv, _⟩ := success (U64.sub_spec h)
    obtain ⟨x, y, run, eq, rem⟩ := credit_refines m (core.num.U64.saturating_add w m) next
    rw [sat_add, nv] at eq
    simp only [ite_eq_left h, ite_eq_right (Nat.not_lt.mpr h), sub, bind_ok]
    exact ⟨x, y, run, eq, rem⟩
  · have lt := Nat.lt_of_not_ge h
    simp only [ite_eq_left lt, ite_eq_right h]
    exact ⟨w, c, rfl, rfl, by rwa [← bv]⟩
termination_by c.val
decreasing_by omega

theorem original_eq (r : Row) (h : r.kind ≠ .newAck ∨ r.before.phase ≠ .congestionAvoidance) :
    renoExpected r = Total.renoExpected r := by
  cases hk : r.kind <;> cases hp : r.before.phase <;>
    simp only [renoExpected, Total.renoExpected, hk, hp]
  simp [hk, hp] at h

end TcpProof
