import Proof.CreditReturn.Checked
import Proof.Words

namespace CreditReturnProof

open Aeneas Aeneas.Std Result RustCreditReturn.image RustCreditReturn.scalar

theorem sumLink_append (link : U64) (pre rest : List CreditIngressState) :
    sumLink link (pre ++ rest) = sumLink link pre + sumLink link rest := by
  induction pre <;> simp_all [sumLink, Nat.add_assoc]

/-- The projection of one planned header to the return count at a given
    link. Mirrors validate.rs:7497–7512 once the frame is in flight. -/
def sentOn (link : U64) : Option CreditReturnPlan → U64
  | some p => if p.header.controlled_link = link then p.header.credits else 0#u64
  | none => 0#u64

/-- Holds for every queried link and every arrangement of other trackers.
    Neither uniqueness nor a common unit size across links is required. -/
theorem release_balance (flow bytes node link : U64) (s t : CreditIngressState)
    (p : Option CreditReturnPlan) (pre rest : List CreditIngressState)
    (run : release flow bytes node s = ok (.Ok p, t)) :
    sumLink link (pre ++ t :: rest) + (sentOn link p).val =
      sumLink link (pre ++ s :: rest) := by
  obtain ⟨o, v, ho, hv, he⟩ := release_spec flow bytes node s p t run
  rw [sumLink_append, sumLink_append, sumLink, sumLink]
  have zero : (0#u64).val = 0 := rfl
  split at he <;> cases he <;> by_cases hit : s.controlled_link = link <;>
    simp [sentOn, plan, balance, hit, zero] <;> omega

/-- Only the packet's own occupancy and a defined unit computation are
    needed in addition to the validator equation. The pending addition
    cannot overflow, even before a required flush. -/
theorem release_safe (flow bytes node : U64) (s : CreditIngressState)
    (e : CreditEgressState) (data returns : U128) (pre rest : List CreditIngressState)
    (valid : Accepts s.controlled_link e data returns (pre ++ s :: rest))
    (defined : ¬ (bytes.val ≠ 0 ∧ s.unit_bytes.val = 0))
    (enough : cost s bytes ≤ s.occupancy_units.val) :
    ∃ p t, release flow bytes node s = ok (.Ok p, t) := by
  rw [release_succeeds_iff]
  refine ⟨defined, enough, ?_⟩
  rw [accepts_iff, total, sumLink_append, sumLink, ite_eq_left rfl, balance] at valid
  have bound := U64.le_max e.initial_credits
  rw [U64.max_eq]
  omega

/-- Post the frame to the in-flight count with the actual u128 addition.
    Other constituents of this link's equation are fixed. No assumption
    that emitting or scheduling the corresponding event succeeds. -/
theorem release_preserves (flow bytes node link : U64) (s t : CreditIngressState)
    (p : Option CreditReturnPlan) (e : CreditEgressState) (data returns : U128)
    (pre rest : List CreditIngressState)
    (valid : Accepts link e data returns (pre ++ s :: rest))
    (run : release flow bytes node s = ok (.Ok p, t)) :
    ∃ next, returns + wide (sentOn link p) = ok next ∧
      next.val = returns.val + (sentOn link p).val ∧
      Accepts link e data next (pre ++ t :: rest) := by
  have shift := release_balance flow bytes node link s t p pre rest run
  rw [accepts_iff, total] at valid
  have room : returns.val + (wide (sentOn link p)).val ≤ U128.max := by
    rw [wide, core.convert.num.FromU128U64.from_val_eq, U128.max_eq]
    have bound := U64.le_max e.initial_credits
    omega
  obtain ⟨next, add, hv⟩ := Protocols.success (U128.add_spec room)
  rw [wide, core.convert.num.FromU128U64.from_val_eq] at hv
  refine ⟨next, add, hv, ?_⟩
  rw [accepts_iff, total]
  omega

end CreditReturnProof
