import Proof.Credit.Units
import Proof.Pfc.ValidatedOrigin

namespace CreditProof

open Aeneas Aeneas.Std Result RustTime RustTime.event RustTime.image CreditSpec

private theorem mismatch (a b : LinkId) :
    core.cmp.PartialEq.ne.trait_default LinkId.Insts.CoreCmpPartialEqLinkId a b =
      ok (decide (a.val ≠ b.val)) := by
  simp [core.cmp.PartialEq.ne.trait_default, core.cmp.PartialEq.ne.default,
    LinkId.Insts.CoreCmpPartialEqLinkId.eq, UScalar.eq_equiv]

/-- Identical at the host and the switch, including wrong-link, empty,
overflowing and over-grant returns. Errors preserve the old counter. -/
theorem refund_refines (node : NodeId) (link : LinkId) (c : CreditEgressState)
    (h : CreditReturnHeader) :
    match refund (grant c) link.val h.controlled_link.val c.available_credits.val h.credits.val with
    | none => scalar.credit.refund node link c h = ok (.Err (.InvalidSchedulerState node), c)
    | some value => ∃ free : U64, free.val = value ∧
        scalar.credit.refund node link c h = ok (.Ok (), { c with available_credits := free }) := by
  simp only [refund, grant, scalar.credit.refund, mismatch, lift, bind_ok,
    UScalar.eq_equiv, show (0#u64).val = 0 from rfl, decide_eq_true_eq]
  by_cases positive : h.credits.val = 0
  · simp [positive]
  by_cases same : link.val = h.controlled_link.val
  · have pos : 0 < h.credits.val := by omega
    simp only [same, positive, pos, ne_eq, not_true_eq_false, ↓reduceIte, true_and]
    cases add : U64.checked_add c.available_credits h.credits with
    | none =>
      have big := U64.checked_add_bv_spec c.available_credits h.credits
      rw [add] at big
      have lim : c.initial_credits.val ≤ U64.max := by scalar_tac
      have over : ¬ c.available_credits.val + h.credits.val ≤ c.initial_credits.val := by omega
      simp [over, core.option.Option.ok_or, core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]
    | some x =>
      have sum := PfcControl.Validated.added add
      simp only [core.option.Option.ok_or, bind_ok, core.result.Result.Insts.CoreOpsTry.branch,
        gt_iff_lt, UScalar.lt_equiv, sum]
      split_ifs <;> first | rfl | exact ⟨x, sum, rfl⟩ | omega
  · simp [positive, same, Ne.symm same]

theorem receive_refines (node : NodeId) (c : CreditEgressState) (h : CreditReturnHeader)
    (s : Ledger) (free : s.free = c.available_credits.val)
    (whole : s.conserved (grant c)) (positive : 0 < h.credits.val)
    (flight : h.credits.val ≤ s.returning) :
    ∃ c', scalar.credit.refund node h.controlled_link c h = ok (.Ok (), c') ∧
      c'.available_credits.val = (s.receive h.credits.val).free ∧ grant c' = grant c ∧
      (s.receive h.credits.val).conserved (grant c') := by
  have spec := refund_of_conserved h.controlled_link.val whole positive flight
  rw [free] at spec
  have run := refund_refines node h.controlled_link c h
  rw [spec] at run
  obtain ⟨n, val, result⟩ := run
  exact ⟨_, result, val, rfl, receive_conserved whole flight⟩

/-- Both callers claim at most one ready token. Pending survives a
duplicate opportunity. Its label is only a request for a new decision. -/
theorem claim_refines (candidate busy : Option PayloadId) (pending : Bool) :
    ∃ issued, scalar.credit.claim candidate busy pending = ok (issued, pending || issued.isSome) ∧
      issued.map UScalar.val = claim busy.isSome pending (candidate.map UScalar.val) := by
  cases candidate <;> cases busy <;> cases pending <;> exact ⟨_, rfl, rfl⟩

end CreditProof
