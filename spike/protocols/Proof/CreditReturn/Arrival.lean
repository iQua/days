import Proof.CreditReturn.Conservation

namespace CreditReturnProof

open Aeneas Aeneas.Std Result RustCreditReturn.image RustCreditReturn.scalar
open RustCreditReturn.model RustCreditReturn.scalar.TransitionState

/-- The two extracted closures passed to Option::filter after the
    checked addition, at scalar.rs:3707 and :4008. -/
def cap : NodeKind → U64 → U64 → Result Bool
  | .Switch => switch_credit_return_arrival.closure_2.Insts.CoreOpsFunctionFnOnceTupleShared3U64Bool.call_once
  | .Host => host_credit_return_arrival.closure_1.Insts.CoreOpsFunctionFnOnceTupleShared3U64Bool.call_once

theorem cap_exact (kind : NodeKind) (initial available : U64) :
    cap kind initial available = ok (decide (available.val ≤ initial.val)) := by
  cases kind <;> simp [cap,
    switch_credit_return_arrival.closure_2.Insts.CoreOpsFunctionFnOnceTupleShared3U64Bool.call_once,
    host_credit_return_arrival.closure_1.Insts.CoreOpsFunctionFnOnceTupleShared3U64Bool.call_once,
    UScalar.le_equiv]

/-- Inline credit arithmetic once the header's egress has been resolved.
    Models the zero guard, checked addition, extracted cap and error,
    excluding lookups, marking the payload terminal and scheduling. -/
def restore (kind : NodeKind) (node : U64) (e : CreditEgressState) (h : CreditReturnHeader) :
    Result (core.result.Result CreditEgressState ExecutionError) := do
  if h.credits = 0#u64 then ok (.Err (.InvalidSchedulerState node))
  else
    match U64.checked_add e.available_credits h.credits with
    | none => ok (.Err (.InvalidSchedulerState node))
    | some updated =>
      let pass ← cap kind e.initial_credits updated
      if pass then ok (.Ok {e with available_credits := updated})
      else ok (.Err (.InvalidSchedulerState node))

theorem restore_exact (kind : NodeKind) (node : U64) (e : CreditEgressState)
    (h : CreditReturnHeader) :
    let n := e.available_credits.val + h.credits.val
    if h.credits.val = 0 ∨ e.initial_credits.val < n then
      restore kind node e h = ok (.Err (.InvalidSchedulerState node))
    else ∃ updated : U64, updated.val = n ∧
      restore kind node e h = ok (.Ok {e with available_credits := updated}) := by
  have spec := U64.checked_add_bv_spec e.available_credits h.credits
  have bound : e.initial_credits.val ≤ U64.max := by
    rw [U64.max_eq]
    exact U64.le_max e.initial_credits
  simp only [restore, UScalar.eq_equiv, show (0#u64).val = 0 from rfl]
  by_cases zero : h.credits.val = 0
  · simp [zero]
  cases add : U64.checked_add e.available_credits h.credits with
  | none =>
    rw [add] at spec
    rw [ite_eq_left (Or.inr (by omega)), ite_eq_right zero]
  | some u =>
    rw [add] at spec
    rw [ite_eq_right zero]
    simp only [cap_exact, bind_ok, decide_eq_true_eq]
    split
    · rw [ite_eq_right (by omega)]
    · rw [ite_eq_left (by omega)]
      exact ⟨u, spec.2.1, rfl⟩

/-- Consume a positive header already counted in returns. The room in
    the credit pool follows from conservation, with no separate cap or
    overflow hypothesis. -/
theorem restore_preserves (kind : NodeKind) (node : U64) (e : CreditEgressState)
    (h : CreditReturnHeader) (data returns rest : U128) (ss : List CreditIngressState)
    (valid : Accepts h.controlled_link e data returns ss)
    (counted : returns.val = rest.val + h.credits.val)
    (positive : 0 < h.credits.val) :
    ∃ updated : U64, updated.val = e.available_credits.val + h.credits.val ∧
      restore kind node e h = ok (.Ok {e with available_credits := updated}) ∧
      Accepts h.controlled_link {e with available_credits := updated} data rest ss := by
  rw [accepts_iff, total] at valid
  have run := restore_exact kind node e h
  dsimp only at run
  rw [ite_eq_right (by omega)] at run
  obtain ⟨u, hu, ok⟩ := run
  refine ⟨u, hu, ok, ?_⟩
  rw [accepts_iff, total]
  dsimp only
  omega

end CreditReturnProof
