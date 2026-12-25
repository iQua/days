import Proof.Credit.Refund
import Proof.Dispatch.CreditArrival

/-! # What the specification says of a credit return

`refund_spec` and `credit_spec` say that the counter is that of the credit specification, in every run. -/

namespace DispatchProof.HostArm

open Aeneas Aeneas.Std Result RustTime DaysExecutor DispatchSpec EventProof FelProof.Live
open Model Completion SwitchArm

/-- **A successful refund is the one of the credit specification.** Only the balance of the counter changes. -/
theorem refund_spec {node : event.NodeId} {egress : event.LinkId} {header : image.CreditReturnHeader}
    {old credit : image.CreditEgressState} (run : scalar.credit.refund node egress old header = ok (.Ok (), credit)) :
    CreditProof.grant credit = CreditProof.grant old ∧
      CreditSpec.refund (CreditProof.grant old) egress.val header.controlled_link.val old.available_credits.val
        header.credits.val = some credit.available_credits.val ∧
      credit = { old with available_credits := credit.available_credits } := by
  have spec := CreditProof.refund_refines node egress old header
  split at spec
  · cases same (run.symm.trans spec)
  · rename_i value is
    obtain ⟨free, rfl, does⟩ := spec
    cases same (run.symm.trans does)
    exact ⟨rfl, is, rfl⟩

/-- The new counter is in the link control. -/
theorem counter_written (link : image.HostPfcState) (credit : image.CreditEgressState) :
    counterOf (withBalance link credit) = some credit := by
  obtain ⟨_, _, extra, _⟩ := link
  rcases extra with _ | (_ | _ | _) <;> rfl

/-- **A credit return follows the credit specification**, in every run. The counter takes the credits of its own link and never
    goes beyond the grant. No packet moves. The host gets a token if it has none and its card would take a packet, with the
    new counter (`tokenAt`). -/
theorem credit_spec {sent : Sent} {input : RoleState (family (Role Kept)) .host} {a : Raw} {plan : Plan (Role Kept .host)}
    {timer : Option ArmedTimer} (step : creditReplies sent .host input a plan timer) :
    ∃ packet header link old credit, ∃ token : Option event.PayloadId, Brings sent a packet ∧ packet.kind = .CreditReturn header ∧
      input.privateState.rest.state.pfc = some link ∧ counterOf link = some old ∧
      plan.rest.state.pfc.bind counterOf = some credit ∧ CreditProof.grant credit = CreditProof.grant old ∧
      CreditSpec.refund (CreditProof.grant old) input.privateState.rest.state.egress_link.val header.controlled_link.val
        old.available_credits.val header.credits.val = some credit.available_credits.val ∧
      token.map UScalar.val = tokenAt input plan.rest ∧ plan.wake = (input.privateState.wake || token.isSome) ∧
      plan.ops = token.toList.map (fun p => ⟨a.target, .TxReady, p, a.key.time_ns⟩) ∧
      plan.join.queue = input.serviceQueue ∧ timer = none := by
  obtain ⟨p, link, _, _, after, token, came, port, ⟨header, old, credit, kind, was, refund, rfl, rfl⟩, rfl, named, rfl, rfl⟩ := step
  obtain ⟨grants, value, _⟩ := refund_spec refund
  exact ⟨p, header, link, old, credit, token, came, kind, port, was, counter_written link credit, grants, value,
    named, rfl, rfl, rfl, rfl⟩

end DispatchProof.HostArm
