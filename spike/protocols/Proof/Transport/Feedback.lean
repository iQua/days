import Proof.Transport.Funs
import Batteries.Tactic.OpenPrivate
import LeanGuard.Days.TcpWitness

namespace TransportProof

open Aeneas Aeneas.Std Result RustTransport RustTransport.image
open LeanGuard.Days.Transport LeanGuard.Days.TcpEventLog
open private Flow Flow.sent LeanGuard.Days.TcpWitness.feedback from LeanGuard.Days.TcpWitness

def update (g : FlowGeneratorState) (n : U64) : FlowGeneratorState :=
  { g with feedback := {g.feedback with arrivals := n} }

/-- The early error leaves the entire generator unchanged. -/
theorem count_refines (g : FlowGeneratorState) (node : U64) :
    if g.feedback.arrivals.val < U64.max then
      ∃ n, scalar.apply_generator_feedback g node = ok (.Ok .None, update g n) ∧
        n.val = g.feedback.arrivals.val + 1
    else scalar.apply_generator_feedback g node = ok (.Err (.CounterOverflow node), g) := by
  have h := U64.checked_add_bv_spec g.feedback.arrivals 1#u64
  rw [show (1#u64).val = 1 from rfl] at h
  simp only [scalar.apply_generator_feedback, lift, bind_ok]
  cases added : U64.checked_add g.feedback.arrivals 1#u64 with
  | none =>
    rw [added] at h
    rw [ite_eq_right (by omega)]
    simp only [core.option.Option.ok_or, bind_ok, core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from, bind_tc_ok]
  | some n =>
    rw [added] at h
    rw [ite_eq_left (by omega)]
    simp only [core.option.Option.ok_or, bind_ok, core.result.Result.Insts.CoreOpsTry.branch]
    refine ⟨n, ?_, h.2.1⟩
    unfold update
    cases g.kind <;> rfl

theorem feedback_sender (src : Source) (f : Flow) (step : Step) (rows : List Row)
    (next : Flow) (rest : List Row) (send fill : Bool)
    (run : LeanGuard.Days.TcpWitness.feedback src f step rows = .ok (next, rest, send, fill)) :
    Flow.sent next = {Flow.sent f with arrivals := (Flow.sent f).arrivals +
      (if step.row.event.kind == "timeout" then 0 else 1)} := by
  simp only [LeanGuard.Days.TcpWitness.feedback, Bind.bind, Except.bind, Pure.pure, Except.pure] at run
  repeat' first | contradiction | split at run
  all_goals cases run; split <;> first | rfl | contradiction

/-- The Scalar counter hook runs on ACKs, including the stale branch.
    Its only possible failure is exactly the reference result exceeding
    one word. The timeout branch bypasses this hook. -/
theorem tcp_count_refines (src : Source) (f : Flow) (step : Step) (rows : List Row)
    (next : Flow) (rest : List Row) (send fill : Bool) (g : FlowGeneratorState) (node : U64)
    (same : g.feedback.arrivals.val = (Flow.sent f).arrivals)
    (run : LeanGuard.Days.TcpWitness.feedback src f step rows = .ok (next, rest, send, fill)) :
    if step.row.event.kind == "timeout" then Flow.sent next = Flow.sent f
    else if (Flow.sent next).arrivals ≤ U64.max then
      ∃ n, scalar.apply_generator_feedback g node = ok (.Ok .None, update g n) ∧
        n.val = (Flow.sent next).arrivals
    else scalar.apply_generator_feedback g node = ok (.Err (.CounterOverflow node), g) := by
  rw [feedback_sender _ _ _ _ _ _ _ _ run]
  split
  · rfl
  · simpa only [same, Nat.lt_iff_add_one_le] using count_refines g node

end TransportProof
