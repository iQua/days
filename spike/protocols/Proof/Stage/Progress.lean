import Proof.Stage.Guard

namespace StageProof

open Aeneas Aeneas.Std Result
open RustStage.image RustStage.stage_index
open LeanGuard.Shared LeanGuard.Days LeanGuard.Days.CollectiveEventLog

/-- All evidence and counter-transition conditions, excluding the three
    post-transition flags computed by the Rust guards. -/
def legalUpdate (r : Row) : Prop :=
  strictlyAscending r.localPredecessors = true ∧
  strictlyAscending r.inboundPredecessors = true ∧
  r.localRequired = r.localPredecessors.length ∧
  (r.beforeLocalComplete = true ↔ r.beforeLocalCompleted = r.localRequired) ∧
  r.beforeInboundComplete = inboundDone r r.beforeInboundBytes ∧
  match r.cause with
  | .localCompletion =>
      r.localPredecessors.contains r.causeFlowId = true ∧
      r.arrivalBytes = 0 ∧ r.segmentSequence = 0 ∧ r.segmentBytes = 0 ∧
      r.beforeLocalCompleted < r.localRequired ∧
      r.afterLocalCompleted = r.beforeLocalCompleted + 1 ∧
      r.afterInboundBytes = r.beforeInboundBytes
  | .inboundArrival =>
      r.inboundPredecessors.contains r.causeFlowId = true ∧
      (r.inboundPredecessors.length > 1 ∨ r.causeTotalBytes = r.inboundPredecessorBytes) ∧
      r.segmentBytes > 0 ∧ r.segmentSequence + r.segmentBytes ≤ r.causeTotalBytes ∧
      r.ackNumber = 0 ∧
      (r.causeKind = .notify ∨ r.causeOriginNs = 0 ∧ r.causeDelayNs = 0) ∧
      r.afterLocalCompleted = r.beforeLocalCompleted ∧
      r.beforeInboundComplete = false ∧
      r.beforeInboundBytes + r.arrivalBytes ≤ Collective.maxU64 ∧
      r.beforeInboundBytes < r.inboundPredecessorBytes ∧
      r.arrivalBytes ≤ r.inboundPredecessorBytes - r.beforeInboundBytes ∧
      r.afterInboundBytes = r.beforeInboundBytes + r.arrivalBytes

/-- LeanGuard treats an empty inbound set as complete without comparing
    totals. The minimal agreement condition is equality in that case. On
    a valid image with no inbound predecessors both totals are zero. -/
structure SameCounters (d : StageDependencies) (r : Row) : Prop where
  locals : count d.local = r.localPredecessors.length
  completed : d.local_completed.val = r.afterLocalCompleted
  required : d.inbound_predecessor_bytes.val = r.inboundPredecessorBytes
  received : d.inbound_bytes_received.val = r.afterInboundBytes
  noInbound : r.inboundPredecessors = [] → r.afterInboundBytes = r.inboundPredecessorBytes

private theorem bind_accepted (x : Except String Unit) (f : Unit → Except String Unit) :
    (x >>= f) = .ok () ↔ x = .ok () ∧ f () = .ok () := by
  cases x with
  | ok u => cases u; simp [Bind.bind, Except.bind]
  | error e => simp [Bind.bind, Except.bind]

private theorem require_accepted (line : Nat) (cond : Bool) (msg : String) :
    require line cond msg = .ok () ↔ cond = true := by
  cases cond <;> simp [require, Pure.pure, Except.pure]

private theorem flags_iff (r : Row) :
    checkProgress r = .ok () ↔
      legalUpdate r ∧
      (r.afterLocalComplete = true ↔ r.afterLocalCompleted = r.localPredecessors.length) ∧
      r.afterInboundComplete = inboundDone r r.afterInboundBytes ∧
      r.activated = (r.afterLocalComplete && r.afterInboundComplete) := by
  cases hc : r.cause <;>
    simp only [checkProgress, legalUpdate, hc, bind_accepted, require_accepted,
      decide_eq_true_eq, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', eq_iff_iff] <;>
    grind

theorem check_progress_refines (d : StageDependencies) (r : Row) (h : SameCounters d r) :
    checkProgress r = .ok () ↔
      legalUpdate r ∧ d.local_complete = ok r.afterLocalComplete ∧
      d.inbound_complete = ok r.afterInboundComplete ∧ d.prerequisites_complete = ok r.activated := by
  have hi : decide (d.inbound_bytes_received.val = d.inbound_predecessor_bytes.val) =
      inboundDone r r.afterInboundBytes := by
    rw [h.received, h.required, inboundDone]
    cases e : r.inboundPredecessors with
    | nil => simp [h.noInbound e]
    | cons => rfl
  rw [flags_iff, local_complete_refines, inbound_complete_refines, prerequisites_refine, ready,
    hi, h.completed, h.locals]
  simp only [Result.ok.injEq]
  grind

theorem index_refines (s : CollectiveStage) (r : Row) (h : SameCounters s.dependencies r)
    (accepted : checkProgress r = .ok ()) :
    releasable (some s) = ok (!s.activated && r.activated) := by
  have hp := ((check_progress_refines _ _ h).mp accepted).2.2.2
  simp only [releasable, core.option.Option.is_some_and,
    releasable.closure.Insts.CoreOpsFunctionFnOnceTupleCollectiveStageBool.call_once, hp]
  cases s.activated <;> rfl

end StageProof
