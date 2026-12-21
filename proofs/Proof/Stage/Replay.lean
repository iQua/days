import Batteries.Tactic.OpenPrivate
import LeanGuard.Days.CollectiveEventLog
import Proof.Roce.Check
import Proof.Stage.OrderSpec

/-! Per-transition agreement with the unchanged LeanGuard collective checker.
The checker also enforces structural, transport and provenance rules that are
independent of the two counters. -/
namespace StageProof.Replay

open LeanGuard.Days LeanGuard.Days.CollectiveEventLog

private theorem bind_unit (x : Except String Unit) (f : Unit → Except String Unit) :
    (x >>= f) = .ok () ↔ x = .ok () ∧ f () = .ok () := by
  cases x <;> simp [Bind.bind, Except.bind]

def prior (r : Row) : StageSpec.Counts := ⟨r.beforeLocalCompleted, r.beforeInboundBytes⟩
def post (r : Row) : StageSpec.Counts := ⟨r.afterLocalCompleted, r.afterInboundBytes⟩
def required (r : Row) : StageSpec.Counts := ⟨r.localRequired, r.inboundPredecessorBytes⟩
def step (r : Row) : StageSpec.Progress :=
  match r.cause with
  | .localCompletion => .completed
  | .inboundArrival => .delivered r.arrivalBytes

/-- Every accepted progress row advances the waiting counter exactly as in
the spec. With no inbound parents the empty frontier has zero required and
delivered bytes, the representation used by the runtime. -/
theorem progress (r : Row) (empty : r.inboundPredecessors = [] →
    r.inboundPredecessorBytes = 0 ∧ r.afterInboundBytes = 0)
    (h : checkProgress r = .ok ()) :
    StageSpec.waiting (required r) (prior r) (step r) = true ∧
    post r = StageSpec.advance (prior r) (step r) ∧
    r.activated = StageSpec.ready (required r) (post r) := by
  have inbound : inboundDone r r.afterInboundBytes =
      decide (r.afterInboundBytes = r.inboundPredecessorBytes) := by
    cases he : r.inboundPredecessors with
    | nil => simp [inboundDone, he, (empty he).1, (empty he).2]
    | cons => simp [inboundDone, he]
  have flags : (decide (r.afterLocalCompleted = r.localRequired) &&
      decide (r.afterInboundBytes = r.inboundPredecessorBytes)) =
      StageSpec.ready (required r) (post r) := by
    apply Bool.eq_iff_iff.mpr
    simp [StageSpec.ready, required, post]
  rw [← flags]
  cases cause : r.cause <;>
    simp only [checkProgress, cause, bind_unit, RoceProof.require_last_iff, Bool.and_eq_true,
      decide_eq_true_eq, inbound] at h <;>
    simp only [step, cause, StageSpec.advance, StageSpec.waiting,
      required, prior, post, StageSpec.Counts.mk.injEq] <;> grind

theorem timer (t : StageSpec.Timer) (now stop host width cursor : Nat) :
    let r := StageSpec.release t now stop host width cursor
    Collective.computeTimerAfter now t.waitNs stop = (r.status, r.deadline) := by
  simp only [Collective.computeTimerAfter, StageSpec.release]
  split <;> rfl

def Released (r : Row) (t : StageSpec.Timer) : Prop :=
  checkProgress r = .ok () ∧ r.afterPacketsEmitted = 0 ∧ r.afterBytesEmitted = 0 ∧
    ∀ host width cursor,
      let out := StageSpec.release t r.key.timeNs r.stopTimeNs host width cursor
      (r.afterStatus, r.afterNextTimeNs) = (out.status, out.deadline)

private theorem of_timer (r : Row) (t : StageSpec.Timer)
    (progress : checkProgress r = .ok ()) (packets : r.afterPacketsEmitted = 0)
    (bytes : r.afterBytesEmitted = 0)
    (hs : r.afterStatus = (Collective.computeTimerAfter r.key.timeNs t.waitNs r.stopTimeNs).1)
    (hd : r.afterNextTimeNs = (Collective.computeTimerAfter r.key.timeNs t.waitNs r.stopTimeNs).2) :
    Released r t := by
  refine ⟨progress, packets, bytes, fun host width cursor => ?_⟩
  rw [hs, hd]
  exact timer t _ _ host width cursor

theorem compute (r : Row) (active : r.activated = true)
    (h : checkComputeRow r = .ok ()) :
    Released r (.compute r.durationNs) ∧ r.key.timeNs + r.durationNs ≤ Collective.maxU64 := by
  simp only [checkComputeRow, active, ite_true, bind_unit, RoceProof.require_last_iff,
    Bool.and_eq_true, decide_eq_true_eq] at h
  refine ⟨of_timer _ _ ?_ ?_ ?_ ?_ ?_, ?_⟩ <;> (try simp only [StageSpec.Timer.waitNs]) <;> grind

/-- Whatever schedule-specific checks precede the common fields, success
of the whole row entails success of the shared transport check. -/
private theorem transport_fields (r : Row) (a : Collective.Algorithm) (p : Collective.Phase)
    (h : checkTransportRow r a p = .ok ()) : checkTransportFields r a p = .ok () := by
  unfold checkTransportRow at h
  grind [bind_unit]

open private checkCarrier from LeanGuard.Days.CollectiveEventLog

private theorem notify_lead (r : Row) (a : Collective.Algorithm)
    (kind : r.stageKind = .notify) (h : checkCarrier r a = .ok ()) :
    r.intervalNs ≤ r.durationNs := by
  simp only [checkCarrier, kind, reduceCtorEq, ite_true, ite_false] at h
  grind [bind_unit, RoceProof.require_last_iff]

theorem notify (r : Row) (a : Collective.Algorithm) (p : Collective.Phase)
    (kind : r.stageKind = .notify) (active : r.activated = true)
    (h : checkTransportRow r a p = .ok ()) :
    Released r (.notify r.intervalNs (r.durationNs - r.intervalNs) r.chunkBytes) ∧
      r.intervalNs ≤ r.durationNs := by
  have fields := transport_fields r a p h
  simp only [checkTransportFields, kind, active, ite_true, bind_unit, RoceProof.require_last_iff,
    Bool.and_eq_true, decide_eq_true_eq] at fields
  refine ⟨of_timer _ _ ?_ ?_ ?_ ?_ ?_, notify_lead r a kind ?_⟩ <;>
    (try simp only [StageSpec.Timer.waitNs]) <;> grind

theorem local_timer (idx : LookupIndex) (r : Row) (cause : r.cause = .localCompletion)
    (isTimer : causeIsTimer r = true) (h : checkLocalSignal idx r = .ok ()) :
    r.ackNumber = 0 ∧ 0 < r.causeDelayNs ∧ r.key.timeNs = r.causeOriginNs + r.causeDelayNs ∧
      ∀ q, idx.activatedByFlow.get? r.causeFlowId = some q →
        r.causeOriginNs = q.key.timeNs ∧
        ((q.stageKind = .compute ∧ r.causeDelayNs = q.durationNs) ∨
         (q.stageKind = .notify ∧ r.causeDelayNs = q.intervalNs)) := by
  simp only [checkLocalSignal, cause, isTimer, ite_true, bind_unit, RoceProof.require_last_iff,
    Bool.and_eq_true, decide_eq_true_eq] at h
  refine ⟨by grind, by grind, by grind, ?_⟩
  intro q hq
  simp only [hq, RoceProof.require_last_iff, Bool.and_eq_true, Bool.or_eq_true,
    decide_eq_true_eq] at h
  grind

theorem delivery (idx : LookupIndex) (r q : Row) (cause : r.cause = .inboundArrival)
    (kind : r.causeKind = .notify) (logged : idx.activatedByFlow.get? r.causeFlowId = some q)
    (h : checkNotifyDelivery idx r = .ok ()) :
    q.stageKind = .notify ∧ r.causeCollectiveId = some q.collectiveId ∧
      r.causeOriginNs = q.key.timeNs ∧ r.causeDelayNs = q.durationNs ∧
      r.key.timeNs = q.key.timeNs + q.durationNs := by
  simp only [checkNotifyDelivery, cause, kind, logged, ite_true, bind_unit,
    RoceProof.require_last_iff, Bool.and_eq_true, decide_eq_true_eq] at h
  grind

end StageProof.Replay
