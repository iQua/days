import Proof.Queue.Input
import Proof.Queue.Require

namespace EcnProof

open LeanGuard.Shared LeanGuard.Days.AqmEventLog

def port (r : Row) := (r.nodeId, r.queueId)

def continues (p r : Row) : Prop :=
  p.packetKind = r.packetKind ∧ p.packetSizeBytes = r.packetSizeBytes ∧
  p.action ≠ .trim ∧ p.action ≠ .drop ∧ (p.ecnAfter = true → r.ecnBefore = true)

def follows (old : Option α) (rel : α → α → Prop) (value : α) : Prop :=
  ∀ p, old = some p → rel p value

def isSample (r : Row) : Bool := r.action.ramp != .drop

def samePoint (a b : Row) : Prop := a.eventPhase = b.eventPhase

def ready (s : ReplayState) (r : Row) : Prop :=
  follows s.lastKey (· < ·) (key r) ∧
  follows s.seed (· = ·) r.seed ∧
  follows s.lastQueue[port r]? (fun a b => a.config = b.config) r ∧
  (isSample r → follows (s.lastQueue[port r]?.filter isSample) samePoint r) ∧
  follows (s.seenPayloads[r.payloadId]?.map Prod.snd) continues r

def advance (s : ReplayState) (r : Row) : ReplayState :=
  let first := (s.seenPayloads[r.payloadId]?.map Prod.fst).getD r.srcLine
  let lastQueue :=
    if r.action.ramp == .drop && s.lastQueue[port r]?.isSome then s.lastQueue
    else s.lastQueue.insert (port r) r
  { lastKey := some (key r), seed := some r.seed, lastQueue,
    seenPayloads := s.seenPayloads.insert r.payloadId (first, r) }

private theorem unit_bind {α : Type} (x : Except String Unit) (f : Unit → Except String α)
    (z : α) : (x >>= f) = .ok z ↔ x = .ok () ∧ f () = .ok z := by
  cases x with
  | error e => simp [Bind.bind, Except.bind]
  | ok t => cases t; simp [Bind.bind, Except.bind]

private theorem pure_eq {α : Type} (x y : α) :
    (pure x : Except String α) = .ok y ↔ x = y := by
  change Except.ok x = (Except.ok y : Except String α) ↔ _
  exact (Except.ok.injEq ..).to_iff

set_option maxHeartbeats 1000000 in
theorem step_iff (s : ReplayState) (r : Row) (out : ReplayState) :
    stepRow s r = .ok out ↔ checkRow decision r = .ok () ∧ ready s r ∧ advance s r = out := by
  cases previous : s.lastKey <;> cases seed : s.seed <;>
    cases queue : s.lastQueue[port r]? <;>
    (try (rename_i prior; by_cases priorMarked : prior.action.ramp = .drop)) <;>
    by_cases marked : r.action.ramp = .drop <;> cases packet : s.seenPayloads[r.payloadId]? <;>
    simp only [stepRow, ready, advance, follows, Std.HashMap.get?_eq_getElem?,
      ← show port r = (r.nodeId, r.queueId) from rfl,
      pure_bind, *, require_last_iff, unit_bind, pure_eq,
      Bool.or_eq_true, Bool.not_eq_true', bne_iff_ne, beq_iff_eq, sameConfig,
      decide_eq_true_eq, continues, isSample, samePoint, Option.filter, Bool.and_eq_true, ↓reduceIte,
      and_false, false_and, and_true, true_and, not_true_eq_false, not_false_eq_true, ne_eq] <;>
    simp [and_assoc, and_left_comm, and_comm] <;> grind only

end EcnProof
