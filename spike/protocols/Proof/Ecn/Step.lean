import Proof.Ecn.Input
import Proof.Roce.Check

namespace EcnProof

open LeanGuard.Shared LeanGuard.Days.AqmEventLog

def port (r : Row) := (r.nodeId, r.queueId)

def continues (p r : Row) : Prop :=
  p.packetKind = r.packetKind ∧ p.packetSizeBytes = r.packetSizeBytes ∧
  p.action ≠ .drop ∧ (p.ecnAfter = true → r.ecnBefore = true)

def follows (old : Option α) (rel : α → α → Prop) (value : α) : Prop :=
  ∀ p, old = some p → rel p value

def ready (s : ReplayState) (r : Row) : Prop :=
  follows s.lastKey (· < ·) (key r) ∧
  follows s.seed (· = ·) r.seed ∧
  follows s.lastQueue[port r]? (fun a b => a.config = b.config) r ∧
  follows (s.seenPayloads[r.payloadId]?.map Prod.snd) continues r

def advance (s : ReplayState) (r : Row) : ReplayState :=
  let first := (s.seenPayloads[r.payloadId]?.map Prod.fst).getD r.srcLine
  { lastKey := some (key r), seed := some r.seed, lastQueue := s.lastQueue.insert (port r) r,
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
    cases queue : s.lastQueue[port r]? <;> cases packet : s.seenPayloads[r.payloadId]? <;>
    simp only [stepRow, ready, advance, follows, previous, seed, Std.HashMap.get?_eq_getElem?,
      ← show port r = (r.nodeId, r.queueId) from rfl, queue, packet,
      pure_bind, RoceProof.require_last_iff, unit_bind, pure_eq,
      Bool.or_eq_true, Bool.not_eq_true', bne_iff_ne, beq_iff_eq, sameConfig,
      decide_eq_true_eq, continues] <;>
    simp [and_assoc, and_left_comm, and_comm] <;> grind only

end EcnProof
