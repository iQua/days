import Proof.Round.Log
import Proof.Candidates

namespace RoundProof

open LeanGuard.Days.MechanismEventLog
open private LeanGuard.Days.MechanismEventLog.checkRowCandidates
  from LeanGuard.Days.MechanismEventLog

abbrev Retired := Std.HashSet (Nat × Nat)

def Candidates (retired : Retired) (node : Nat) (ps : List Packet) : Prop :=
  (ps.map (·.id)).Nodup ∧ ∀ p ∈ ps, 0 < p.sizeBytes ∧ p.sizeBytes < 2^64 ∧
    (node, p.id) ∉ retired

private theorem unit_bind {α : Type} (m : Except String Unit)
    (f : Unit → Except String α) (y : α) :
    (m >>= f) = .ok y ↔ m = .ok () ∧ f () = .ok y := by
  cases m with
  | error e => simp [bind_failure]
  | ok x => cases x; simp [bind_success]

private theorem retire_bind {α : Type} (retired : Retired) (line node selected : Nat)
    (ps : List Packet) (f : Retired → Except String α) (y : α) :
    (LeanGuard.Days.MechanismEventLog.checkRowCandidates retired line node ps selected >>= f) =
        .ok y ↔ Candidates retired node ps ∧ f (retired.insert (node, selected)) = .ok y := by
  have checked := Protocols.Candidates.check_iff retired line node selected ps
  cases run : LeanGuard.Days.MechanismEventLog.checkRowCandidates retired line node ps selected with
  | error e =>
    have invalid : ¬Candidates retired node ps := by
      intro h
      have ok := (checked _).mpr ⟨h, rfl⟩
      rw [run] at ok
      contradiction
    simp only [bind_failure, invalid, false_and, reduceCtorEq]
  | ok next =>
    obtain ⟨valid, rfl⟩ := (checked _).mp run
    have h : Candidates retired node ps := valid
    simp only [bind_success, h, true_and]

def ordered (prior : Option DaysExecutor.EventKey) (current : DaysExecutor.EventKey) : Prop :=
  ∀ k, prior = some k → k < current

def drrContinue (s : DrrLog.ReplayState) (r : DrrLog.Row) : Prop :=
  ∀ prev, s.queues.get? (r.nodeId, r.queueId) = some prev →
    prev.classCount = r.classCount ∧ prev.quantaBytes = r.quantaBytes ∧
    prev.afterDeficitsBytes = r.beforeDeficitsBytes ∧ prev.afterCurrentClass = r.beforeCurrentClass

def wrrContinue (s : WrrLog.ReplayState) (r : WrrLog.Row) : Prop :=
  ∀ prev, s.queues.get? (r.nodeId, r.queueId) = some prev →
    prev.classCount = r.classCount ∧ prev.weights = r.weights ∧
    prev.afterPacketsSent = r.beforePacketsSent ∧ prev.afterCurrentClass = r.beforeCurrentClass

def drrNext (s : DrrLog.ReplayState) (r : DrrLog.Row) : DrrLog.ReplayState :=
  ⟨s.queues.insert (r.nodeId, r.queueId)
    ⟨r.classCount, r.quantaBytes, r.afterDeficitsBytes, r.afterCurrentClass⟩,
   s.retired.insert (r.nodeId, r.selectedPayload), some r.key⟩

def wrrNext (s : WrrLog.ReplayState) (r : WrrLog.Row) : WrrLog.ReplayState :=
  ⟨s.queues.insert (r.nodeId, r.queueId)
    ⟨r.classCount, r.weights, r.afterPacketsSent, r.afterCurrentClass⟩,
   s.retired.insert (r.nodeId, r.selectedPayload), some r.key⟩

theorem drr_step_iff (s : DrrLog.ReplayState) (r : DrrLog.Row) (next : DrrLog.ReplayState) :
    DrrLog.stepRow s r = .ok next ↔
      ordered s.lastKey r.key ∧ drrContinue s r ∧ Candidates s.retired r.nodeId r.eligiblePackets ∧
      DrrLog.checkRow r = .ok () ∧ drrNext s r = next := by
  cases time : s.lastKey <;> cases last : s.queues.get? (r.nodeId, r.queueId) <;>
    simp at last <;>
    simp [DrrLog.stepRow, ordered, time, drrContinue, drrNext, last, retire_bind, unit_bind,
      require_ok, and_assoc, Pure.pure, Except.pure]

theorem wrr_step_iff (s : WrrLog.ReplayState) (r : WrrLog.Row) (next : WrrLog.ReplayState) :
    WrrLog.stepRow s r = .ok next ↔
      ordered s.lastKey r.key ∧ wrrContinue s r ∧ Candidates s.retired r.nodeId r.eligiblePackets ∧
      WrrLog.checkRow r = .ok () ∧ wrrNext s r = next := by
  cases time : s.lastKey <;> cases last : s.queues.get? (r.nodeId, r.queueId) <;>
    simp at last <;>
    simp [WrrLog.stepRow, ordered, time, wrrContinue, wrrNext, last, retire_bind, unit_bind,
      require_ok, and_assoc, Pure.pure, Except.pure]

end RoundProof
