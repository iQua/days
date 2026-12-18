import Proof.Roce.Views
import LeanGuard.Days.RoceEventLog

namespace RoceProof

open Aeneas Aeneas.Std Result RustRoce RustRoce.image RustRoce.roce LeanGuard.Days.RoceEventLog

def kind : RoceSenderKind → SenderKind
  | .Tick => .tick
  | .Ack => .ack
  | .Nack => .nack
  | .Timeout => .timeout
  | .Resume => .resume

/-- The exact UTF-8 bytes returned by Rust encode a LeanGuard-accepted label. -/
def readsAs {α : Type} (run : Result Str) (parse : String → Except String α) (expected : α) : Prop :=
  ∃ (s : String) (h : s.toByteArray.size ≤ U32.max),
    run = ok (toStr s h) ∧ parse s = .ok expected

theorem action_label (a : RoceReceiverAction) : readsAs a.label parseAction (action a) := by
  cases a
  · exact ⟨"ack", by rw [U32.max_eq]; decide, rfl, rfl⟩
  · exact ⟨"duplicate_ack", by rw [U32.max_eq]; decide, rfl, rfl⟩
  · exact ⟨"nack", by rw [U32.max_eq]; decide, rfl, rfl⟩
  · exact ⟨"nack_suppressed", by rw [U32.max_eq]; decide, rfl, rfl⟩
  · exact ⟨"none", by rw [U32.max_eq]; decide, rfl, rfl⟩

theorem pacer_label (p : RocePacerState) : readsAs p.label parsePacer (pacer p) := by
  cases p
  · exact ⟨"armed", by rw [U32.max_eq]; decide, rfl, rfl⟩
  · exact ⟨"parked", by rw [U32.max_eq]; decide, rfl, rfl⟩
  · exact ⟨"stopped", by rw [U32.max_eq]; decide, rfl, rfl⟩

theorem sender_label (k : RoceSenderKind) : readsAs k.label parseSenderKind (kind k) := by
  cases k
  · exact ⟨"tick", by rw [U32.max_eq]; decide, rfl, rfl⟩
  · exact ⟨"ack", by rw [U32.max_eq]; decide, rfl, rfl⟩
  · exact ⟨"nack", by rw [U32.max_eq]; decide, rfl, rfl⟩
  · exact ⟨"timeout", by rw [U32.max_eq]; decide, rfl, rfl⟩
  · exact ⟨"resume", by rw [U32.max_eq]; decide, rfl, rfl⟩

end RoceProof
