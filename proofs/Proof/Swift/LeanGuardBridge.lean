import Proof.Swift.Spec
import LeanGuard.Days.RoceEventLog
import LeanGuard.Days.AqmEventLog
import LeanGuard.Days.TailDropEventLog
import LeanGuard.Days.LinkReplay
import LeanGuard.Days.EcmpEventLog
import Batteries.Tactic.OpenPrivate

/-!
# LeanGuard scope boundary and shared-checker coverage for Swift (R28)

Establishes two facts checked directly against the shipped LeanGuard checkers:
1. **`RoceEventLog` stays strictly on v1 scope** (RoCE DCQCN and RoCE line-rate only):
   `parseCongestionControl` rejects `"swift"` (accepting only `"dcqcn"` and `"none"`), and
   `parseAction` rejects Swift's `"resource_nack"` action. Swift's protocol transitions are
   proved directly against the extracted Rust code in `Proof.Swift.{Timestamp,Scale,Receiver,Sender,Validate}`.
2. **Shared fabric and priority checkers cover Swift traffic**:
   - `AqmEventLog.dataKind` classifies `"swift_data"` as ECN-capable data and all five Swift
     feedback/timer tags (`"swift_ack"`, `"swift_nack"`, `"swift_resource_nack"`,
     `"swift_pacing_timer"`, `"swift_drain_timer"`) as non-data.
   - `TailDropLog.derivePfcPriority` and `LinkReplay.priority` assign `"swift_data"` to
     `dataPriority` and `"swift_ack"`, `"swift_nack"`, `"swift_resource_nack"` to
     `feedbackPriority`.
-/

namespace SwiftProof

open LeanGuard.Days
open LeanGuard.Days.MechanismEventLog.TailDropLog
open private LeanGuard.Days.LinkReplay.isControl LeanGuard.Days.LinkReplay.priority
  from LeanGuard.Days.LinkReplay

/-- `RoceEventLog` v1 scope admits only `"dcqcn"` and `"none"` congestion control;
    `"swift"` is explicitly rejected out of scope. -/
theorem roce_event_log_v1_scope (s : String) :
    (RoceEventLog.parseCongestionControl s).isOk = true ↔ s = "dcqcn" ∨ s = "none" := by
  unfold RoceEventLog.parseCongestionControl
  by_cases h1 : s = "dcqcn"
  · subst h1; simp [pure, Except.pure, Except.isOk, Except.toBool]
  · by_cases h2 : s = "none"
    · subst h2; simp [pure, Except.pure, Except.isOk, Except.toBool]
    · simp [h1, h2, throw, throwThe, MonadExceptOf.throw, Except.isOk, Except.toBool]

theorem roce_event_log_excludes_swift_cc :
    (RoceEventLog.parseCongestionControl "swift").isOk = false := by
  decide

theorem roce_event_log_excludes_resource_nack :
    (RoceEventLog.parseAction "resource_nack").isOk = false := by
  decide

/-- Shared AQM event log recognizes all six Swift packet tags: only `"swift_data"` is
    ECN-capable data. -/
theorem aqm_event_log_swift_kinds :
    AqmEventLog.dataKind "swift_data" = .ok true ∧
    AqmEventLog.dataKind "swift_ack" = .ok false ∧
    AqmEventLog.dataKind "swift_nack" = .ok false ∧
    AqmEventLog.dataKind "swift_resource_nack" = .ok false ∧
    AqmEventLog.dataKind "swift_pacing_timer" = .ok false ∧
    AqmEventLog.dataKind "swift_drain_timer" = .ok false :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Shared TailDrop/PFC checker classifies Swift data on `dataPriority`, Swift feedback on
    `feedbackPriority`, and excludes internal Swift timer tokens from traffic queues. -/
theorem taildrop_swift_priorities (dp fp : Nat) :
    derivePfcPriority true dp fp "swift_data" = .ok dp ∧
    derivePfcPriority true dp fp "swift_ack" = .ok fp ∧
    derivePfcPriority true dp fp "swift_nack" = .ok fp ∧
    derivePfcPriority true dp fp "swift_resource_nack" = .ok fp ∧
    isValidTrafficPacketKind "swift_data" = true ∧
    isValidTrafficPacketKind "swift_ack" = true ∧
    isValidTrafficPacketKind "swift_nack" = true ∧
    isValidTrafficPacketKind "swift_resource_nack" = true ∧
    isValidTrafficPacketKind "swift_pacing_timer" = false ∧
    isValidTrafficPacketKind "swift_drain_timer" = false := by
  simp [derivePfcPriority, isValidTrafficPacketKind, pure, Except.pure]

/-- Shared `LinkReplay` priority matches `derivePfcPriority` on every Swift traffic tag. -/
theorem link_replay_swift_priorities (p : LeanGuard.Shared.Witness.Packet)
    (f : LeanGuard.Days.MechanismEventLog.EcmpLog.RunFlow) :
    (p.kind = "swift_data" → LeanGuard.Days.LinkReplay.priority p f = f.priority) ∧
    (p.kind = "swift_ack" → LeanGuard.Days.LinkReplay.priority p f = f.feedback) ∧
    (p.kind = "swift_nack" → LeanGuard.Days.LinkReplay.priority p f = f.feedback) ∧
    (p.kind = "swift_resource_nack" → LeanGuard.Days.LinkReplay.priority p f = f.feedback) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> intro h <;>
    simp [LeanGuard.Days.LinkReplay.priority, LeanGuard.Days.LinkReplay.isControl, h]

end SwiftProof
