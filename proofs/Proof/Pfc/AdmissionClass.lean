import Proof.Pfc.AdmissionPriority
import LeanGuard.Days.TailDropEventLog

/-!
# PFC classes at the ingress check

IEEE Std 802.1Qbb-2011 §§36.1.2 and 36.1.3.2 describe per-priority
inhibition. See `Proof.Pfc.Control` and days-gpu
`evidence/P15/hostpfc-design.md` §§3 and 6.

## Differences from the standard

Days assigns classes by flow and packet kind. A RoCE ACK
or NACK can pass on a separate feedback class. A TCP ACK shares the
data class. The independent traffic rule is LeanGuard's
`TailDropLog.derivePfcPriority` for a monitored queue. The total classifier
also agrees with `LinkReplay.priority` on all descriptor tags. That
comparison gives no queue eligibility to PFC, credit or notification
frames or to a pacing timer.
-/

namespace PfcControl.Admission

open Aeneas Aeneas.Std Result
open RustTime.image (FlowDescriptor PacketDescriptor PacketKind)
open RustTime.event (PayloadId)
open LeanGuard.Days.MechanismEventLog.TailDropLog
open private LeanGuard.Days.LinkReplay.isControl LeanGuard.Days.LinkReplay.priority
  from LeanGuard.Days.LinkReplay

/-- Witness tags from `certificate_capture.rs`, `packet_kind_name`. -/
def packetTag : PacketKind → String
  | .Data => "data"
  | .Feedback => "feedback"
  | .TcpData _ => "tcp_data"
  | .TcpAck _ => "tcp_ack"
  | .Pfc _ => "pfc"
  | .RoceData _ => "roce_data"
  | .RoceAck _ => "roce_ack"
  | .RoceNack _ => "roce_nack"
  | .RoceSelectiveAck _ => "roce_selective_ack"
  | .RoceSelectiveNack _ => "roce_selective_nack"
  | .RocePacingTimer => "roce_pacing_timer"
  | .HpccData _ => "hpcc_data"
  | .HpccAck _ => "hpcc_ack"
  | .HpccNack _ => "hpcc_nack"
  | .HpccPacingTimer => "hpcc_pacing_timer"
  | .StageNotify => "stage_notify"
  | .CreditReturn _ => "credit_return"
  | .SwiftData _ => "swift_data"
  | .SwiftAck _ => "swift_ack"
  | .SwiftNack _ => "swift_nack"
  | .SwiftResourceNack _ => "swift_resource_nack"
  | .SwiftPacingTimer => "swift_pacing_timer"
  | .SwiftDrainTimer => "swift_drain_timer"
  | .RoceTrimmed _ => "roce_trimmed"
  | .RoceNsccAck _ => "roce_nscc_ack"
  | .TcpSackAck _ => "tcp_sack_ack"
  | .FalconData _ => "falcon_data"
  | .FalconAck _ => "falcon_ack"
  | .FalconExtendedAck _ => "falcon_eack"
  | .FalconNack _ => "falcon_nack"
  | .FalconPacingTimer => "falcon_pacing_timer"
  | .FalconAckTimer => "falcon_ack_timer"
  | .TcpPacingTimer => "tcp_pacing_timer"

/-- Traffic uses the monitored queue rule directly. Its four excluded
tags receive the total replay classifier's data class. -/
def packetClass (f : FlowDescriptor) (k : PacketKind) : Nat :=
  (derivePfcPriority true f.priority.val f.feedback_priority.val
    (packetTag k)).toOption.getD f.priority.val

theorem priority_replay (f : FlowDescriptor) (k : PacketKind)
    (packet : LeanGuard.Shared.Witness.Packet)
    (flow : LeanGuard.Days.MechanismEventLog.EcmpLog.RunFlow)
    (tag : packet.kind = packetTag k) (data : flow.priority = f.priority.val)
    (feedback : flow.feedback = f.feedback_priority.val) :
    packetClass f k = LeanGuard.Days.LinkReplay.priority packet flow := by
  simp only [LeanGuard.Days.LinkReplay.priority, LeanGuard.Days.LinkReplay.isControl,
    tag, data, feedback]
  cases k <;> rfl

theorem packet_priority_refines (f : FlowDescriptor) (k : PacketKind) :
    ∃ c, f.packet_priority k = ok c ∧ c.val = packetClass f k ∧
      (let derived := derivePfcPriority true f.priority.val f.feedback_priority.val (packetTag k)
       if isValidTrafficPacketKind (packetTag k) then derived = .ok c.val
       else c = f.priority ∧ derived.toOption = none) ∧
      (c = f.priority ∨ c = f.feedback_priority) := by
  cases k <;> simp [FlowDescriptor.packet_priority, packetClass, packetTag,
    derivePfcPriority, isValidTrafficPacketKind, Pure.pure, Except.pure] <;>
    first | rfl | exact ⟨rfl, rfl⟩

abbrev Inventory := PayloadId → Option (FlowDescriptor × PacketDescriptor)

abbrev PacketRead (T : Type) :=
  core.ops.function.Fn T PayloadId (Option (FlowDescriptor × PacketDescriptor))

def waitingFrame (inventory : Inventory) (id : PayloadId) : Option Frame :=
  (inventory id).map fun (f, d) => ⟨packetClass f d.kind, d.size_bytes.val⟩

/-- The caller resolves the two immutable records for this link. Both
priority fields were range checked by `validate_flows`. No derived packet
class or class bound is supplied by the caller. -/
def Resolved {T : Type} (read : PacketRead T) (ctx : T) (inventory : Inventory)
    (id : PayloadId) : Prop :=
  read.call ctx id = ok (inventory id) ∧
    ∀ f d, inventory id = some (f, d) → f.priority.val < 8 ∧ f.feedback_priority.val < 8

theorem Resolved.classify {T : Type} {read : PacketRead T} {ctx : T}
    {inventory : Inventory} {id : PayloadId} (resolved : Resolved read ctx inventory id) :
    (read.call ctx id = ok none ∧ waitingFrame inventory id = none) ∨
    ∃ (f : FlowDescriptor) (d : PacketDescriptor) (c : U8),
      read.call ctx id = ok (some (f, d)) ∧ f.packet_priority d.kind = ok c ∧
      (core.convert.num.FromUsizeU8.from c).val < 8 ∧
      waitingFrame inventory id =
        some ⟨(core.convert.num.FromUsizeU8.from c).val, d.size_bytes.val⟩ := by
  obtain ⟨run, bounds⟩ := resolved
  cases pair : inventory id with
  | none => exact Or.inl ⟨by rw [run, pair], by simp [waitingFrame, pair]⟩
  | some entry =>
    obtain ⟨f, d⟩ := entry
    obtain ⟨data, feedback⟩ := bounds f d pair
    obtain ⟨c, classified, eq, _, which⟩ := packet_priority_refines f d.kind
    refine Or.inr ⟨f, d, c, by rw [run, pair], classified, ?_, ?_⟩
    · rw [core.convert.num.FromUsizeU8.from_val_eq]
      rcases which with rfl | rfl <;> assumption
    · simp only [waitingFrame, pair, Option.map_some, core.convert.num.FromUsizeU8.from_val_eq, eq]

end PfcControl.Admission
