import Proof.Scheduler.Control
import LeanGuard.Days.TailDropEventLog

namespace SchedulerProof

open Aeneas Aeneas.Std Result RustScheduler.image
open LeanGuard.Days.MechanismEventLog.TailDropLog

/-- The class computation in the FIFO and WFQ trace sites after a successful
    flow lookup. Only the two operations in the body are extracted. -/
def queuePriority (q : SwitchQueueState) (flow : FlowDescriptor) (k : PacketKind) : Result U8 := do
  let state ← q.pfc_state
  if state.isSome then flow.packet_priority k else ok 0#u8

/-- The TailDrop checker rejects four nontraffic names on monitored queues.
    Unmonitored queues give zero even on those names. -/
theorem tail_priority_refines (flow : FlowDescriptor) (k : PacketKind) :
    ∃ p h, flow.packet_priority k = ok p ∧
      RustScheduler.aqm_trace.packet_kind k = ok (toStr (packetName k) h) ∧
      ∀ monitor, derivePfcPriority monitor flow.priority.val flow.feedback_priority.val
        (packetName k) = if monitor && !isValidTrafficPacketKind (packetName k) then
          .error s!"invalid packet_kind for PFC priority derivation: '{packetName k}'"
        else .ok (if monitor then p.val else 0) := by
  obtain ⟨h, named⟩ := packet_name_refines k
  cases k <;> refine ⟨_, h, rfl, named, ?_⟩ <;> intro monitor <;> cases monitor <;> rfl

/-- The two priority calls in the TailDrop row check. The first depends on the
    queue's PFC monitor, while the second always uses the packet class.
    Invalid traffic also fails the second call on unmonitored queues. -/
theorem tail_priority_pair_refines (q : SwitchQueueState) (flow : FlowDescriptor)
    (k : PacketKind) :
    ∃ s queued packet, q.pfc_state = ok s ∧ queuePriority q flow k = ok queued ∧
      flow.packet_priority k = ok packet ∧
      (do
        let derived ← derivePfcPriority s.isSome flow.priority.val flow.feedback_priority.val
          (packetName k)
        let actual ← derivePfcPriority true flow.priority.val flow.feedback_priority.val
          (packetName k)
        pure (derived, actual)) =
      (if isValidTrafficPacketKind (packetName k) then .ok (queued.val, packet.val)
        else .error s!"invalid packet_kind for PFC priority derivation: '{packetName k}'"
        : Except String (Nat × Nat)) := by
  obtain ⟨packet, _, run, _, pair⟩ := tail_priority_refines flow k
  have state : ∃ s, q.pfc_state = ok s := by
    have h := switch_control_refines q
    split at h <;> exact ⟨_, h.1⟩
  obtain ⟨s, hs⟩ := state
  refine ⟨s, if s.isSome then packet else 0#u8, packet, hs, ?_, run, ?_⟩
  · simp only [queuePriority, hs, bind_ok, run]
    cases s <;> rfl
  · rw [pair, pair]
    cases s <;> cases isValidTrafficPacketKind (packetName k) <;> rfl

end SchedulerProof
