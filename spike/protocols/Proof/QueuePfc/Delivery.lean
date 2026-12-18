import Proof.QueuePfc.Pair
import Proof.QueuePfc.Replay

namespace QueuePfcProof

open Aeneas Aeneas.Std Result RustQueuePfc.image RustQueuePfc.mechanism_trace
open RustQueuePfc.scalar (PfcFramePlan)
open RustQueuePfc.event (EventKey Event)
open LeanGuard.Days.MechanismEventLog

theorem emitted_frame_refines (m : PfcIngressState) (f : FlowDescriptor) (packet : PacketDescriptor)
    (k : EventKey) (node queue : U64) (a : PfcOccupancyAction) (i : U8)
    (priority : f.packet_priority packet.kind = ok i)
    (after : PfcIngressState) (frame : PfcFramePlan) (row : PfcThresholdTransitionRecord)
    (run : inlineIngress m f packet k node queue a = ok (some (after, some frame, some row))) :
    ∃ c, row.key = k ∧ row.node = node ∧ row.controlled_link = m.controlled_link ∧
      row.priority = i ∧ row.emitted = some c ∧ frame = plan m i packet.flow c ∧
      pause c = adding a := by
  rw [ingress_refines m f packet k node queue a i priority] at run
  by_cases hi : i.val < 8
  · rw [dite_eq_left hi] at run
    dsimp only at run
    split at run
    · simp at run
    cases value : checked (cell m i hi) a packet.size_bytes with
    | none => simp [value] at run
    | some d =>
      cases command : (edge (cell m i hi) a d).2 with
      | none => simp [value, command] at run
      | some c =>
        simp only [value, command, Option.map_some, Result.ok.injEq, Option.some.injEq,
          Prod.mk.injEq] at run
        obtain ⟨rfl, rfl, rfl⟩ := run
        exact ⟨c, rfl, rfl, rfl, rfl, command, rfl, frame_direction _ _ _ _ command⟩
  · simp [hi] at run

/-- Exact complete-checker criterion for the two records constructed by
    an emitting threshold step and a control handler receiving that frame.
    The event is later in key order. Travel time and channel resolution
    are checked separately by LinkReplay.monitor. -/
theorem emitted_pair_iff (m : PfcIngressState) (f : FlowDescriptor) (packet : PacketDescriptor)
    (k : EventKey) (node queue : U64) (a : PfcOccupancyAction) (i : U8)
    (priority : f.packet_priority packet.kind = ok i) (hi : i.val < 8)
    (after : PfcIngressState) (frame : PfcFramePlan) (row : PfcThresholdTransitionRecord)
    (run : inlineIngress m f packet k node queue a = ok (some (after, some frame, some row)))
    (e : Event) (later : key k < key e.key) (targetQueue : U64) (xs : List U64)
    (before : xs.length ≤ Usize.max)
    (fitsAfter : (update xs e.key.origin_node frame.header.pause).length ≤ Usize.max)
    (left right : Nat) :
    PfcLog.checkComplete [thresholdRow row left,
      controlRow (controlRecord e targetQueue frame.header xs before fitsAfter) right] = .ok () ↔
      domain k i (cell m i hi) a packet.size_bytes ∧
        e.key.phase.val = 0 ∧ ordered xs ∧ e.key.origin_node = node := by
  have first := ingress_trace_iff m f packet k node queue a i priority hi left
  simp only [run, Result.ok.injEq, Option.some.injEq, Prod.mk.injEq] at first
  simp at first
  obtain ⟨c, stamp, origin, link, index, emitted, rfl, _⟩ :=
    emitted_frame_refines m f packet k node queue a i priority after frame row run
  have order : key row.key < key e.key := by rw [stamp]; exact later
  rw [checked_pair_iff _ _ left right order, first, control_trace_iff]
  simp only [receiveId, sendId, controlRecord, plan, pause_command, index, origin, link,
    emitted, hi, Option.some.injEq, true_and]
  simp [UScalar.eq_equiv]

end QueuePfcProof
