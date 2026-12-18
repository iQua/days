import Proof.QueuePfc.Child
import Proof.QueuePfc.Delivery
import Proof.QueuePfc.Frame

namespace QueuePfcProof

open Aeneas Aeneas.Std Result RustQueuePfc.image RustQueuePfc.mechanism_trace
open RustQueuePfc.scalar (PfcFramePlan)
open RustQueuePfc.event (Event EventKey)
open LeanGuard.Shared
open LeanGuard.Days.LinkReplay LeanGuard.Days.MechanismEventLog
open private LeanGuard.Days.LinkReplay.monitor from LeanGuard.Days.LinkReplay

/-- Typed packet and child projections for the PFC control lane. -/
def observedFrame (stamp : Witness.Stamp) (frame : PfcFramePlan) (id : U64) : Witness.Packet :=
  let p := framePacket frame id
  ⟨stamp, p.id.val, p.flow.val, packetName p.kind, p.size_bytes.val, p.ecn_marked,
    none, none, none, none, none, none, none, none,
    some frame.header.controlled_link.val, some frame.header.priority.val, some frame.header.pause⟩

def observedChild (node seq id target time : U64) : Witness.Event :=
  let e := frameEvent node seq id target time 0#u16
  ⟨⟨e.key.time_ns.val, e.key.phase.val, e.key.origin_node.val, e.key.origin_seq.val⟩,
     "remote_arrival", e.target.val, e.payload.val, none⟩

theorem observed_child_refines (node seq id target time : U64) (stamp : Witness.Stamp)
    (frame : PfcFramePlan) :
    let p := framePacket frame id
    let e := frameEvent node seq id target time 0#u16
    let packet := observedFrame stamp frame id
    let child := observedChild node seq id target time
    (∃ h, RustQueuePfc.certificate_capture.packet_kind_name p.kind = ok (toStr packet.kind h)) ∧
    (∃ h, RustQueuePfc.certificate_capture.witnesses.event_kind e.kind = ok (toStr child.kind h)) ∧
    SameFrame e frame.header child packet ∧ packet.bytes = 64 ∧ packet.ce = false := by
  refine ⟨⟨?_, rfl⟩, ⟨?_, rfl⟩, ⟨rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl⟩ <;>
    simp only [observedFrame, observedChild, framePacket, packetName, U32.max_eq] <;> decide +kernel

def resolves (cs : Channels) (frame : PfcFramePlan) (channel : RemoteChannel) : Prop :=
  ∃ c, cs.frames[frame.channel_index.val]? = some c ∧
    c.target = channel.target.val ∧ c.delay = channel.min_delay_ns.val

theorem delivered_child_refines (ms : Monitors) (cs : Channels) (k : EventKey)
    (node count seq : U64) (frame : PfcFramePlan) (channel : RemoteChannel)
    (stamp : Witness.Stamp) (line : Nat)
    (known : resolves cs frame channel) (payload : room node count seq)
    (arrival : due k channel ≤ U64.max) (later : key k < childKey k node seq channel) :
    ∃ id time next : U64,
      inlineChild k node count seq frame channel = ok (.ok
        (framePacket frame id, frameEvent node seq id channel.target time 0#u16, next)) ∧
      next.val = seq.val + 1 ∧ key k < key (frameEvent node seq id channel.target time 0#u16).key ∧
      delivery ms cs node.val seq.val count.val k.time_ns.val line
          [observedFrame stamp frame id] (some frame) =
        .ok (ms, some (observedChild node seq id channel.target time)) := by
  have run := child_refines k node count seq frame channel
  simp only [ite_eq_left payload, ite_eq_left arrival, ite_eq_left later] at run
  obtain ⟨id, time, next, result, number, atTime, increment⟩ := run
  refine ⟨id, time, next, result, increment, ?_, ?_⟩
  · change key k < ⟨time.val, 0, node.val, seq.val⟩
    rw [atTime]
    exact later
  · obtain ⟨c, resolved, target, delay⟩ := known
    simp only [delivery, resolved, observedFrame, framePacket, packetName, number, target,
      delay, BEq.rfl, Bool.and_true, LeanGuard.Shared.require, ite_true, Bind.bind, Except.bind,
      Pure.pure, Except.pure, observedChild, frameEvent, atTime, due]
    rfl

/-- A checked threshold edge yields the same packet, monitor update
    and child event as replay. For that event and frame, the complete
    two-row log is accepted exactly for an ordered set of controllers. -/
theorem monitor_child_refines (ms : Monitors) (cs : Channels) (node queue count seq : U64)
    (left right : Nat) (stamp : Witness.Stamp) (p : Witness.Packet) (a : PfcOccupancyAction)
    (m : PfcIngressState) (f : FlowDescriptor) (packet : PacketDescriptor) (k : EventKey)
    (size : p.bytes = packet.size_bytes.val) (flow : p.flow = packet.flow.val)
    (i : U8) (priority : f.packet_priority packet.kind = ok i) (hi : i.val < 8)
    (present : ms.get? (node.val, m.controlled_link.val, i.val) = some (monitorOf m (cell m i hi)))
    (valid : domain k i (cell m i hi) a packet.size_bytes) (fits : p.bytes ≤ (cell m i hi).frame.val)
    (after : PfcIngressState) (frame : PfcFramePlan) (row : PfcThresholdTransitionRecord)
    (run : inlineIngress m f packet k node queue a = ok (some (after, some frame, some row)))
    (channel : RemoteChannel) (known : resolves cs frame channel) (payload : room node count seq)
    (arrival : due k channel ≤ U64.max) (later : key k < childKey k node seq channel) :
    ∃ id time next : U64,
      let e := frameEvent node seq id channel.target time 0#u16
      inlineChild k node count seq frame channel = ok (.ok (framePacket frame id, e, next)) ∧
      next.val = seq.val + 1 ∧
      LeanGuard.Days.LinkReplay.monitor ms cs node.val m.controlled_link.val i.val
          seq.val count.val k.time_ns.val left p (adding a) [observedFrame stamp frame id] =
        .ok (ms.insert (node.val, m.controlled_link.val, i.val) (monitorOf after (cell after i hi)),
          some (observedChild node seq id channel.target time)) ∧
      ∀ targetQueue xs before fitsAfter,
        PfcLog.checkComplete [thresholdRow row left, controlRow
          (controlRecord e targetQueue frame.header xs before fitsAfter) right] = .ok () ↔ ordered xs := by
  let out := ms.insert (node.val, m.controlled_link.val, i.val) (monitorOf after (cell after i hi))
  obtain ⟨id, time, next, result, increment, order, emitted⟩ :=
    delivered_child_refines out cs k node count seq frame channel stamp left known payload arrival later
  refine ⟨id, time, next, result, increment, ?_, ?_⟩
  · obtain ⟨updated, sent, logged, same, _, _, _, replay⟩ :=
      ingress_monitor_refines ms cs node queue seq.val count.val left p a
        [observedFrame stamp frame id] m f packet k size flow i priority hi present valid
    rw [run] at same
    simp only [Result.ok.injEq, Option.some.injEq, Prod.mk.injEq] at same
    obtain ⟨rfl, rfl, rfl⟩ := same
    rw [replay]
    have drain : adding a || decide (p.bytes ≤ (cell m i hi).depth.val) := by
      obtain ⟨_, _, _, _, _, _, safe, _⟩ := valid
      cases a <;> simp [adding, size] at safe ⊢
      exact safe
    simp only [checkDelivery, decide_eq_true fits, drain, Bool.and_self,
      LeanGuard.Shared.require, ite_true]
    exact emitted
  · intro targetQueue xs before fitsAfter
    rw [emitted_pair_iff m f packet k node queue a i priority hi after frame row run
      _ order targetQueue xs before fitsAfter left right]
    simp only [valid, true_and, frameEvent, show (0#u16).val = 0 from rfl, and_true]

end QueuePfcProof
