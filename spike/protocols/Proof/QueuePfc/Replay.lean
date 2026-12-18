import Proof.QueuePfc.Ingress

namespace QueuePfcProof

open Aeneas Aeneas.Std Result RustQueuePfc.image RustQueuePfc.mechanism_trace
open RustQueuePfc.scalar (PfcFramePlan)
open RustQueuePfc.event (EventKey)
open LeanGuard.Days LeanGuard.Days.LinkReplay
open LeanGuard.Shared.Witness (Packet Event)
open private LeanGuard.Days.LinkReplay.admit LeanGuard.Days.LinkReplay.monitor
  from LeanGuard.Days.LinkReplay

def monitorOf (m : PfcIngressState) (s : Cell) : Monitor :=
  ⟨m.control_channel_index.val, s.capacity.val, s.frame.val, s.xoff.val, s.xon.val,
    s.depth.val, s.asserted⟩

/-- The scalar admission gate runs before either queue policy. The complete
    replay suffix, including its errors, is retained when the gate is clear. -/
theorem admission_refines (packets : Packets) (q : Queue) (p : Packet)
    (seed line id hop time rate depth : Nat) (m : PfcIngressState) (s : Cell)
    (bytes : U64) (size : p.bytes = bytes.val) :
    LeanGuard.Days.LinkReplay.admit packets q p seed line id hop time rate depth
        (some (monitorOf m s)) =
      if overflow s bytes then .ok (q, .drop)
      else LeanGuard.Days.LinkReplay.admit packets q p seed line id hop time rate depth none := by
  have gate : (some (monitorOf m s)).any
      (fun x => x.xoff > 0 && x.occupancy + p.bytes > x.capacity) = overflow s bytes := by
    rw [overflow_refines, size]
    simp [monitorOf]
  simp only [LeanGuard.Days.LinkReplay.admit, gate]
  cases overflow s bytes <;> rfl

def adding : PfcOccupancyAction → Bool
  | .Admit => true
  | .Drain => false

theorem frame_direction (s : Cell) (a : PfcOccupancyAction) (d : U64) (c : PfcControlAction)
    (emitted : (edge s a d).2 = some c) : pause c = adding a := by
  cases a <;> simp only [edge] at emitted <;> split at emitted <;>
    simp only [Option.some.injEq] at emitted <;> first | contradiction | subst c; rfl

/-- The remaining replay checks read the computed channel, flow and header
    from the scalar frame plan. Missing frames and mismatched headers retain
    the same error labels as the checker. -/
def delivery (ms : Monitors) (cs : Channels) (id seq count time line : Nat)
    (created : List Packet) (framePlan : Option PfcFramePlan) :
    Except String (Monitors × Option Event) := do
  let some sent := framePlan | return (ms, none)
  let [frame] := created | throw s!"line {line}: missing PFC frame"
  let some channel := cs.frames[sent.channel_index.val]? | throw "missing PFC channel"
  LeanGuard.Shared.require line (frame.kind == "pfc" && frame.flow == sent.flow.val &&
    frame.payload == id + count * seq && frame.controlledLink == some sent.header.controlled_link.val &&
    frame.priority == some sent.header.priority.val && frame.pause == some sent.header.pause)
    "wrong PFC control frame"
  return (ms, some ⟨⟨time + channel.delay, 0, id, seq⟩, "remote_arrival", channel.target,
    frame.payload, none⟩)

def checkDelivery (cs : Channels) (node : U64) (seq count time line : Nat)
    (p : Packet) (a : PfcOccupancyAction) (s : Cell) (created : List Packet)
    (after : Monitors) (frame : Option PfcFramePlan) :
    Except String (Monitors × Option Event) := do
  LeanGuard.Shared.require line (p.bytes ≤ s.frame.val && (adding a || p.bytes ≤ s.depth.val))
    "invalid PFC frame or drain"
  delivery after cs node.val seq count time line created frame

theorem disabled_monitor_refines (ms : Monitors) (cs : Channels) (node : U64)
    (seq count time line : Nat) (p : Packet) (a : PfcOccupancyAction) (created : List Packet)
    (m : PfcIngressState) (i : U8) (s : Cell) (disabled : s.xoff = 0#u64)
    (present : ms.get? (node.val, m.controlled_link.val, i.val) = some (monitorOf m s)) :
    LeanGuard.Days.LinkReplay.monitor ms cs node.val m.controlled_link.val i.val
      seq count time line p (adding a) created = .ok (ms, none) := by
  simp only [LeanGuard.Days.LinkReplay.monitor, present, monitorOf, disabled,
    show (0#u64).val = 0 from rfl, BEq.rfl, ite_true]
  rfl

/-- Complete agreement with the actual private monitor function on the
    exact edge domain. Frame checks can still fail. -/
theorem monitor_refines (ms : Monitors) (cs : Channels) (node : U64)
    (seq count time line : Nat) (p : Packet) (a : PfcOccupancyAction) (created : List Packet)
    (m : PfcIngressState) (i : U8) (s : Cell) (packet : PacketDescriptor)
    (size : p.bytes = packet.size_bytes.val) (flow : p.flow = packet.flow.val)
    (present : ms.get? (node.val, m.controlled_link.val, i.val) = some (monitorOf m s))
    (enabled : s.xoff ≠ 0#u64) (d : U64) (run : checked s a packet.size_bytes = some d)
    (allowed : compatible s a d) :
    LeanGuard.Days.LinkReplay.monitor ms cs node.val m.controlled_link.val i.val
        seq count time line p (adding a) created =
      checkDelivery cs node seq count time line p a s created
        (ms.insert (node.val, m.controlled_link.val, i.val) (monitorOf m (post s a d)))
        ((edge s a d).2.map (plan m i packet.flow)) := by
  have spec := checked_refines s a packet.size_bytes
  rw [run] at spec
  obtain ⟨_, value⟩ := spec
  have sizeAfter : (if adding a then s.depth.val + p.bytes else s.depth.val - p.bytes) = d.val := by
    cases a <;> simp [adding, size, value, depthAfter]
  have active : (s.xoff.val == 0) = false := by
    rw [beq_eq_false_iff_ne]
    simpa only [Ne, UScalar.eq_equiv, show (0#u64).val = 0 from rfl] using enabled
  have transition := ((edge_refines_iff s a d).mpr allowed).symm
  unfold project state at transition
  simp only [LeanGuard.Days.LinkReplay.monitor, present, monitorOf, active, Bool.false_eq_true,
    ite_false, sizeAfter, transition, checkDelivery, post]
  cases emitted : (edge s a d).2 with
  | none => rfl
  | some c =>
    simp only [delivery, Option.map_some, plan, frame_direction s a d c emitted, flow]
    rfl

/-- Joint result. On the trace checker's domain, the updated array slot
    and the emitted plan drive replay. The typed threshold row is accepted. -/
theorem ingress_monitor_refines (ms : Monitors) (cs : Channels) (node queue : U64)
    (seq count line : Nat) (p : Packet) (a : PfcOccupancyAction) (created : List Packet)
    (m : PfcIngressState) (f : FlowDescriptor) (packet : PacketDescriptor) (k : EventKey)
    (size : p.bytes = packet.size_bytes.val) (flow : p.flow = packet.flow.val)
    (i : U8) (priority : f.packet_priority packet.kind = ok i) (h : i.val < 8)
    (present : ms.get? (node.val, m.controlled_link.val, i.val) = some (monitorOf m (cell m i h)))
    (valid : domain k i (cell m i h) a packet.size_bytes) :
    ∃ after frame row, inlineIngress m f packet k node queue a = ok (some (after, frame, some row)) ∧
      MechanismEventLog.PfcLog.checkRow (thresholdRow row line) = .ok () ∧
      consistent (cell after i h) ∧
      (∀ j hj, j ≠ i → cell after j hj = cell m j hj) ∧
      LeanGuard.Days.LinkReplay.monitor ms cs node.val m.controlled_link.val i.val
          seq count k.time_ns.val line p (adding a) created =
        checkDelivery cs node seq count k.time_ns.val line p a (cell m i h) created
          (ms.insert (node.val, m.controlled_link.val, i.val) (monitorOf after (cell after i h)))
          frame := by
  obtain ⟨enabled, d, run, stable⟩ := domain_safe k i (cell m i h) a packet.size_bytes valid
  obtain ⟨after, frame, row, result, check⟩ :=
    (ingress_trace_iff m f packet k node queue a i priority h line).mpr valid
  refine ⟨after, frame, row, result, check, ?_⟩
  rw [ingress_refines m f packet k node queue a i priority, dite_eq_left h] at result
  simp only [ite_eq_right enabled, run, Option.map_some, Result.ok.injEq, Option.some.injEq,
    Prod.mk.injEq] at result
  obtain ⟨rfl, rfl, _⟩ := result
  rw [cell_after, ite_eq_left (show i = i from rfl)]
  refine ⟨stable, ?_, ?_⟩
  · intro j hj ne
    rw [cell_after, ite_eq_right (Ne.symm ne)]
  · obtain ⟨_, _, _, _, _, before, _⟩ := valid
    have allowed := (edge_refines_iff (cell m i h) a d).mp
      (threshold_refines (cell m i h) a packet.size_bytes d before run).2
    exact monitor_refines ms cs node seq count k.time_ns.val line p a created m i
      (cell m i h) packet size flow present enabled d run allowed

end QueuePfcProof
