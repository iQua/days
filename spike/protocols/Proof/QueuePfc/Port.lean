import Proof.QueuePfc.Replay
import Proof.Words

namespace QueuePfcProof

open Aeneas Aeneas.Std Result RustQueuePfc.image RustQueuePfc.mechanism_trace
open RustQueuePfc.scalar (PfcFramePlan)
open RustQueuePfc.event (EventKey)
open LeanGuard.Days LeanGuard.Days.LinkReplay
open LeanGuard.Shared.Witness (Packet)
open private LeanGuard.Days.LinkReplay.monitor from LeanGuard.Days.LinkReplay

abbrev PortResult :=
  Option (SwitchQueueState × Option PfcFramePlan × Option PfcThresholdTransitionRecord)

def locate (s : PfcQueueState) (incoming : Option U64) : Option Nat :=
  s.ingresses.val.findIdx? (fun m => decide (some m.controlled_link = incoming))

def portIndex (s : PfcQueueState) (n : Nat) (h : n < s.ingresses.length) : Usize :=
  Usize.ofNatCore n (by grind)

theorem port_index_value (s : PfcQueueState) (n : Nat) (h : n < s.ingresses.length) :
    (portIndex s n h).val = n := by
  simp [portIndex]

/-- The iter_mut().find scan at scalar.rs:3231 and :6370 is modeled by
    first index. The selector is extracted and the update uses Vec's
    checked mutable access and the resulting writeback function. -/
def inlinePort (q : SwitchQueueState) (incoming : Option U64) (f : FlowDescriptor)
    (packet : PacketDescriptor) (k : EventKey) (node queue : U64) (a : PfcOccupancyAction) :
    Result PortResult := do
  let (state, put) ← q.pfc_state_mut
  match state with
  | none => ok (some (q, none, none))
  | some s =>
    match locate s incoming with
    | none => ok (some (q, none, none))
    | some n =>
      if h : n < s.ingresses.length then
        let (m, back) ← s.ingresses.index_mut_usize (portIndex s n h)
        let r ← inlineIngress m f packet k node queue a
        ok (r.map (fun out => (put (some {s with ingresses := back out.1}), out.2)))
      else fail .arrayOutOfBounds

theorem no_port_refines (q : SwitchQueueState) (incoming : Option U64) (f : FlowDescriptor)
    (packet : PacketDescriptor) (k : EventKey) (node queue : U64) (a : PfcOccupancyAction)
    (missing : ∀ s, q.pfc_state = ok (some s) →
        ∀ m ∈ s.ingresses.val, some m.controlled_link ≠ incoming) :
    inlinePort q incoming f packet k node queue a = ok (some (q, none, none)) := by
  obtain ⟨get, put⟩ := switch_access_refines q
  cases pick : view q.pfc with
  | none => simp only [inlinePort, put, pick, bind_ok, Aeneas.Std.uncurry]
  | some s =>
    have miss : locate s incoming = none := by
      apply List.findIdx?_eq_none_iff.mpr
      intro m mem
      exact decide_eq_false (missing s (by rw [get, pick]) m mem)
    simp only [inlinePort, put, pick, miss, bind_ok, Aeneas.Std.uncurry]

theorem first_port_iff (s : PfcQueueState) (incoming : Option U64) (n : Nat) :
    locate s incoming = some n ↔ ∃ h : n < s.ingresses.length,
      some s.ingresses.val[n].controlled_link = incoming ∧
      ∀ (j : Nat) (hj : j < n), some (s.ingresses.val[j]'(Nat.lt_trans hj h)).controlled_link ≠ incoming := by
  simp only [locate, List.findIdx?_eq_some_iff_getElem, decide_eq_true_eq,
    alloc.vec.Vec.length, ne_eq]

def writePort (s : PfcQueueState) (n : Nat) (h : n < s.ingresses.length)
    (m : PfcIngressState) : PfcQueueState :=
  {s with ingresses := s.ingresses.set (portIndex s n h) m}

theorem write_port_refines (s : PfcQueueState) (n : Nat) (h : n < s.ingresses.length)
    (m : PfcIngressState) (j : Nat) :
    (writePort s n h m).ingresses.val[j]? =
      if n = j then some m else s.ingresses.val[j]? := by
  simp only [writePort, alloc.vec.Vec.set, alloc.vec.Vec.from_val,
    List.getElem?_set, port_index_value, ite_eq_left h]

theorem port_refines (q : SwitchQueueState) (incoming : Option U64) (f : FlowDescriptor)
    (packet : PacketDescriptor) (k : EventKey) (node queue : U64) (a : PfcOccupancyAction)
    (s : PfcQueueState) (picked : q.pfc_state = ok (some s)) (n : Nat)
    (hit : locate s incoming = some n) (h : n < s.ingresses.length) :
    inlinePort q incoming f packet k node queue a = (do
      let r ← inlineIngress s.ingresses.val[n] f packet k node queue a
      ok (r.map (fun out => ({q with pfc := some (.Pfc (writePort s n h out.1))}, out.2)))) := by
  have put := (switch_access_refines q).2
  have which := (switch_picked_iff q s).mp picked
  obtain ⟨⟨m, back⟩, read, value, setter⟩ :=
    Protocols.success (s.ingresses.index_mut_usize_spec (portIndex s n h)
      (by rw [port_index_value]; exact h))
  simp only [port_index_value] at value
  simp only [inlinePort, put, which, view, hit, dite_eq_left h, read, bind_ok, Aeneas.Std.uncurry,
    value, setter, replace, writePort]

/-- For the first selected ingress the queue write, checked row and
    monitor replay are driven by one transition. Neither uniqueness
    of controlled links nor success of frame verification is assumed. -/
theorem port_monitor_refines (ms : Monitors) (cs : Channels) (node queue : U64)
    (seq count line : Nat) (p : Packet) (a : PfcOccupancyAction) (created : List Packet)
    (q : SwitchQueueState) (s : PfcQueueState) (picked : q.pfc_state = ok (some s))
    (link : U64) (n : Nat) (hit : locate s (some link) = some n) (h : n < s.ingresses.length)
    (m : PfcIngressState) (atPort : s.ingresses.val[n] = m)
    (f : FlowDescriptor) (packet : PacketDescriptor) (k : EventKey)
    (size : p.bytes = packet.size_bytes.val) (flow : p.flow = packet.flow.val)
    (i : U8) (priority : f.packet_priority packet.kind = ok i) (hi : i.val < 8)
    (present : ms.get? (node.val, link.val, i.val) = some (monitorOf m (cell m i hi)))
    (valid : domain k i (cell m i hi) a packet.size_bytes) :
    ∃ after frame row,
      inlinePort q (some link) f packet k node queue a = ok (some
        ({q with pfc := some (.Pfc (writePort s n h after))}, frame, some row)) ∧
      MechanismEventLog.PfcLog.checkRow (thresholdRow row line) = .ok () ∧
      consistent (cell after i hi) ∧
      (∀ j hj, j ≠ i → cell after j hj = cell m j hj) ∧
      LeanGuard.Days.LinkReplay.monitor ms cs node.val link.val i.val
          seq count k.time_ns.val line p (adding a) created =
        checkDelivery cs node seq count k.time_ns.val line p a (cell m i hi) created
          (ms.insert (node.val, link.val, i.val) (monitorOf after (cell after i hi))) frame := by
  obtain ⟨_, matched, _⟩ := (first_port_iff s (some link) n).mp hit
  rw [atPort, Option.some.injEq] at matched
  subst link
  obtain ⟨after, frame, row, run, checked, rest⟩ :=
    ingress_monitor_refines ms cs node queue seq count line p a created m f packet k size flow
      i priority hi present valid
  refine ⟨after, frame, row, ?_, checked, rest⟩
  rw [port_refines q _ f packet k node queue a s picked n hit h, atPort, run, bind_ok]
  rfl

end QueuePfcProof
