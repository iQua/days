import Proof.QueuePfc.Trace

namespace QueuePfcProof

open Aeneas Aeneas.Std Result RustQueuePfc.image RustQueuePfc.mechanism_trace
open RustQueuePfc.scalar (PfcFramePlan)
open RustQueuePfc.event (EventKey)
open LeanGuard.Days.MechanismEventLog

abbrev slot := core.convert.num.FromUsizeU8.from

theorem slot_value (i : U8) : (slot i).val = i.val := by
  exact core.convert.num.FromUsizeU8.from_val_eq i

theorem bound {α : Type} (v : Aeneas.Std.Array α 8#usize) (i : U8) (h : i.val < 8) :
    i.val < v.val.length := by
  rw [Aeneas.Std.Array.length_eq]
  exact h

def cell (m : PfcIngressState) (i : U8) (h : i.val < 8) : Cell :=
  ⟨m.xon_threshold_bytes.val[i.val]'(bound _ i h),
   m.xoff_threshold_bytes.val[i.val]'(bound _ i h),
   m.buffer_capacity_bytes.val[i.val]'(bound _ i h),
   m.max_frame_bytes.val[i.val]'(bound _ i h),
   m.occupancy_bytes.val[i.val]'(bound _ i h),
   m.pause_asserted.val[i.val]'(bound _ i h)⟩

def readCell (m : PfcIngressState) (i : U8) : Result Cell := do
  let j := slot i
  let xoff ← m.xoff_threshold_bytes.index_usize j
  let xon ← m.xon_threshold_bytes.index_usize j
  let capacity ← m.buffer_capacity_bytes.index_usize j
  let frame ← m.max_frame_bytes.index_usize j
  let depth ← m.occupancy_bytes.index_usize j
  let asserted ← m.pause_asserted.index_usize j
  ok ⟨xon, xoff, capacity, frame, depth, asserted⟩

theorem read_index {α : Type} (v : Aeneas.Std.Array α 8#usize) (i : U8) :
    v.index_usize (slot i) = if h : i.val < 8 then ok (v.val[i.val]'(bound _ i h))
      else fail .arrayOutOfBounds := by
  simp only [Aeneas.Std.Array.index_usize, Aeneas.Std.Array.getElem?_Usize_eq, slot_value]
  by_cases h : i.val < 8
  · rw [dite_eq_left h, List.getElem?_eq_getElem (bound v i h)]
  · rw [dite_eq_right h, List.getElem?_eq_none (by
      rw [Aeneas.Std.Array.length_eq]
      exact Nat.le_of_not_lt h)]

theorem read_cell_refines (m : PfcIngressState) (i : U8) :
    readCell m i = if h : i.val < 8 then ok (cell m i h) else fail .arrayOutOfBounds := by
  by_cases h : i.val < 8 <;> simp [readCell, read_index, h, cell]

def setCell (m : PfcIngressState) (i : U8) (d : U64) (asserted : Bool) : PfcIngressState :=
  {m with occupancy_bytes := m.occupancy_bytes.set (slot i) d,
          pause_asserted := m.pause_asserted.set (slot i) asserted}

/-- Normalized writeback, including writing the unchanged assertion bit
    on no edge. Both changed fields use Aeneas' checked array update. -/
def writeCell (m : PfcIngressState) (i : U8) (d : U64) (asserted : Bool) :
    Result PfcIngressState := do
  let depth ← m.occupancy_bytes.update (slot i) d
  let flags ← m.pause_asserted.update (slot i) asserted
  ok {m with occupancy_bytes := depth, pause_asserted := flags}

theorem write_index {α : Type} (v : Aeneas.Std.Array α 8#usize) (i : U8) (a : α) :
    v.update (slot i) a = if i.val < 8 then ok (v.set (slot i) a) else fail .arrayOutOfBounds := by
  simp only [Aeneas.Std.Array.update, Aeneas.Std.Array.getElem?_Usize_eq, slot_value]
  by_cases h : i.val < 8
  · rw [ite_eq_left h, List.getElem?_eq_getElem (bound v i h)]
    simp only [Aeneas.Std.Array.set, slot_value]
  · rw [ite_eq_right h, List.getElem?_eq_none (by
      rw [Aeneas.Std.Array.length_eq]
      exact Nat.le_of_not_lt h)]

theorem write_cell_refines (m : PfcIngressState) (i : U8) (d : U64) (asserted : Bool) :
    writeCell m i d asserted = if i.val < 8 then ok (setCell m i d asserted)
      else fail .arrayOutOfBounds := by
  by_cases h : i.val < 8 <;> simp [writeCell, write_index, h, setCell]

theorem cell_after (m : PfcIngressState) (i j : U8) (hj : j.val < 8) (d : U64)
    (asserted : Bool) :
    cell (setCell m i d asserted) j hj =
      if i = j then {(cell m j hj) with depth := d, asserted := asserted} else cell m j hj := by
  simp only [cell, setCell, Aeneas.Std.Array.set, Aeneas.Std.Array.from_val, slot_value,
    List.getElem_set, UScalar.eq_equiv]
  split <;> rfl

def pause : PfcControlAction → Bool
  | .Pause => true
  | .Resume => false

def plan (m : PfcIngressState) (i : U8) (flow : U64) (control : PfcControlAction) :
    PfcFramePlan :=
  ⟨m.control_channel_index, flow, ⟨m.controlled_link, i, pause control⟩⟩

abbrev IngressResult :=
  Option (PfcIngressState × Option PfcFramePlan × Option PfcThresholdTransitionRecord)

/-- Composition of the extracted priority, checked array operations and
    the two inline threshold updates. The caller has already located the
    ingress and chosen admission or service. Outer none is CounterOverflow. -/
def inlineIngress (m : PfcIngressState) (f : FlowDescriptor) (packet : PacketDescriptor)
    (k : EventKey) (node queue : U64) (a : PfcOccupancyAction) : Result IngressResult := do
  let i ← f.packet_priority packet.kind
  let s ← readCell m i
  if s.xoff = 0#u64 then ok (some (m, none, none))
  else
    match checked s a packet.size_bytes with
    | none => ok none
    | some d =>
      let after ← writeCell m i d (edge s a d).1
      let frame := (edge s a d).2.map (plan m i packet.flow)
      let row := snapshot k node queue m.controlled_link i s a packet.size_bytes d
      ok (some (after, frame, some row))

theorem ingress_refines (m : PfcIngressState) (f : FlowDescriptor) (packet : PacketDescriptor)
    (k : EventKey) (node queue : U64) (a : PfcOccupancyAction) (i : U8)
    (priority : f.packet_priority packet.kind = ok i) :
    inlineIngress m f packet k node queue a =
      if h : i.val < 8 then
        let s := cell m i h
        if s.xoff = 0#u64 then ok (some (m, none, none))
        else ok ((checked s a packet.size_bytes).map (fun d =>
          (setCell m i d (edge s a d).1, (edge s a d).2.map (plan m i packet.flow),
            some (snapshot k node queue m.controlled_link i s a packet.size_bytes d))))
      else fail .arrayOutOfBounds := by
  rw [inlineIngress, priority, bind_ok, read_cell_refines]
  by_cases h : i.val < 8
  · rw [dite_eq_left h, bind_ok, dite_eq_left h]
    dsimp only
    split
    · rfl
    cases checked (cell m i h) a packet.size_bytes <;> simp [write_cell_refines, h]
  · simp only [dite_eq_right h, bind_fail]

theorem ingress_trace_iff (m : PfcIngressState) (f : FlowDescriptor) (packet : PacketDescriptor)
    (k : EventKey) (node queue : U64) (a : PfcOccupancyAction) (i : U8)
    (priority : f.packet_priority packet.kind = ok i) (h : i.val < 8) (line : Nat) :
    (∃ after frame row, inlineIngress m f packet k node queue a = ok (some (after, frame, some row)) ∧
      PfcLog.checkRow (thresholdRow row line) = .ok ()) ↔
    domain k i (cell m i h) a packet.size_bytes := by
  rw [← threshold_trace_iff k node queue m.controlled_link i (cell m i h) a packet.size_bytes line]
  simp only [ingress_refines m f packet k node queue a i priority, dite_eq_left h]
  by_cases disabled : (cell m i h).xoff = 0#u64
  · simp [disabled]
  cases checked (cell m i h) a packet.size_bytes <;> simp [disabled]

end QueuePfcProof
