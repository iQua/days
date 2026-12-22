import Proof.Pfc.HostRoleQueue

/-! Concrete finite models for proof witnesses. A contiguous queue is
one possible ring layout. Raw lookup uses descriptor IDs, leaving packet
classification and transmission selection to the extracted roles. -/

namespace PfcControl.PhysicalQueue

open Aeneas Aeneas.Std Result RustTime.event RustTime.image RustTime.scalar

def contents (q : Slice PayloadId) := q.val

def ops : pfc.host.Queue (Slice PayloadId) where
  slices q := ok (q, Slice.from [] (Nat.zero_le _))
  head q := ok q.val.head?
  pop q := ok (q.val.head?, Slice.from q.val.tail (by simp; exact q.length_ineq.trans (Nat.le_succ _)))
  remove q i := ok (q.val[i.val]?, Slice.from (q.val.eraseIdx i.val)
    ((List.eraseIdx_sublist _ _).length_le.trans q.length_ineq))

theorem model (q : Slice PayloadId) : HostRole.Deque ops contents q := by
  refine ⟨rfl, ⟨q, Slice.from [] (Nat.zero_le _), rfl, by simp [contents]⟩, q.length_ineq,
    fun i id hit => ?_, ⟨_, rfl, by simp [contents]⟩⟩
  unfold contents at hit
  simp only [ops, contents, hit]
  exact ⟨_, rfl, by simp⟩

private def reader {T A B : Type} (get : T → A → B) : core.ops.function.Fn T A B :=
  ⟨⟨⟨fun t id => ok (get t id)⟩, fun t id => ok (get t id, t)⟩, fun t id => ok (get t id)⟩

def read : Reception.PacketRead (List PacketDescriptor) :=
  reader fun xs id =>
    match xs.find? (·.id == id) with
    | some p => .Ok p
    | none => .Err (.UnknownPacket id)

def flows : Reception.FlowRead (List FlowDescriptor) :=
  reader fun xs id =>
    match xs.find? (·.id == id) with
    | some f => .Ok f
    | none => .Err (.UnknownFlow id)

/-- The class of a packet of one of the image's flows. -/
def kinds : Switch.KindRead (List FlowDescriptor) := Switch.classOf flows

end PfcControl.PhysicalQueue
