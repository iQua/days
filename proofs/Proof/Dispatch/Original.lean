import Proof.Dispatch.Facts

/-! # Reading an attempt from its stored descriptor -/

namespace DispatchProof.SwitchArm

open RustTime DaysExecutor HostArm

theorem Facts.original_kind (net : image.SimulationImage) (t : Facts) :
    (t.original net).kind = if t.kind = .roceTrimmed then .data else t.kind := by
  unfold Facts.original
  split <;> rfl

/-- **The identity of a stored packet**, which `run.known` and `run.made` ask for. -/
theorem identity_of {H : Type} {SPRAY : Bool} {net : image.SimulationImage} {fits : Facts → Prop}
    {payloads : RoleState (Model.family (Role H)) .host → Nat} {x : Completion.Rust} {p : Nat} {e : StoreSpec.Entry image.PacketDescriptor}
    (stored : packets x p = some e) :
    (reads SPRAY net fits payloads).identity x p = some ((factsOf e.descriptor).original net) := by
  change (packets x p).map _ = _
  rw [stored]; rfl

/-- The identity of a packet that no switch has cut is what its descriptor says. -/
theorem identity_whole {H : Type} {SPRAY : Bool} {net : image.SimulationImage} {fits : Facts → Prop}
    {payloads : RoleState (Model.family (Role H)) .host → Nat} {x : Completion.Rust} {p : Nat} {e : StoreSpec.Entry image.PacketDescriptor}
    (stored : packets x p = some e) (whole : kindOf e.descriptor.kind ≠ .roceTrimmed) :
    (reads SPRAY net fits payloads).identity x p = some (factsOf e.descriptor) :=
  (identity_of stored).trans (congrArg some (Facts.intact whole))

/-- A header had the lane of the packet it was cut from. -/
theorem Facts.original_lane {net : image.SimulationImage} {t : Facts} (lane : t.kind.deliveryLane = some .service) :
    (t.original net).kind.deliveryLane = some .service := by
  unfold Facts.original
  split
  · rfl
  · exact lane

/-- The length that the run fixed for a header is that of the whole packet. -/
theorem header_bytes {net : image.SimulationImage} {d : image.PacketDescriptor} (marked : kindOf d.kind = .roceTrimmed) :
    ∃ psn, ((factsOf d).original net).size.val = (originalBytes net d.flow psn).val := by
  unfold Facts.original
  rw [ite_eq_left (show (factsOf d).kind = .roceTrimmed from marked)]
  exact ⟨_, rfl⟩

/-- Only a flow with a selective sender has a length for a header. -/
theorem Paired.of_bytes {net : image.SimulationImage} {flow : event.FlowId} {psn : Nat} (some' : (originalBytes net flow psn).val ≠ 0) :
    Paired net flow := by
  by_contra off
  unfold originalBytes at some'
  rw [ite_eq_left (by rw [Bool.not_eq_true', Bool.eq_false_iff]; exact mt paired_iff.mp off)] at some'
  exact some' rfl

theorem Facts.original_whole (net : image.SimulationImage) (t : Facts) :
    (t.original net).kind ≠ .roceTrimmed := by
  rw [Facts.original_kind]
  split <;> simp_all

@[simp] theorem Facts.original_dated (net : image.SimulationImage) (t : Facts) :
    (t.original net).dated = t.dated := by
  unfold Facts.original
  split <;> rfl

theorem original_data (net : image.SimulationImage) (q : image.PacketDescriptor) :
    ((factsOf q).original net).kind = .data ↔ forward q.kind = true := by
  rw [Facts.original_kind, forward_kind, decide_eq_true_eq]
  by_cases header : kindOf q.kind = .roceTrimmed <;> simp [factsOf, header]

theorem original_eq_of_not_data {net : image.SimulationImage} {t : Facts}
    (notData : (t.original net).kind ≠ .data) : t.original net = t := by
  apply Facts.intact
  intro header
  exact notData (by rw [Facts.original_kind, ite_eq_left header])

end DispatchProof.SwitchArm

namespace DispatchProof.Wiring

open DaysExecutor HostArm

/-- The image's packet table describes the size, flow and direction of `d`. -/
structure Tells {S : StateFamily} (image : SimulationImage S) (d : RustTime.image.PacketDescriptor) :
    Prop where
  size : kindOf d.kind ≠ .roceTrimmed → image.payloadBytes d.id.val = d.size_bytes.val
  header : kindOf d.kind = .roceTrimmed → ∃ t, image.trimming = some t ∧
    min t.sizeBytes (image.payloadBytes d.id.val) = d.size_bytes.val
  flow : (image.packetIdentity d.id.val).flow = d.flow.val
  data : (image.packetIdentity d.id.val).kind = .data ↔ forward d.kind = true

/-- **What a run with trimming says of the copy `d` on the link `l`.** The validator bounds the delay of a cut copy only for the flow of a
    selective RoCE sender and only behind the link out of its host, because no other packet and no host cuts. `header` gives the place, and the length of the
    whole packet as `Facts.original` reads it: 0 for a flow without a selective sender. The validator checks a packet that the image has already cut only as
    a cut one, and by `intact` the model has no cut where a whole copy leaves. In a run without trimming both parts say nothing. -/
structure Crosses {S : StateFamily} (image : SimulationImage S) (net : RustTime.image.SimulationImage) (d : RustTime.image.PacketDescriptor)
    (l : RustTime.image.LinkDescriptor) : Prop where
  header : kindOf d.kind = .roceTrimmed → HasRole image l.source.val .switch ∧
    ∃ psn, image.payloadBytes d.id.val = (SwitchArm.originalBytes net d.flow psn).val
  intact : kindOf d.kind ≠ .roceTrimmed → image.headerAt l.source.val d.id.val = false

end DispatchProof.Wiring
