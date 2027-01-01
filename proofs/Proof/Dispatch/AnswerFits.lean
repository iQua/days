import Proof.Dispatch.AnswerCase
import Proof.Dispatch.Edges

/-! # An answer meets the size condition

`Edges.Fits` is what the validator's channel check covers. An answer has the size that its receiver keeps,
and the receiver keeps it from the image on. An ACK or NACK of Go-back-N or HPCC acknowledges what the
receiver expects, which is at an edge. `Reception.answer_fits` is this for every receiver of the arm, from the
host after the call. -/

namespace DispatchProof.HostArm

open Aeneas Aeneas.Std Result RustTime DaysExecutor DispatchSpec EventProof FelProof.Live
open Model Completion SwitchArm

/-- **An answer fits.** The host is `s` before the call and `s'` after it. The receiver of the answer is at `s'`,
    and an acknowledgment names what this receiver expects. `base` is the size of an answer of the receiver, without the blocks of SACK. -/
theorem Reception.sized_answer_fits {image : SimulationImage (family (Role Kept))} {SPRAY : Bool} {A Y : Type} {d : Driver A Rust Y}
    {net : RustTime.image.SimulationImage} {fits : SwitchArm.Facts → Prop}
    {fix : Fixed SwitchArm.Facts SideRecords (Option spray.DecodedPath)} {body : Body (family (Role Kept))}
    {arm : model.TransitionHandler} {course : Course} {reached : Reached Kept}
    (sized : ∀ t, fits t ↔ Edges.Fits net t)
    (run : InRun d image (reads SPRAY net fits payloads) course fix arm body reached)
    {x : Rust} {m : MachineState (family (Role Kept))} (there : reached x m) {slot : Nat} {s s' : RustTime.image.HostState}
    (host : (states x.hosts)[slot]? = some s) (hears : Reception net s s') {p : Nat}
    {e : StoreSpec.Entry RustTime.image.PacketDescriptor} {base : U64} (stored : packets x p = some e)
    (data : kindOf e.descriptor.kind = .data) {made : RustTime.image.PacketDescriptor} (kind : kindOf made.kind = .feedback)
    (flow : made.flow = e.descriptor.flow) (swift : SwitchArm.dated made.kind = true → SwitchArm.dated e.descriptor.kind = true)
    (tag : falconPacket made.kind = falconPacket e.descriptor.kind)
    (size : (made.flow, base) ∈ Edges.replies (receiversOf s') s'.roce_selective) (enough : Edges.ReplySize base made.size_bytes)
    (ack : nsccAck true made.kind = true → Edges.selectiveRow s'.roce_selective made.flow base)
    (ends : ∀ n, edgeOf made = some n → Edges.Separate net ∧
      ∃ r ∈ (receiversOf s').roce, r.flow = made.flow ∧ r.expected_psn.val = n) : fits (factsOf made) := by
  have still := run.still there
  have others' : (others x)[slot]? = some ⟨s.roce_selective, (indices x.hosts)[slot]?.map fun i => i.index.generators_by_flow,
      receiversOf s, s.stages.val, (indices x.hosts)[slot]?.map fun i => i.index.stage_views,
      (indices x.hosts)[slot]?.map fun i => i.index.receivers_by_flow, s.next_payload_seq.val,
      waitingOf s.pfc, turnsOf s.generators.val.length s.pfc, scores s.tcp_receivers⟩ := by
    unfold others; rw [List.getElem?_mapIdx, host]; rfl
  have cause := (run.fits there p (factsOf e.descriptor) (identity_whole stored fun is => absurd (is.symm.trans data) (by decide))).imp_right (sized _).1
  refine (sized _).2 (Edges.fits_forward_reply still others' cause data kind flow swift tag ?_ enough ?_ (fun n is => ?_) fun n is => ?_)
  · have same' : Edges.replies (receiversOf s') s'.roce_selective = Edges.replies (receiversOf s) s.roce_selective := by
      unfold Edges.replies
      rw [hears.replies, show recorded s'.roce_selective = recorded s.roce_selective from congrArg Prod.snd hears.selective]
    exact same' ▸ size
  · intro is
    have row := ack is
    unfold Edges.selectiveRow at row
    rw [show recorded s'.roce_selective = recorded s.roce_selective from congrArg Prod.snd hears.selective] at row
    exact row
  · obtain ⟨_, r, mem, own, eq⟩ := ends n is
    exact eq ▸ own ▸ hears.received (at_host still.received host) r mem
  · obtain ⟨separate, r, mem, own, _⟩ := ends n is
    have rows := hears.replies
    unfold Receivers.fixed at rows
    simp only [Prod.mk.injEq, List.cons.injEq, and_true] at rows
    have row : (r.flow, r.ack_size_bytes) ∈ (receiversOf s).roce.map fun r => (r.flow, r.ack_size_bytes) :=
      rows.1.2.1 ▸ List.mem_map_of_mem mem
    obtain ⟨r0, mem0, eq⟩ := List.mem_map.mp row
    rw [← own, ← (Prod.mk.inj eq).1]
    exact separate.answered still others' mem0

/-- The same for an answer of the size that its receiver fixes. -/
theorem Reception.answer_fits {image : SimulationImage (family (Role Kept))} {SPRAY : Bool} {A Y : Type} {d : Driver A Rust Y}
    {net : RustTime.image.SimulationImage} {fits : SwitchArm.Facts → Prop}
    {fix : Fixed SwitchArm.Facts SideRecords (Option spray.DecodedPath)} {body : Body (family (Role Kept))}
    {arm : model.TransitionHandler} {course : Course} {reached : Reached Kept}
    (sized : ∀ t, fits t ↔ Edges.Fits net t)
    (run : InRun d image (reads SPRAY net fits payloads) course fix arm body reached)
    {x : Rust} {m : MachineState (family (Role Kept))} (there : reached x m) {slot : Nat} {s s' : RustTime.image.HostState}
    (host : (states x.hosts)[slot]? = some s) (hears : Reception net s s') {p : Nat}
    {e : StoreSpec.Entry RustTime.image.PacketDescriptor} (stored : packets x p = some e)
    (data : kindOf e.descriptor.kind = .data) {made : RustTime.image.PacketDescriptor} (kind : kindOf made.kind = .feedback)
    (flow : made.flow = e.descriptor.flow) (swift : SwitchArm.dated made.kind = true → SwitchArm.dated e.descriptor.kind = true)
    (tag : falconPacket made.kind = falconPacket e.descriptor.kind)
    (size : (made.flow, made.size_bytes) ∈ Edges.replies (receiversOf s') s'.roce_selective)
    (ack : nsccAck true made.kind = true → Edges.selectiveRow s'.roce_selective made.flow made.size_bytes)
    (ends : ∀ n, edgeOf made = some n → Edges.Separate net ∧
      ∃ r ∈ (receiversOf s').roce, r.flow = made.flow ∧ r.expected_psn.val = n) : fits (factsOf made) :=
  hears.sized_answer_fits sized run there host stored data kind flow swift tag size (.base _) ack ends

theorem edge_ordinary {d : image.PacketDescriptor} {n : Nat} (edge : edgeOf d = some n) :
    falconPacket d.kind = false := by
  unfold edgeOf at edge
  split at edge <;> simp_all [falconPacket]

/-- A cumulative acknowledgment is never an NSCC ACK. -/
theorem not_nscc {d : image.PacketDescriptor} {n : Nat} (edge : edgeOf d = some n) :
    nsccAck true d.kind = false := by
  unfold edgeOf at edge
  split at edge <;> simp_all [nsccAck]

/-- The row of a Go-back-N or HPCC receiver in the table of the answers. -/
theorem roce_row {s : image.HostState} {r : image.RoceReceiverState} (mem : r ∈ (receiversOf s).roce) :
    (r.flow, r.ack_size_bytes) ∈ Edges.replies (receiversOf s) s.roce_selective :=
  List.mem_append_left _ (List.mem_flatten.mpr ⟨_, .tail _ (.head _), List.mem_map_of_mem mem⟩)

end DispatchProof.HostArm
