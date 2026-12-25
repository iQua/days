import Proof.Pfc.Controllers
import Proof.Pfc.Order

namespace PfcControl

open DaysExecutor

variable {State : StateFamily} (image : SimulationImage State) (p : Port) (f : Frame)

/-- The payload of the ready event is one of the waiting packets, so no
child names a control frame. The input and output ports expose the same
service slots. -/
theorem step_local
    (service : ∀ id ∈ p.waiting.map Waiting.payload ++ p.busy.toList,
      (image.packetIdentity id).kind.deliveryLane = some .service) :
    let s := step p f
    (∀ e ∈ s.children, e.kind ≠ .remoteArrival ∧ isPfcPayload image e.payload = false) ∧
    (∀ id ∈ s.port.waiting.map Waiting.payload ++ s.port.busy.toList,
      isPfcPayload image id = false) := by
  have clean (id) (mem : id ∈ p.waiting.map Waiting.payload ++ p.busy.toList) :
      isPfcPayload image id = false := by simp [isPfcPayload, service id mem]
  refine ⟨?_, clean⟩
  intro e he
  obtain ⟨id, ready, rfl⟩ := (child_source p f e).mp he
  obtain ⟨_, _, _, _, w, _, ⟨_, _, eq, _⟩, val⟩ := (wake_iff p f id).mp ready
  exact ⟨by simp [child], clean _ (List.mem_append_left _ (List.mem_map.mpr ⟨w, by simp [eq], val⟩))⟩

/-- For any executor result projecting this step, the received frame is
absent from its children and wire copies. This concerns the local owners,
without assuming that a global packet store has been reclaimed. -/
theorem step_terminal (node : NodeDescriptor) (result : TransitionResult State node.kind)
    (frame : (image.packetIdentity f.payload).kind = .pfc f.header)
    (service : ∀ id ∈ p.waiting.map Waiting.payload ++ p.busy.toList,
      (image.packetIdentity id).kind.deliveryLane = some .service)
    (children : result.children = (step p f).children)
    (copies : result.nextState.wireCopies = (step p f).port.waiting.map Waiting.payload ++
      (step p f).port.busy.toList) :
    OutOfBandChildrenValid image node f.event result ∧
      f.payload ∉ result.children.map Event.payload ∧ f.payload ∉ result.nextState.wireCopies := by
  have control : isPfcPayload image f.payload = true := by
    simp [isPfcPayload, frame, PacketKind.deliveryLane]
  obtain ⟨localOnly, data⟩ := step_local image p f service
  rw [← children] at localOnly
  rw [← copies] at data
  have empty : (result.children.filter fun e => decide (e.kind = .remoteArrival ∧
      (image.packetIdentity e.payload).kind.deliveryLane ≠ some .service)) = [] := by
    simp only [List.filter_eq_nil_iff, decide_eq_true_eq]
    intro e he
    simp [(localOnly e he).1]
  refine ⟨?_, ?_, ?_⟩
  · unfold OutOfBandChildrenValid
    simp only [empty, List.length_nil, Nat.zero_le, Frame.event, reduceCtorEq, false_implies,
      List.not_mem_nil, true_and]
    exact ⟨fun _ => trivial, fun e he h => by simp [(localOnly e he).2] at h, data⟩
  · intro mem
    obtain ⟨e, he, eq⟩ := List.mem_map.mp mem
    have clean := (localOnly e he).2
    simp [eq, control] at clean
  · intro mem
    exact Bool.noConfusion (control.symm.trans (data _ mem))

end PfcControl
