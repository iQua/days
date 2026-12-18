import Proof.Pfc.Controllers
import Proof.Pfc.Order
import Proof.Pfc.Restart

namespace PfcControl

open DaysExecutor

variable {State : StateFamily} (image : SimulationImage State) (o : Owner) (p : Port) (f : Frame)

/-- Packet identity separates wire traffic from permanent local timer tokens.
The input and output ports expose the same service slots. -/
theorem step_local
    (service : ∀ id ∈ p.waiting.map Waiting.payload ++ p.busy.toList,
      (image.packetIdentity id).kind.deliveryLane = some .service)
    (timers : ∀ stop qs, o = .host stop qs → ∀ q ∈ qs,
      (image.packetIdentity q.token).kind = .rocePacingTimer) :
    let s := step o p f
    (∀ e ∈ s.children, e.kind ≠ .remoteArrival ∧ isPfcPayload image e.payload = false) ∧
    (∀ id ∈ s.port.waiting.map Waiting.payload ++ s.port.busy.toList,
      isPfcPayload image id = false) := by
  have clean (id) (mem : id ∈ p.waiting.map Waiting.payload ++ p.busy.toList) :
      isPfcPayload image id = false := by simp [isPfcPayload, service id mem]
  refine ⟨?_, clean⟩
  intro e he
  rcases child_source o p f e he with ⟨ready, kind, _⟩ | ⟨r, mem, _, kind, token, _⟩
  · obtain ⟨_, _, _, _, w, _, ⟨_, _, eq, _⟩, val⟩ := (wake_iff p f _).mp ready
    refine ⟨by simp [kind], clean _ (List.mem_append_left _ ?_)⟩
    exact List.mem_map.mpr ⟨w, by simp [eq], val⟩
  · refine ⟨by simp [kind], ?_⟩
    cases o with
    | switch => simp [(step_switch p f).2] at mem
    | host stop qs =>
      have prior := ((step_resume_iff stop qs p f r).mp mem).1
      simp [isPfcPayload, token, timers stop qs rfl r.pair prior, PacketKind.deliveryLane]

/-- For any executor result projecting this step, the received frame is
absent from its children and wire copies. This concerns the local owners,
without assuming that a global packet store has been reclaimed. -/
theorem step_terminal (node : NodeDescriptor) (result : TransitionResult State node.kind)
    (frame : (image.packetIdentity f.payload).kind = .pfc f.header)
    (service : ∀ id ∈ p.waiting.map Waiting.payload ++ p.busy.toList,
      (image.packetIdentity id).kind.deliveryLane = some .service)
    (timers : ∀ stop qs, o = .host stop qs → ∀ q ∈ qs,
      (image.packetIdentity q.token).kind = .rocePacingTimer)
    (children : result.children = (step o p f).children)
    (copies : result.nextState.wireCopies = (step o p f).port.waiting.map Waiting.payload ++
      (step o p f).port.busy.toList) :
    OutOfBandChildrenValid image node f.event result ∧
      f.payload ∉ result.children.map Event.payload ∧ f.payload ∉ result.nextState.wireCopies := by
  have control : isPfcPayload image f.payload = true := by
    simp [isPfcPayload, frame, PacketKind.deliveryLane]
  obtain ⟨localOnly, data⟩ := step_local image o p f service timers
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
