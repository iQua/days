import Proof.Adaptive.ChoiceSpec
import Proof.Adaptive.Search

/-! # Reading the local switch and the oriented packet endpoints -/

namespace AdaptiveProof

open Aeneas Aeneas.Std Result RustTime
open StoreProof (store_get residentInst copyInst payloadOf reads)

theorem travels_forward (k : image.PacketKind) :
    k.travels_forward = ok (forward k) := by
  cases k <;> simp [image.PacketKind.travels_forward, image.PacketKind.is_data, forward]

theorem Located.slot {a : Arrival} (h : Located a) :
    a.x.local_state_slot a.node = ok (.Ok a.slot) := by
  rcases h.owner with ⟨whole, slot⟩ | ⟨worker, slot⟩
  · simp only [scalar.TransitionState.local_state_slot, scalar.state_slot, whole, slot, lift, bind_ok]
  · simp [scalar.TransitionState.local_state_slot, scalar.state_slot, worker, slot,
      image.NodeDescriptor.Insts.CoreCmpPartialEqNodeDescriptor.eq,
      event.NodeId.Insts.CoreCmpPartialEqNodeId.eq, h.switch, model.NodeKind.Insts.CoreCmpPartialEqNodeKind.eq]

theorem Located.state {a : Arrival} (h : Located a) :
    scalar.adaptive.TransitionState.adaptive_state a.x a.slot a.node.id = ok (.Ok a.st) := by
  have inside : a.slot < alloc.vec.Vec.len a.runtime.switches :=
    (List.getElem?_eq_some_iff.mp h.record).1
  simp only [scalar.adaptive.TransitionState.adaptive_state, h.runtime, inside, ↓reduceIte,
    readVec h.record, bind_ok]

theorem Located.ends {a : Arrival} (h : Located a) :
    ∃ (pkt : image.PacketDescriptor) (flow : spray.SprayFlowState),
      a.x.packet a.id = ok (.Ok pkt) ∧
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice spray.SprayFlowState) a.plan.flows
        (UScalar.cast .Usize pkt.flow) = ok flow ∧
      flow.slots (¬ forward pkt.kind) = ok (a.ends.src, a.ends.dst) := by
  obtain ⟨r, flow, get, row, slots⟩ := h.packet
  refine ⟨r.descriptor, flow, ?_, readVec row, ?_⟩
  · unfold scalar.TransitionState.packet scalar.resident_packet
    rw [store_get residentInst copyInst payloadOf reads _ h.packets, get, bind_ok]
    simp [core.option.Option.map, core.option.Option.ok_or,
      scalar.resident_packet.closure.Insts.CoreOpsFunctionFnOnceTupleShared1ResidentPacketPacketDescriptor.call_once]
  · rw [SprayProof.slots_refines, slots]
    cases forward r.descriptor.kind <;> rfl

theorem Located.policy_on {a : Arrival} (h : Located a) :
    scalar.adaptive.TransitionState.adaptive_choice a.x a.node a.id =
    scalar.adaptive.TransitionState.choose_uplink a.x a.node a.id := by
  simp only [scalar.adaptive.TransitionState.adaptive_choice, h.plan, spray.SprayImage.adaptive,
    h.policy, bind_ok, ↓reduceIte]

theorem without_policy : WithoutClaim := by
  intro x n id absent
  unfold scalar.adaptive.TransitionState.adaptive_choice
  cases hp : x.image.spray with
  | none => rfl
  | some plan =>
    have other := absent plan hp
    unfold spray.SprayImage.adaptive
    cases hk : plan.config.mode <;> first | exact (other hk).elim | simp [hk]

private theorem one_way {a : Arrival} (shape : Shape a.plan.fabric)
    (direct : a.node.state_slot = a.ends.last ∨ a.hops.length = 1) :
    let host := UScalar.cast .U64 a.ends.dst
    ∃ answer, adaptive.route a.plan.fabric a.x.image.seed a.node.state_slot a.st.decisions host
      a.ends.last = ok (some answer) ∧ (answer = .Host host ∨ ∃ p, answer = .Switch p) := by
  intro host
  unfold adaptive.route
  by_cases home : a.node.state_slot = a.ends.last
  · exact ⟨_, by rw [ite_eq_left home], .inl rfl⟩
  obtain ⟨h, run, order, _⟩ := next_hops_refines a.plan.fabric a.node.state_slot a.ends.last shape
  have count : h.count = 1#u32 := by
    apply UScalar.eq_of_val_eq
    rw [← length_expand, order]
    exact direct.resolve_left home
  exact ⟨.Switch h.first, by simp only [home, ↓reduceIte, run, bind_ok, count], .inr ⟨_, rfl⟩⟩

/-- A control frame has no flow-table or rank obligation. Even a switch
    with several uplinks keeps the complete state, including its memory. -/
theorem control_unchanged {x : State} {n : image.NodeDescriptor} {id : event.PayloadId}
    {slot : Usize} {d : image.PacketDescriptor}
    (localSlot : x.local_state_slot n = ok (.Ok slot)) (packet : x.packet id = ok (.Ok d))
    (frame : d.kind.is_control_frame = ok true) :
    scalar.adaptive.TransitionState.choose_uplink x n id = ok (.Ok (), x) ∧
    scalar.adaptive.TransitionState.adaptive_choice x n id = ok (.Ok (), x) := by
  have same : scalar.adaptive.TransitionState.choose_uplink x n id = ok (.Ok (), x) := by
    cases plan : x.image.spray <;>
      simp only [scalar.adaptive.TransitionState.choose_uplink, plan, localSlot, packet, frame,
        core.result.Result.Insts.CoreOpsTry.branch, bind_ok, ↓reduceIte]
  refine ⟨same, ?_⟩
  unfold scalar.adaptive.TransitionState.adaptive_choice
  cases plan : x.image.spray with
  | none => rfl
  | some a =>
    cases mode : a.config.mode <;> simp only [spray.SprayImage.adaptive, mode, bind_ok,
      Bool.false_eq_true, ↓reduceIte, same]

theorem direct_unchanged : DirectClaim := by
  intro a h shape direct
  obtain ⟨pkt, flow, packet, row, ends⟩ := h.ends
  have routed : pkt.kind.is_control_frame = ok false ∨ pkt.kind.is_control_frame = ok true := by
    cases pkt.kind <;> first | exact .inl rfl | exact .inr rfl
  rcases routed with ordinary | frame
  case inr => exact control_unchanged h.slot packet frame
  obtain ⟨answer, probe, kind⟩ := one_way shape direct
  rw [h.policy_on]
  rw [and_self]
  simp only [scalar.adaptive.TransitionState.choose_uplink, h.plan, h.slot, bind_ok,
      core.result.Result.Insts.CoreOpsTry.branch, packet, ordinary, Bool.false_eq_true, ↓reduceIte, lift, row, travels_forward,
      ends, uncurry_apply_pair, h.state, readVec h.attached.2, probe]
  rcases kind with rfl | ⟨_, rfl⟩ <;> rfl

end AdaptiveProof
