import Proof.Dispatch.OnSpec.AdaptiveRule

/-! # All arrivals of an adaptive run

PFC frames leave the decision state alone. For data at a shared
switch the output link of the queue and the link
at the actual hop of the decoded path coincide. The incoming and
outgoing paths have the same earlier links. A single queue cannot
give rise to a comparison, even on a saved image. -/

namespace DispatchProof.OnSpec.Adaptive

open Aeneas Aeneas.Std Result RustTime DaysExecutor DispatchSpec EventProof FelProof FelProof.Live
open Model Completion SwitchArm Assembly AdaptiveArm

variable {H M A Y : Type} {r : Setting H M A Y} {plan : spray.SprayImage}
    {frames : List (Frame Rows)} {swift : Bool} {includeRank : event.PayloadId → Prop}

def Choices (r : Setting H M A Y) (plan : spray.SprayImage) (frames : List (Frame Rows))
    (includeRank : event.PayloadId → Prop) : Prop :=
  ∀ i v x n, r.log[i]? = some v → StartsAt r.d r.x₀ r.log i x → Targeted r v n →
    ∃ s e w input res, Incoming r x s n v.parent (r.c.marks v.parent) e ∧
      frames[i]? = some ⟨⟨n.id.val, .switch, n.state_slot.val⟩, project r.c.marks v.parent, input, res⟩ ∧
      input = s.localState ⟨n.id.val, .switch, n.state_slot.val⟩ ∧
      scalar.adaptive.TransitionState.adaptive_choice x n v.parent.payload = ok (.Ok (), w) ∧
      memories v.shown = memories w ∧
      DecisionAt x w e.descriptor (∃ f rt st leaf out, Start.entryOf plan e.descriptor.flow = some f ∧
        plan.fabric.host_switch.val[(toSlot f (HostArm.forward e.descriptor.kind)).val]? = some leaf ∧
        x.spray = some rt ∧ rt.switches.val[n.state_slot.val]? = some st ∧
        let a := arrival x n plan rt st e.descriptor f leaf
        (input.privateState.rest.queues.length = 1 ∧ w = x ∧ Forced a out ∧
          ∀ ports, StepAt a ports out (a.sw ports)) ∨
        (input.privateState.rest.queues.length ≠ 1 ∧
          ∃ q l old value u z, input.privateState.rest.queues[r.values.slot v.parent]? = some q ∧
            q.egress_link = some l ∧
            Delivery r.net a w e.descriptor old value u z (hop r v) l out ∧
            Rule r.net (includeRank v.parent.payload) a w old value (hop r v) out))

theorem Trail.choices (tr : Trail r plan swift frames)
    (cut : ∀ p, includeRank p → AtCut r plan p) : Choices r plan frames includeRank := by
  intro i v x n row start hit
  obtain ⟨point, s, e, w, input, res, incoming, atFrame, state, ran, kept, output⟩ :=
    tr.logged i v x n row start hit
  refine ⟨s, e, w, input, res, incoming, atFrame, state, ran, kept, ?_⟩
  rcases output with frame | ⟨routed, output⟩
  · exact .inl frame
  refine .inr ⟨routed, ?_⟩
  by_cases one : input.privateState.rest.queues.length = 1
  · have still : HostArm.Still r.net x := incoming.during.still
    rcases AdaptiveArm.inspect (entry := e) point
      still.image incoming.real.whole still.choosing still.sprays incoming.real.store
      (by rw [incoming.named]; exact incoming.stored) (by rw [incoming.named]; exact ran) with
      ⟨control, _⟩ | ⟨_, f, rt, st, leaf, entry, dest, active, slot, dec⟩
    · cases same (control.symm.trans routed)
    rcases dec with ⟨same, direct⟩ | ⟨left, right, p, next, old, value, write⟩
    · obtain ⟨out, forced⟩ := direct.forced point.shape
      exact ⟨f, rt, st, leaf, out, entry, dest, active, slot,
        .inl ⟨one, same, forced, fun ports => step_at (forced.route ports)⟩⟩
    · have change : Compared plan x w n v.parent.payload old value :=
        ⟨e, f, rt, st, leaf, left, right, p, next, incoming.stored, incoming.named, entry, dest, routed, write⟩
      exact (incoming.many tr.network point change (state ▸ one)).elim
  obtain ⟨q, l, read, link, f, rt, st, leaf, old, value, u, z, k, out, entry, _, delivery⟩ := output one
  obtain ⟨_, index⟩ := incoming.position tr.network point delivery.old
  have path := AdaptiveArm.simple point.placing tr.network.woven.joined delivery.path.attached delivery.path.before
  have same : hop r v = k := index.trans (Trip.index_at path.distinct delivery.path.here)
  subst k
  exact ⟨f, rt, st, leaf, out, entry, delivery.path.attached.2, delivery.atEntry, delivery.row,
    .inr ⟨one, q, l, old, value, u, z, read, link, delivery,
      tr.rule (cut _) row start hit incoming.stored incoming.named entry delivery.path.attached.2 routed delivery.rule⟩⟩

end DispatchProof.OnSpec.Adaptive
