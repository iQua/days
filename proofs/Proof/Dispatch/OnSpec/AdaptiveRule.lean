import Proof.Dispatch.OnSpec.AdaptiveTrail

/-! # The routing part of a whole switch step

Substitute the selected port and remembered state into Switch.step,
before any admission or possible drop. The queue rule for each class
is supplied separately by SwitchStep.ports. -/

namespace DispatchProof.OnSpec.Adaptive

open Aeneas Aeneas.Std Result RustTime DaysExecutor DispatchSpec EventProof FelProof FelProof.Live
open Model Completion SwitchArm Assembly AdaptiveArm
open AdaptiveProof (Arrival asSwitch Pending Refined Changed)
open RailSpec (Node)

/-- The same output and post-decision memory for every possible result
    of admission on this port. -/
def StepAt (a : Arrival) (ports : Node → QueueSpec.Port) (out : Node) (after : AdaptiveSpec.Switch) : Prop :=
  ∀ policy open_ packet u veto,
    (a.sw ports).step (AdaptiveProof.model a.plan.fabric) a.x.image.seed.val policy open_
        (.arrival (target a) packet u veto) = do
      let q := (a.sw ports).port out
      let (q', action, _) ← QueueSpec.arrival (policy out) q packet (u out) (veto out)
      let wake := q.wake true (open_ out) packet action
      some (after.setPort out { q' with ready := q'.ready || wake }, .arrived out action wake)

theorem step_at {a : Arrival} {ports out after}
    (route : (a.sw ports).route (AdaptiveProof.model a.plan.fabric) a.x.image.seed.val (target a) =
        some (out, after)) : StepAt a ports out after := by
  intro policy open_ packet u veto
  rw [AdaptiveSpec.Switch.step, route]
  rfl

/-- Only the rank refinement, including monotonicity, needs history for
    a packet already en route at a saved cut. The routing rule, loads,
    exact two writes and queue link apply without that condition. -/
inductive Rule (im : image.SimulationImage) (included : Prop) (a : Arrival) (w : Rust)
    (old value : U32) (k : Nat) (out : Node) : Prop
  | direct (forced : Forced a out) (step : ∀ ports, StepAt a ports out (a.sw ports))
      (rank : value = old) (same : w = a.x)
  | compared {i j p next ports} (port : out = .switch p.val)
      (comparison : Comparison a i j p next ports)
      (least : ∀ m, Asked a i j m → (a.sw ports).load p.val ≤ (a.sw ports).load m.val)
      (step : StepAt a ports out (asSwitch a.node.state_slot ports next))
      (installed : Changed a w next value)
      (refinement : included → Pending a.plan.fabric a.ends a.node.state_slot old k ∧
        Refined a.plan.fabric (endsOf im) a.ends a.node.state_slot old p value k ∧
        AdaptiveProof.Chosen a (endsOf im) ports old k w)

variable {H M A Y : Type} {r : Setting H M A Y} {plan : spray.SprayImage}
    {frames : List (Frame Rows)} {swift : Bool} {i : Nat} {v : Visit H M Rust}
    {x w : Rust} {n : image.NodeDescriptor} {e : StoreSpec.Entry image.PacketDescriptor}
    {f : spray.SprayFlowState} {rt : scalar.SprayRuntime} {st : adaptive.AdaptiveState}
    {leaf old value : U32} {out : Node} {included : Prop}

theorem Trail.rule (tr : Trail r plan swift frames) (cut : included → AtCut r plan v.parent.payload)
    (row : r.log[i]? = some v) (start : StartsAt r.d r.x₀ r.log i x) (hit : Targeted r v n)
    (stored : packets x v.parent.payload.val = some e) (id : e.descriptor.id = v.parent.payload)
    (flow : Start.entryOf plan e.descriptor.flow = some f)
    (found : plan.fabric.host_switch.val[(toSlot f (HostArm.forward e.descriptor.kind)).val]? = some leaf)
    (routed : e.descriptor.kind.is_control_frame = ok false)
    (steer : Steering (arrival x n plan rt st e.descriptor f leaf) w old value out) :
    Rule r.net included (arrival x n plan rt st e.descriptor f leaf) w old value (hop r v) out := by
  cases steer with
  | direct forced route rank same => exact .direct forced (fun ports => step_at (route ports)) rank same
  | @compared left right p next ports port comp write =>
    subst out
    refine .compared rfl comp (fun _ => comp.least) (step_at comp.route) write.changed ?_
    intro eligible
    have change : Compared plan x w n v.parent.payload old value :=
      ⟨e, f, rt, st, leaf, left, right, p, next, stored, id, flow, found, routed, write⟩
    have fork := tr.logged.written tr.network row start hit stored id flow found routed write
    have origin := tr.origin i v x row start _ _ change.frame.1
    have ready := tr.pending origin (cut eligible) v row hit.kind.2 rfl _ _ fork.endpoints fork.position
    have refined := fork.refines ready
    exact ⟨ready, refined, p, next, value, write.toPoll.select comp.reads, comp.saved,
      comp.count, refined, write.changed⟩

end DispatchProof.OnSpec.Adaptive
