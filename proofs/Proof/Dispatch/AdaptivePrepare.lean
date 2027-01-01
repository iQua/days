import Proof.Dispatch.AdaptiveShift
import Proof.Dispatch.ArrivalStep

/-! # Supplying the switch decision from the accepted image -/

namespace DispatchProof.AdaptiveArm

open Aeneas Aeneas.Std Result RustTime DaysExecutor DispatchSpec EventProof FelProof.Live
open Model Completion SwitchArm SwitchReady
open HostArm (Listed pathsOf)
open scoped HostArm

structure Prepared (im : image.SimulationImage) (fits : SwitchArm.Facts → Prop) : Prop where
  placing : Start.Placing im
  switches : Slots.Exact .Switch im.nodes.val im.switch_states.val.length
  joining : Start.Joining im
  adaptive : ∀ plan, im.spray = some plan → plan.config.mode = .Adaptive →
    AdaptiveProof.Initial.Passed im plan ∧ Woven im plan ∧
    ∀ t, Given im t ∨ fits t → t.kind = .feedback → t.falcon = false

variable {im : image.SimulationImage} {n : image.NodeDescriptor} {fits : SwitchArm.Facts → Prop}
  {image : SimulationImage (family (Role H))} {course : Course} {x y : Rust} {hpcc trim : Bool}
  {fix : Fixed SwitchArm.Facts SideRecords (Option spray.DecodedPath)} {a : Raw} {R : Row Kept}
  {e : StoreSpec.Entry RustTime.image.PacketDescriptor} {before out : alloc.vec.Vec event.Event}

theorem Prepared.point (p : Prepared im fits) {plan : spray.SprayImage}
    (h : AdaptiveProof.Initial.Passed im plan) (member : n ∈ im.nodes.val)
    (switch : n.kind = .Switch) : Point im plan n := by
  refine ⟨h, p.placing, p.switches.1, member, switch, ?_⟩
  have named : n.state_slot.val ∈ Slots.named .Switch im.nodes.val :=
    List.mem_filterMap.mpr ⟨n, member, by simp [switch]⟩
  exact ⟨_, List.getElem?_eq_getElem ((p.switches.2 _).mp named)⟩

theorem required {d : RustTime.image.PacketDescriptor}
    (ordinary : ∀ t, Given im t ∨ fits t → t.kind = .feedback → t.falcon = false)
    (fitted : Given im ((factsOf d).original im) ∨ fits ((factsOf d).original im)) :
    ordinaryReply im d = false := by
  apply Bool.eq_false_iff.mpr
  intro yes
  have feedback : (factsOf d).kind = .feedback := ordinaryReply.feedback yes
  rw [SwitchArm.Facts.intact (by rw [feedback]; decide)] at fitted
  have plain : falconPacket d.kind = false := ordinary _ fitted feedback
  simp [ordinaryReply, plain] at yes

theorem prepare (p : Prepared im fits) (on : Routing.adaptive im = true)
    (nodes : im.nodes.val.map descriptor = image.nodes)
    (eq : course = Wiring.courseOf image im (pathsOf fix.chosen))
    (once : ∀ k, (course k).Nodup) (listed : Listed image fix.identity)
    (still : HostArm.Still im x) (real : Real (hostStorage fix.sent) x)
    (owner : n.id = a.target) (switch : n.kind = .Switch)
    (member : (⟨a.target.val, .switch, n.state_slot.val⟩ : NodeDescriptor) ∈ image.nodes)
    (seen : a.target.val ∈ course a.payload.val)
    (fitted : Given im ((factsOf e.descriptor).original im) ∨ fits ((factsOf e.descriptor).original im))
    (face : BeforeArrival true im fix x a n.state_slot.val R e)
    (run : Routing.arrive hpcc true trim x n a before = ok (.Ok (), y, out)) :
    ∃ w, scalar.adaptive.TransitionState.adaptive_choice x n a.payload = ok (.Ok (), w) ∧
      ArrivalChoice true im course (project fix.marks a) x w ∧
      scalar.switch.TransitionState.switch_remote_arrival hpcc true trim w n a before = ok (.Ok (), y, out) := by
  have mem : descriptor n ∈ image.nodes := by simp only [descriptor, owner, switch]; exact member
  rw [← nodes] at mem
  obtain ⟨m, raw, same'⟩ := List.mem_map.mp mem
  obtain rfl := descriptor_injective same'
  obtain ⟨plan, is, mode⟩ := Routing.adaptive_iff.mp on
  obtain ⟨h, woven, plain⟩ := p.adaptive plan is mode
  simp only [Routing.arrive, ↓reduceIte] at run
  obtain ⟨⟨outcome, w⟩, decision, run⟩ := bound run
  cases outcome with
  | Err _ => cases same run
  | Ok _ =>
    exact ⟨w, decision, shift (p.point h raw switch) woven p.joining eq once listed still real owner seen
      face (required plain fitted) decision, run⟩

end DispatchProof.AdaptiveArm
