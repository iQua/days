import Proof.Dispatch.AdaptiveCourse
import Proof.Dispatch.AdaptiveFrame
import Proof.Dispatch.ArrivalPorts

/-! # The arrival refines only the uncommitted part of the route -/

namespace DispatchProof.AdaptiveArm

open Aeneas Aeneas.Std Result RustTime DaysExecutor DispatchSpec EventProof FelProof.Live
open Model Completion SwitchArm SwitchReady
open HostArm (Listed pathsOf decodes)
open StoreProof (storeMap)
open scoped HostArm

variable {im : image.SimulationImage} {plan : spray.SprayImage} {n : image.NodeDescriptor}
  {image : SimulationImage (family (Role HostArm.Kept))} {course : Course} {x w : Rust}
  {fix : Fixed SwitchArm.Facts SideRecords (Option spray.DecodedPath)} {a : Raw} {R : Row Kept}
  {e : StoreSpec.Entry RustTime.image.PacketDescriptor}

theorem chosen_active {old : Option spray.DecodedPath}
    (stored : packets x e.descriptor.id.val = some e)
    (sprayed : HostArm.sprays x.image e.descriptor = true)
    (required : ordinaryReply x.image e.descriptor = false)
    (chose : chosenPath true x e.descriptor.id.val = some old) :
    ∃ path, old = some path ∧ decodes true x e.descriptor = ok (some path) := by
  simp only [chosenPath, stored, Option.bind_some] at chose
  split at chose
  · rename_i path ran
    cases chose
    exact ⟨_, rfl, Result.match.isOk.mp ran⟩
  · simp [sprayed, required] at chose
  · cases chose

theorem shift (point : Point im plan n) (woven : Woven im plan) (joining : Start.Joining im)
    (eq : course = Wiring.courseOf image im (pathsOf fix.chosen))
    (once : ∀ p, (course p).Nodup) (listed : Listed image fix.identity)
    (still : HostArm.Still im x) (real : Real (hostStorage fix.sent) x)
    (owner : n.id = a.target) (seen : a.target.val ∈ course a.payload.val)
    (face : BeforeArrival true im fix x a n.state_slot.val R e)
    (required : ordinaryReply im e.descriptor = false)
    (run : scalar.adaptive.TransitionState.adaptive_choice x n a.payload = ok (.Ok (), w)) :
    ArrivalChoice true im course (project fix.marks a) x w := by
  have net := still.image
  subst im
  have stored : packets x e.descriptor.id.val = some e := face.id.symm ▸ face.stored
  rw [← face.id] at run
  rcases decision point rfl real.whole still.choosing still.sprays real.store stored run with
    rfl | ⟨f, rt, st, leaf, flow, last, i, j, p, next, r, r', step⟩
  · exact .unchanged still.choosing
  apply frame still.choosing point.checked.present real.store step
  intro rt' net' packets' after sprayer rank' old chose
  have stored' : packets w e.descriptor.id.val = some e := by
    unfold packets
    rw [packets']
    exact stored
  by_cases active : HostArm.sprays x.image e.descriptor = true
  · obtain ⟨need, plan', f', is, at', routed⟩ := Start.sprays_iff.mp active
    cases point.checked.present.symm.trans is
    cases flow.symm.trans at'
    have mem : f ∈ plan.flows.val := List.mem_of_getElem? flow
    obtain ⟨path, rfl, decoded⟩ := chosen_active stored active required chose
    have rank : choiceAt rt e.descriptor.id = some r := by
      unfold choiceAt
      have maps : storeMap choiceOf rt.packets e.descriptor.id.val = some ⟨e.descriptor.id, r⟩ := step.ranks.2
      rw [maps]
    have oldrun := decoded
    rw [Start.decodes_choice still.choosing point.checked.present (runtime := rt) step.runtime need flow routed,
      rank] at oldrun
    have oldlinks := (leads_iff point.checked woven mem routed).mp oldrun
    have ha := attached woven.charted mem routed (d := e.descriptor) last
    have lane : (factsOf e.descriptor).travels := HostArm.choice_lane need
    have served : (image.packetIdentity e.descriptor.id.val).kind.deliveryLane = some .service := by
      rw [face.id, listed.packet face.known]
      simp only [SwitchArm.Facts.original_kind]
      split
      · rfl
      · exact lane
    have agree := face.incoming lane _ decoded
    rw [← owner] at agree seen
    rw [← face.id] at seen
    obtain ⟨z, t, route, full, member⟩ := point.on_course joining eq served seen agree
    obtain ⟨y, hop, l, newlinks, _, _, _, left, right, common, positive, here⟩ :=
      point.revise woven.joined ha oldlinks member step.many step.picked.1 step.refined
    have fresh : decodes true w e.descriptor = ok (some y) := by
      rw [Start.decodes_choice after (net' ▸ point.checked.present) sprayer need flow routed, rank']
      exact (leads_iff point.checked woven mem routed).mpr newlinks
    simp only [chosenPath, stored', Option.bind_some, fresh, Result.match.ok]
    rw [route, owner] at agree
    rw [owner] at here
    rw [face.id] at full ⊢
    exact Trip.update (Routing.adaptive_iff.mpr ⟨_, point.checked.present, point.checked.policy⟩)
      (by change kind a.kind = _; rw [face.kind]; rfl) left right common positive here agree full (once _)
  · have plain := Bool.eq_false_iff.mpr active
    have before := HostArm.decoded_plain (x := x) (packet := e.descriptor) (SPRAY := true) (by simp [plain])
    have later := HostArm.decoded_plain (x := w) (packet := e.descriptor) (SPRAY := true) (by simp [net', plain])
    left
    simp only [chosenPath, stored, stored', Option.bind_some, before, later, net'] at chose ⊢
    exact chose

end DispatchProof.AdaptiveArm
