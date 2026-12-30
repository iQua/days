import Proof.Dispatch.StartSpray
import Proof.Dispatch.OnSpec.SprayRoutes

/-! # The path of a sprayed packet

A sprayed packet has a choice: a path number (`random`, `permute`), an entropy value (`ecmp`, `feedback`) or the label of its flow (PLB). The engine stores
the choice and decodes the path from it. `spray_paths` says that each path of the run is the path that the specification gives to
the choice, `Fabric.packetLinks` for data and `Fabric.feedbackLinks` for replies in the four modes of spraying, and
`Fabric.ecmpRouteLinks` with the key of the direction for a label. -/

namespace DispatchProof.OnSpec

open Aeneas Aeneas.Std Result RustTime DaysExecutor DispatchSpec EventProof FelProof FelProof.Live
open Model Completion SwitchArm Assembly Start
open HostArm (kindOf forward decodes pathsOf)
open SprayProof (decodedLinks fabricOf modeToSpec)

/-- **Each path of a sprayed run is the one of the specification.** `z` is a state of the run in which the packet `d` is stored, and
    `value` is the choice that `z` holds for it. A cut header still has the identity of its original data packet.
    For a whole packet `Facts.intact` gives the stored descriptor's facts directly. -/
theorem spray_paths {HeapT M A Y : Type} [Ord M] {l : Launch HeapT M A Y} (spraying : Sprayable l.im) {id : event.PayloadId}
    {way : spray.DecodedPath} (is : pathsOf l.setting.values.chosen id = some way) :
    ∃ (z : Rust) (d : image.PacketDescriptor) (plan : spray.SprayImage) (f : spray.SprayFlowState) (value : U32),
      z ∈ l.x :: l.log.map Visit.shown ∧ HostArm.Still l.im z ∧ (SwitchArm.packets z id.val).map (·.descriptor) = some d ∧
      l.setting.values.identity id.val = some ((factsOf d).original l.im) ∧ HostArm.needsChoice d.kind = true ∧
      l.im.spray = some plan ∧ entryOf plan d.flow = some f ∧ usesPaths f = true ∧ drawnFor z d.id = some value ∧ Routes l.im plan f value (forward d.kind) way := by
  unfold pathsOf at is
  have at' := Option.join_eq_some_iff.mp is
  obtain ⟨z, inside, read⟩ := List.exists_of_findSome?_eq_some
    (show (l.x :: l.log.map Visit.shown).findSome? (fixedChoice l.setting.facts l.x l.log · id.val) = some (some way) from at')
  obtain ⟨⟨still, same'⟩, chosen⟩ := fixedChoice_iff.mp read
  have still : HostArm.Still l.im z := still
  obtain ⟨e, stored, chosen⟩ := Option.bind_eq_some_iff.mp (show chosenPath l.SPRAY z id.val = some (some way) from chosen)
  have run : decodes l.SPRAY z e.descriptor = ok (some way) := by
    split at chosen
    · rename_i path ran; cases chosen
      exact Result.match.isOk.mp ran
    · split at chosen <;> cases chosen
    · cases chosen
  have on := HostArm.decoded_sprays run
  rw [Bool.and_eq_true, still.image] at on
  obtain ⟨on, sprayed⟩ := on
  obtain ⟨data, plan, f, hasPlan, entry, isRouted⟩ := sprays_iff.mp sprayed
  obtain ⟨runtime, has⟩ := Option.isSome_iff_exists.mp (still.sprays.trans (by rw [hasPlan]; rfl))
  rw [on, decodes_choice still.choosing (by rw [still.image]; exact hasPlan) has data entry isRouted] at run
  cases value : choiceAt runtime e.descriptor.id with
  | none => rw [value] at run; simp at run
  | some v =>
  rw [value, still.image] at run
  have known : l.setting.values.identity id.val = some ((factsOf e.descriptor).original l.im) := by
    change identified l.setting.facts l.x l.log id.val = _
    rw [← same']
    change (SwitchArm.packets z id.val).map _ = _
    rw [stored]; rfl
  refine ⟨z, e.descriptor, plan, f, v, inside, still, by rw [stored]; rfl, known, data, hasPlan, entry, isRouted, by simp [drawnFor, has, value],
    routed (spraying.woven plan hasPlan) ((spraying.woven plan hasPlan).charted.slots f (List.mem_of_getElem? entry) isRouted) run⟩

end DispatchProof.OnSpec
