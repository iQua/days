import Proof.Dispatch.StartSpray

/-! # The path of a sprayed packet

A sprayed packet has a choice: a path number (`random`, `permute`) or an entropy value (`ecmp`, `feedback`). The engine stores
the choice and decodes the path from it. `spray_paths` says that each path of the run is the path that the specification gives to
the choice, `Fabric.packetLinks` for data and `Fabric.feedbackLinks` for replies, in all four modes. -/

namespace DispatchProof.OnSpec

open Aeneas Aeneas.Std Result RustTime DaysExecutor DispatchSpec EventProof FelProof FelProof.Live
open Model Completion SwitchArm Assembly Start
open HostArm (kindOf forward decodes pathsOf)
open SprayProof (decodedLinks fabricOf modeToSpec)

/-- **The path `way` is the one of the specification for the choice `value`** of the entry `f`: the links between the two hosts of
    the flow in the direction of the packet. `src` and `dst` are the switches of the two hosts. -/
def Routes (im : Image) (plan : spray.SprayImage) (f : spray.SprayFlowState) (value : U32) (data : Bool) (way : spray.DecodedPath) : Prop :=
  ∃ src dst : U32, plan.fabric.host_switch.val[f.src_slot.val]? = some src ∧ plan.fabric.host_switch.val[f.dst_slot.val]? = some dst ∧
    let fabric := fabricOf plan.fabric.kind plan.fabric.param_a.val plan.fabric.param_b.val
    (if data then fabric.packetLinks else fabric.feedbackLinks) (modeToSpec plan.config.mode) im.seed.val
      f.flow_key.val f.src_slot.val f.dst_slot.val src.val dst.val value.val = some ((decodedLinks way).map (endsOf im))

/-- The path that the engine decodes from a choice is the one of the specification. -/
theorem routed {im : Image} {plan : spray.SprayImage} (woven : Woven im plan) {f : spray.SprayFlowState} {value : U32} {way : spray.DecodedPath}
    (inside : f.src_slot.val < plan.fabric.host_switch.val.length ∧ f.dst_slot.val < plan.fabric.host_switch.val.length)
    {data : Bool} (run : leads plan im.seed f value data = ok (some way)) : Routes im plan f value data way := by
  have wired := woven.joined.wired
  have srcVal : (UScalar.cast .Usize f.src_slot).val = f.src_slot.val := SprayProof.u32_to_usize_val _
  have dstVal : (UScalar.cast .Usize f.dst_slot).val = f.dst_slot.val := SprayProof.u32_to_usize_val _
  have here : (UScalar.cast .Usize f.src_slot).val < plan.fabric.host_switch.val.length := srcVal ▸ inside.1
  have there : (UScalar.cast .Usize f.dst_slot).val < plan.fabric.host_switch.val.length := dstVal ▸ inside.2
  unfold leads at run
  simp only [lift, bind_ok, StoreProof.vindex _ _ here, StoreProof.vindex _ _ there] at run
  obtain ⟨rank, ranked, run⟩ := Completion.bound run
  obtain ⟨r, ran, spec⟩ := SprayProof.choice_to_rank_refines plan.fabric.kind plan.fabric.param_a plan.fabric.param_b plan.config.mode im.seed
    f.flow_key (plan.fabric.host_switch.val[(UScalar.cast .Usize f.src_slot).val]) (plan.fabric.host_switch.val[(UScalar.cast .Usize f.dst_slot).val])
    value wired.params_match
  obtain rfl := Completion.same (ran.symm.trans ranked)
  cases r with
  | none => simp at run
  | some rank =>
  dsimp only at run
  refine ⟨plan.fabric.host_switch.val[(UScalar.cast .Usize f.src_slot).val], plan.fabric.host_switch.val[(UScalar.cast .Usize f.dst_slot).val],
    ?_, ?_, ?_⟩
  · rw [← srcVal]; exact List.getElem?_eq_getElem here
  · rw [← dstVal]; exact List.getElem?_eq_getElem there
  cases data with
  | true =>
    obtain ⟨res, decoded, links⟩ := SprayProof.decode_path_links_refines plan.fabric _ wired (UScalar.cast .Usize f.src_slot)
      (UScalar.cast .Usize f.dst_slot) rank here there
    obtain rfl := Completion.same (decoded.symm.trans run)
    simp only [ite_true, SpraySpec.Fabric.packetLinks]
    rw [← spec]
    simp only [Option.map_some, srcVal, dstVal] at links ⊢
    exact links.symm
  | false =>
    obtain ⟨res, decoded, links⟩ := SprayProof.decode_reply_refines plan.fabric _ wired (UScalar.cast .Usize f.src_slot)
      (UScalar.cast .Usize f.dst_slot) rank here there (mode := modeToSpec plan.config.mode) (seed := im.seed.val)
      (key := f.flow_key.val) (choice := value.val) spec.symm
    obtain rfl := Completion.same (decoded.symm.trans run)
    simp only [Option.map_some, srcVal, dstVal, Bool.false_eq_true, ite_false] at links ⊢
    exact links.symm

/-- **Each path of a sprayed run is the one of the specification.** `z` is a state of the run in which the packet `d` is stored, and
    `value` is the choice that `z` holds for it. The path of a packet never changes, so this path is the one at every switch. -/
theorem spray_paths {HeapT M A Y : Type} [Ord M] {l : Launch HeapT M A Y} (spraying : Sprayable l.im) {id : event.PayloadId}
    {way : spray.DecodedPath} (is : pathsOf l.setting.values.chosen id = some way) :
    ∃ (z : Rust) (d : image.PacketDescriptor) (plan : spray.SprayImage) (f : spray.SprayFlowState) (value : U32),
      z ∈ l.x :: l.log.map Visit.shown ∧ HostArm.Still l.im z ∧ (SwitchArm.packets z id.val).map (·.descriptor) = some d ∧
      l.setting.values.identity id.val = some (factsOf d) ∧ HostArm.needsChoice d.kind = true ∧
      l.im.spray = some plan ∧ entryOf plan d.flow = some f ∧ f.routed = true ∧ drawnFor z d.id = some value ∧ Routes l.im plan f value (forward d.kind) way := by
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
  have known : l.setting.values.identity id.val = some (factsOf e.descriptor) := by
    change identified l.setting.facts l.x l.log id.val = _
    rw [← same']
    change (SwitchArm.packets z id.val).map _ = _
    rw [stored]; rfl
  refine ⟨z, e.descriptor, plan, f, v, inside, still, by rw [stored]; rfl, known, data, hasPlan, entry, isRouted, by simp [drawnFor, has, value],
    routed (spraying.woven plan hasPlan) ((spraying.woven plan hasPlan).charted.slots f (List.mem_of_getElem? entry) isRouted) run⟩

end DispatchProof.OnSpec
