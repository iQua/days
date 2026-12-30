import Proof.Dispatch.SprayPaths

/-! # The links of a choice

`Routes` says which links the specification gives to a choice, and `routed` that the shipped decoding gives the same ones. -/

namespace DispatchProof.OnSpec

open Aeneas Aeneas.Std Result RustTime DaysExecutor DispatchSpec
open Model Completion SwitchArm Start
open SprayProof (decodedLinks fabricOf modeToSpec)

/-- **The path `way` is the one of the specification for the choice `value`** of the entry `f`: the links between the two hosts of
    the flow in the direction of the packet. `src` and `dst` are the switches of the two hosts. The choice of a flow with PLB is its label. Each switch hashes
    it with the key of the direction, and a reply has the key of its own direction. -/
def Routes (im : Image) (plan : spray.SprayImage) (f : spray.SprayFlowState) (value : U32) (data : Bool) (way : spray.DecodedPath) : Prop :=
  ∃ src dst : U32, plan.fabric.host_switch.val[f.src_slot.val]? = some src ∧ plan.fabric.host_switch.val[f.dst_slot.val]? = some dst ∧
    let fabric := fabricOf plan.fabric.kind plan.fabric.param_a.val plan.fabric.param_b.val
    (match f.plb with
      | some row => if data then fabric.ecmpRouteLinks im.seed.val f.flow_key.val f.src_slot.val f.dst_slot.val src.val dst.val value.val
          else fabric.ecmpRouteLinks im.seed.val row.feedback_key.val f.dst_slot.val f.src_slot.val dst.val src.val value.val
      | none => (if data then fabric.packetLinks else fabric.feedbackLinks) (modeToSpec plan.config.mode) im.seed.val
          f.flow_key.val f.src_slot.val f.dst_slot.val src.val dst.val value.val) = some ((decodedLinks way).map (endsOf im))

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
  cases row : f.plb with
  | some label =>
    refine ⟨plan.fabric.host_switch.val[f.src_slot.val], plan.fabric.host_switch.val[f.dst_slot.val], List.getElem?_eq_getElem inside.1,
      List.getElem?_eq_getElem inside.2, ?_⟩
    rw [PlbProof.labelled_path _ _ label row, PlbProof.path_of_label_eq] at run
    simp only [row]
    cases data with
    | true =>
      obtain ⟨res, ran, links⟩ := PlbProof.route_refines plan.fabric _ wired im.seed f.flow_key f.src_slot f.dst_slot value inside.1 inside.2
      obtain rfl := Completion.same (ran.symm.trans run)
      exact links.symm
    | false =>
      obtain ⟨res, ran, links⟩ := PlbProof.route_refines plan.fabric _ wired im.seed label.feedback_key f.dst_slot f.src_slot value inside.2 inside.1
      obtain rfl := Completion.same (ran.symm.trans run)
      exact links.symm
  | none =>
  have active : plan.config.mode ≠ .Static := by
    intro mode
    simp only [spray.SprayFlowState.path, row, lift, bind_ok, StoreProof.vindex _ _ here, StoreProof.vindex _ _ there, mode, spray.choice_to_rank] at run
    cases Completion.same run
  simp only [spray.SprayFlowState.path, row, lift, bind_ok, StoreProof.vindex _ _ here, StoreProof.vindex _ _ there] at run
  obtain ⟨rank, ranked, run⟩ := Completion.bound run
  obtain ⟨r, ran, spec⟩ := SprayProof.choice_to_rank_refines plan.fabric.kind plan.fabric.param_a plan.fabric.param_b plan.config.mode im.seed
    f.flow_key (plan.fabric.host_switch.val[(UScalar.cast .Usize f.src_slot).val]) (plan.fabric.host_switch.val[(UScalar.cast .Usize f.dst_slot).val])
    value wired.params_match active
  obtain rfl := Completion.same (ran.symm.trans ranked)
  cases r with
  | none => simp at run
  | some rank =>
  have order := slots_for f data
  simp only [Bool.not_eq_true, Bool.decide_eq_false] at order
  dsimp only at run
  rw [order, bind_ok] at run
  refine ⟨plan.fabric.host_switch.val[(UScalar.cast .Usize f.src_slot).val], plan.fabric.host_switch.val[(UScalar.cast .Usize f.dst_slot).val],
    ?_, ?_, ?_⟩
  · rw [← srcVal]; exact List.getElem?_eq_getElem here
  · rw [← dstVal]; exact List.getElem?_eq_getElem there
  simp only [row]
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

end DispatchProof.OnSpec
