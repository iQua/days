import Proof.Accept.AdaptiveSpec
import Proof.Spray.Witness
import Proof.Adaptive.Search

/-! # What the two validator calls check before execution -/

namespace AdaptiveProof.Initial

open Aeneas Aeneas.Std Result RustTime
open StoreProof (returned)

theorem other_empty : OtherClaim := by
  intro im plan run other
  have off : plan.adaptive = ok false := by
    unfold spray.SprayImage.adaptive
    cases mode : plan.config.mode <;> first | rfl | exact (other mode).elim
  simp [validate.adaptive.refusal, off, alloc.vec.Vec.is_empty] at run
  exact run

private theorem refuses_true {test : Result Bool} {why : Str} {rest : Result (Option Str)}
    (run : (do let b ← test; if b then ok (some why) else rest) = ok none) :
    test = ok false ∧ rest = ok none := by
  obtain ⟨b, read, next⟩ := returned run
  cases b
  · exact ⟨read, next⟩
  · simp at next

private theorem refuses_false {test : Result Bool} {why : Str} {rest : Result (Option Str)}
    (run : (do let b ← test; if b then rest else ok (some why)) = ok none) :
    test = ok true ∧ rest = ok none := by
  obtain ⟨b, read, next⟩ := returned run
  cases b
  · simp at next
  · exact ⟨read, next⟩

private theorem checked_switches {im plan} (h : Passed im plan) :
    im.has_bbr = ok false ∧ device_pfc.image_has_credit im = ok false ∧
    im.has_plb = ok false ∧ plan.switches.val.length = im.switch_states.val.length ∧
    validate.adaptive.switches_valid plan.fabric im.switch_states.deref plan.switches.deref = ok true := by
  have run := h.checked
  simp only [validate.adaptive.refusal, spray.SprayImage.adaptive, h.policy, bind_ok, ↓reduceIte] at run
  obtain ⟨plain, run⟩ := refuses_true run
  obtain ⟨bbr, run⟩ := refuses_true run
  obtain ⟨credit, run⟩ := refuses_true run
  obtain ⟨_, run⟩ := refuses_false run
  obtain ⟨_, run⟩ := refuses_false run
  split at run
  · simp at run
  · rename_i same
    refine ⟨bbr, credit, plain, ?_, (refuses_false run).1⟩
    simpa [bne_iff_ne, alloc.vec.Vec.length] using same

theorem Passed.switches {im plan} (h : Passed im plan) :
    im.has_plb = ok false ∧ plan.switches.val.length = im.switch_states.val.length ∧
    validate.adaptive.switches_valid plan.fabric im.switch_states.deref plan.switches.deref = ok true :=
  (checked_switches h).2.2

theorem Passed.no_bbr {im plan} (h : Passed im plan) : im.has_bbr = ok false :=
  (checked_switches h).1

theorem Passed.no_credit {im plan} (h : Passed im plan) : device_pfc.image_has_credit im = ok false :=
  (checked_switches h).2.1

theorem Passed.dimensions {im plan} (h : Passed im plan) : spray.fabric_shape_valid plan.fabric = ok true := by
  have run := h.basic
  simp only [validate.spray.plan, h.switches.1, h.policy, bind_ok, uncurry_apply_pair,
    Bool.false_eq_true, ↓reduceIte] at run
  obtain ⟨swift, _, run⟩ := returned run
  cases swift with
  | true =>
    obtain ⟨falcon, _, run⟩ := returned run
    cases falcon <;> simp at run
  | false =>
    obtain ⟨hpcc, _, run⟩ := returned run
    cases hpcc
    case true => simp at run
    obtain ⟨valid, _, run⟩ := returned run
    cases valid
    case false => simp at run
    obtain ⟨fits, _, run⟩ := returned run
    cases fits
    case false => simp at run
    obtain ⟨shape, check, run⟩ := returned run
    cases shape
    case false => simp at run
    exact check

theorem Passed.tree {im plan} (h : Passed im plan) (tree : plan.fabric.kind = .FatTree) :
    plan.fabric.param_a.val = 2 * plan.fabric.param_b.val * plan.fabric.param_b.val := by
  have dims := (SprayProof.fabric_shape_valid_sound _ h.dimensions).2.2.2
  rw [tree] at dims
  exact dims.2.1

end AdaptiveProof.Initial
