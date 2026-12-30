import Proof.Plb.Path
import Proof.Spray.Admit

/-!
# `accept` is the admission of the specification

The specification admits Swift only. Here the caller says whether its transport has a delay target, so that Falcon can use
the same function: for Swift it says yes.
-/

namespace PlbProof

open Aeneas Aeneas.Std Result Protocols RustTime
open SprayProof (fabricOf ParamsMatch)

def refusalOf : plb.PlbRefusal → PlbSpec.Refusal
  | .InvalidConfig => .invalidConfig
  | .Transport => .notSwift
  | .Fabric => .unsupportedFabric

def answerOf : core.result.Result Unit plb.PlbRefusal → Except PlbSpec.Refusal Unit
  | .Ok _ => .ok ()
  | .Err r => .error (refusalOf r)

private theorem leaf_iff {kind : spray.SprayFabricKind} {a b : U32} (h : ParamsMatch kind a b) (s : Nat) :
    (fabricOf kind a.val b.val).isLeaf s = decide (s < a.val) := by
  cases kind with
  | FatTree =>
    obtain ⟨_, ha, _⟩ := h
    simp only [fabricOf, SpraySpec.Fabric.isLeaf, SprayProof.ft_tree_leaves, ha]
  | Rail => rfl

/-- **Admission with a fabric.** -/
theorem accept_refines (c : plb.PlbConfig) (swift : Bool) (fabric : spray.SprayFabric) (src dst : Usize) (p : PlbSpec.Pair)
    (hshape : ParamsMatch fabric.kind fabric.param_a fabric.param_b)
    (hs : src.val < fabric.host_switch.length) (hd : dst.val < fabric.host_switch.length)
    (hsrc : (fabric.host_switch.val[src.val]'hs).val = p.srcSw) (hdst : (fabric.host_switch.val[dst.val]'hd).val = p.dstSw) :
    ∃ r, plb.accept c swift (some fabric) src dst = ok r ∧
      answerOf r = PlbSpec.accept (configOf c) (if swift then .swift else .other)
        (some (fabricOf fabric.kind fabric.param_a.val fabric.param_b.val)) p := by
  obtain ⟨i, hi, vi⟩ := success (alloc.vec.Vec.index_usize_spec fabric.host_switch src hs)
  obtain ⟨j, hj, vj⟩ := success (alloc.vec.Vec.index_usize_spec fabric.host_switch dst hd)
  have vi' : i.val = p.srcSw := by rw [vi]; exact hsrc
  have vj' : j.val = p.dstSw := by rw [vj]; exact hdst
  have hs' := SprayProof.vec_not_ge_len fabric.host_switch src hs
  have hd' := SprayProof.vec_not_ge_len fabric.host_switch dst hd
  unfold plb.accept PlbSpec.accept
  rw [config_valid_refines]
  simp only [bind_ok, leaf_iff hshape]
  cases hc : (configOf c).valid with
  | false => exact ⟨_, rfl, rfl⟩
  | true =>
    cases swift with
    | false => exact ⟨_, rfl, rfl⟩
    | true =>
      simp only [↓reduceIte, hs', hd', alloc.vec.Vec.index_slice_index, hi, hj, bind_ok, Bool.not_true, Bool.false_eq_true,
        ne_eq, not_true_eq_false, UScalar.lt_equiv, vi', vj']
      by_cases h1 : p.srcSw < fabric.param_a.val
      · by_cases h2 : p.dstSw < fabric.param_a.val
        · exact ⟨.Ok (), by simp only [h1, h2, ↓reduceIte], by simp [answerOf, h1, h2]⟩
        · exact ⟨.Err .Fabric, by simp only [h1, h2, ↓reduceIte], by simp [answerOf, refusalOf, h1, h2]⟩
      · exact ⟨.Err .Fabric, by simp only [h1, ↓reduceIte], by simp [answerOf, refusalOf, h1]⟩

/-- **Admission without a fabric.** -/
theorem accept_none_refines (c : plb.PlbConfig) (swift : Bool) (src dst : Usize) (p : PlbSpec.Pair) :
    ∃ r, plb.accept c swift none src dst = ok r ∧
      answerOf r = PlbSpec.accept (configOf c) (if swift then .swift else .other) none p := by
  unfold plb.accept PlbSpec.accept
  rw [config_valid_refines]
  simp only [bind_ok]
  cases (configOf c).valid <;> cases swift <;> exact ⟨_, rfl, rfl⟩

/-- A host outside the table is refused. The specification has no such host. -/
theorem accept_outside (c : plb.PlbConfig) (fabric : spray.SprayFabric) (src dst : Usize)
    (hc : (configOf c).valid = true)
    (h : fabric.host_switch.length ≤ src.val ∨ fabric.host_switch.length ≤ dst.val) :
    plb.accept c true (some fabric) src dst = ok (.Err .Fabric) := by
  unfold plb.accept
  rw [config_valid_refines, hc]
  simp only [bind_ok, ↓reduceIte]
  split
  · rfl
  · split
    · rfl
    · scalar_tac

/-- Admission of a labelled row gives the two state premises for the next
feedback step, regardless of the policy on neighboring flows. -/
theorem labelled_row_valid (cfg : spray.SprayConfig) (fabric : spray.SprayFabric)
    (sf : spray.SprayFlowState) (row : plb.PlbFlow) (empty gbn : Bool) (first : Option U64)
    (shape : ParamsMatch fabric.kind fabric.param_a fabric.param_b)
    (labelled : sf.plb = some row)
    (accepted : validate.spray.validate_flow_spray_state cfg fabric sf empty gbn first = ok true) :
    empty = false ∧ sf.routed = ok true ∧ sf.feedback = none ∧ sf.send_ordinal = 0#u64 ∧
    (configOf row.config).valid = true ∧ (stateOf row.state).valid (configOf row.config) = true ∧
    row.state.moves.val + 1 < 2 ^ 64 := by
  rcases SprayProof.validate_flow_spray_state_sound _ _ _ _ _ _ shape accepted with
    ⟨_, plain, _⟩ | ⟨_, active⟩
  · rw [labelled] at plain
    contradiction
  cases empty
  · simp only [Bool.false_eq_true, ite_false] at active
    obtain ⟨routed, _, _, _, policy⟩ := active
    simp only [SprayProof.CheckedPolicy, labelled, config_valid_refines, state_valid_refines,
      ok.injEq, UScalar.lt_equiv] at policy
    obtain ⟨noFifo, noDraw, config, state, room⟩ := policy
    have bound := u64_lt core.num.U64.MAX
    exact ⟨rfl, routed, noFifo, noDraw, config, state, by omega⟩
  · simp [labelled] at active

end PlbProof
