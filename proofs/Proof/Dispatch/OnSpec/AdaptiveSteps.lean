import Proof.Dispatch.OnSpec.AdaptiveSpec
import Proof.Adaptive.Choice

/-! # Zero at the source, choice at the switch, then ordinary admission -/

namespace DispatchProof.OnSpec.Adaptive

open Aeneas Aeneas.Std Result RustTime AdaptiveProof

theorem before_admission : BeforeClaim := by
  intro a ep ports rank hop hpcc trim parent children out h payload
  obtain ⟨y, _, run, selected⟩ := adaptive_choice_refines h
  refine ⟨y, selected, ?_⟩
  have same : { a.x with stage_probe := a.x.stage_probe } = a.x := rfl
  simp only [scalar.TransitionState.dispatch_selected, stage_index.StageScanProbe.note_dispatch,
    bind_ok, ↓reduceIte, same, payload, run, uncurry_apply_pair, core.result.Result.Insts.CoreOpsTry.branch]

theorem reply_zero : ReplyClaim := by
  intro x plan id present active
  simp only [scalar.host.TransitionState.echoed_choice, ↓reduceIte, present, spray.SprayImage.adaptive,
    active, bind_ok]

theorem injection_zero : InjectionClaim := by
  intro x plan runtime flow sf cache write id now present active live inv room fresh row plain routed
    params src dst
  have left : (UScalar.cast .Usize sf.src_slot).val < plan.fabric.host_switch.val.length := by
    rw [SprayProof.u32_to_usize_val]; exact src
  have right : (UScalar.cast .Usize sf.dst_slot).val < plan.fabric.host_switch.val.length := by
    rw [SprayProof.u32_to_usize_val]; exact dst
  have readSrc := StoreProof.vindex plan.fabric.host_switch _ left
  have readDst := StoreProof.vindex plan.fabric.host_switch _ right
  obtain ⟨_, count, _⟩ := SprayProof.candidate_count_refines _ _ _
    plan.fabric.host_switch.val[(UScalar.cast .Usize sf.src_slot).val]
    plan.fabric.host_switch.val[(UScalar.cast .Usize sf.dst_slot).val] params
  obtain ⟨packets, insert, valid, effect, _⟩ := StoreProof.store_insert rankInst rankCopy entryId
    rank_reads _ inv { payload := id, value := 0#u32 } (fun _ => room)
  refine ⟨packets, valid, effect, ?_⟩
  simp only [scalar.TransitionState.spray_commit_injection, present, live,
    StoreProof.store_get rankInst rankCopy entryId rank_reads _ inv, fresh, bind_ok,
    core.option.Option.is_some, Option.isSome_none, Bool.false_eq_true, ↓reduceIte, row, uncurry_apply_pair,
    (SprayProof.routed_iff _).mpr routed, plain, lift, readSrc, readDst, count, active,
    core.option.Option.ok_or, core.result.Result.Insts.CoreOpsTry.branch, insert]
  rw [← plain]

end DispatchProof.OnSpec.Adaptive
