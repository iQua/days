import Proof.Nvls.Collect
import Proof.Nvls.Distribute

/-! The two compiler passes traverse the same stripe table. The second
pass can only run after every reduction and input row has been emitted.
Both passes extend the existing flow prefix without modifying it. -/

namespace NvlsCompiler

open Aeneas Aeneas.Std Result Protocols RustEndpoints NvlsSpec CollectiveProof

variable {p : Profile} {a : Rail} {key : Key} {stamp : Stamp} {S : U64} {ent : Entries}
    {t : Table} {T : Type} {ops : scenario.compile.stages.Entries T Unit} {entries : T}

theorem return_pass (h : Setup p a key stamp S) (ent : Entries) (pl : Placed p a t)
    (k : Nat) (j : U32) (len : j.val + k = p.stripes)
    (flows : alloc.vec.Vec Flow)
    (room : flows.val.length + ((List.range' j.val k).flatMap p.returns).length ≤ Usize.max) :
    ∃ out, scenario.compile.nvls.expand_loop0_loop0 flows key stamp t.stripes t.slots j = ok out ∧
      Emits p a key S stamp ent ((List.range' j.val k).flatMap p.returns) flows.val (.Ok out.val) := by
  have size := pl.stripes
  have small : p.stripes < 2^32 := (stripes_bound h.valid).trans (by decide)
  induction k generalizing j flows with
  | zero =>
    have stop : ¬ j < t.stripes := by scalar_tac
    rw [scenario.compile.nvls.expand_loop0_loop0.eq_def,ite_eq_right stop]
    exact ⟨flows,rfl,.nil⟩
  | succ k ih =>
    have hj : j.val < p.stripes := by omega
    have live : j < t.stripes := by scalar_tac
    obtain ⟨next,add,nv⟩ := next_word hj small
    rw [List.range'_succ,List.flatMap_cons] at room ⊢
    rw [List.length_append] at room
    obtain ⟨s,read,hs⟩ := pl.read j hj
    obtain ⟨more,row,first⟩ := distribute h ent hs flows (by omega)
    obtain ⟨out,call,rest⟩ := ih next (by omega) more (by rw [nv,first.length];omega)
    rw [nv] at rest
    refine ⟨out,?_,first.append_ok rest⟩
    rw [scenario.compile.nvls.expand_loop0_loop0.eq_def,ite_eq_left live]
    simp only [lift,bind_ok,read,row,add,call]

theorem gather_pass (h : Setup p a key stamp S) (roots : Roots ops entries p ent)
    (pl : Placed p a t) (k : Nat) (j : U32) (len : j.val + k = p.stripes)
    (flows : alloc.vec.Vec Flow)
    (room : flows.val.length + (((List.range' j.val k).flatMap p.up) ++
      (List.range p.stripes).flatMap p.returns).length ≤ Usize.max) :
    ∃ out, scenario.compile.nvls.expand_loop0 ops flows key stamp entries t j = ok out ∧
      Emits p a key S stamp ent (((List.range' j.val k).flatMap p.up) ++
        (List.range p.stripes).flatMap p.returns) flows.val (vals out) := by
  have size := pl.stripes
  have small : p.stripes < 2^32 := (stripes_bound h.valid).trans (by decide)
  induction k generalizing j flows with
  | zero =>
    have stop : ¬ j < t.stripes := by scalar_tac
    rw [scenario.compile.nvls.expand_loop0.eq_def,ite_eq_right stop]
    simp only [List.range'_zero,List.flatMap_nil,List.nil_append,List.range_eq_range'] at room ⊢
    obtain ⟨out,call,run⟩ := return_pass h ent pl p.stripes 0#u32 (Nat.zero_add _) flows room
    exact ⟨.Ok out,by rw [call,bind_ok],run⟩
  | succ k ih =>
    have hj : j.val < p.stripes := by omega
    have live : j < t.stripes := by scalar_tac
    obtain ⟨next,add,nv⟩ := next_word hj small
    rw [List.range'_succ,List.flatMap_cons,List.append_assoc] at room ⊢
    rw [List.length_append] at room
    obtain ⟨more,row,first⟩ := collect h roots hj flows (by omega)
    rw [scenario.compile.nvls.expand_loop0.eq_def,ite_eq_left live,row,bind_ok]
    cases more with
    | Err u =>
      cases u
      exact ⟨.Err (),by simp [core.result.Result.Insts.CoreOpsTry.branch,residual],
        Emits.append_err first⟩
    | Ok more =>
      change Emits _ _ _ _ _ _ _ _ (.Ok more.val) at first
      obtain ⟨out,call,rest⟩ := ih next (by omega) more (by rw [nv,first.length];omega)
      rw [nv] at rest
      exact ⟨out,by simp only [core.result.Result.Insts.CoreOpsTry.branch,bind_ok,add,call],
        first.append_ok rest⟩

theorem expand_refines (h : Setup p a key stamp S) (roots : Roots ops entries p ent)
    (layout : Layout) (flows : alloc.vec.Vec Flow)
    (room : flows.val.length + p.actions.length ≤ Usize.max) :
    ∃ out, scenario.compile.stages.expand ops flows (key,layout,stamp) entries = ok out ∧
      Emits p a key S stamp ent p.actions flows.val (vals out) := by
  have ranks := h.ranks
  have bytes := h.total
  have two := ranks_two h.valid
  have pos := total_pos h.valid
  have large : ¬ key.flow_count ≤ 1#u64 := by scalar_tac
  have nonzero : S ≠ 0#u64 := by scalar_tac
  obtain ⟨t,plan,pl⟩ := h.plan
  have order : p.actions = (List.range' (0#u32 : U32).val p.stripes).flatMap p.up ++
      (List.range p.stripes).flatMap p.returns := by
    change (List.range p.stripes).flatMap p.up ++ _ = _
    conv => lhs; lhs; rw [List.range_eq_range']
    rfl
  rw [order] at room ⊢
  obtain ⟨out,call,run⟩ := gather_pass h roots pl p.stripes 0#u32 (Nat.zero_add _) flows room
  refine ⟨out,?_,run⟩
  simp only [scenario.compile.stages.expand,uncurry_apply_pair,large,↓reduceIte,
    total_bytes_eq key S h.bytes,bind_ok,nonzero,h.op,scenario.compile.nvls.expand,plan,call]

end NvlsCompiler
