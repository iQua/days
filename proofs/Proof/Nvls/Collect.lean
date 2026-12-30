import Proof.Nvls.Reduction
import Proof.Nvls.Emission
import Proof.Collective.Expand

/-! One rank-ordered pass creates every gather row. At the owning
rank the compiler writes the reduction timer in place of a self edge.
There are two checked refusals, from the entry walk and the aggregate. -/

namespace NvlsCompiler

open Aeneas Aeneas.Std Result Protocols RustEndpoints NvlsSpec CollectiveProof

structure Roots {T : Type} (ops : scenario.compile.stages.Entries T Unit) (entries : T)
    (p : Profile) (ent : Entries) : Prop where
  entry : ∀ r : U32, r.val < p.ranks → ops.entry entries r = ok (ent r.val)
  overflow : ops.overflow entries = ok ()
  room : ∀ r < p.ranks, ∀ w, ent r = .Ok w → (keysOf w.2.1).length + p.ranks < Usize.max

variable {p : Profile} {a : Rail} {key : Key} {stamp : Stamp} {S : U64} {ent : Entries}
    {j : U32} {s : Slot} {T : Type} {ops : scenario.compile.stages.Entries T Unit} {entries : T}

private abbrev go (ops : scenario.compile.stages.Entries T Unit) (flows : alloc.vec.Vec Flow)
    (key : Key) (stamp : Stamp) (j : U32) (entries : T) (s : Slot) (host : U64) (r : U32) :=
  scenario.compile.nvls.collect_loop ops flows key.issue_order key.algorithm key.flow_count
    key.sources key.sinks key.priority key.traffic key.name key.after key.shape key.chunk key.rendezvous
    stamp j entries s.channel s.head s.chunk s.duration host r

theorem residual {α : Type} :
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual α
      (core.convert.FromSame Unit) (core.result.Result.Err ()) = ok (.Err ()) := by
  simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
    core.convert.FromSame.from]

theorem collect_loop (h : Setup p a key stamp S) (roots : Roots ops entries p ent)
    (hs : At p a j.val s) (k : Nat) (r : U32) (len : r.val + k = p.ranks)
    (flows : alloc.vec.Vec Flow) (room : flows.val.length + k ≤ Usize.max) :
    ∃ out, go ops flows key stamp j entries s key.sources.val[p.head j.val]! r = ok out ∧
      Emits p a key S stamp ent ((List.range' r.val k).map (p.gather j.val)) flows.val (vals out) := by
  have size := h.size
  induction k generalizing r flows with
  | zero =>
    have stop : ¬ r < stamp.group_size := by scalar_tac
    rw [go,scenario.compile.nvls.collect_loop.eq_def,ite_eq_right stop]
    exact ⟨.Ok flows,rfl,.nil⟩
  | succ k ih =>
    have hr : r.val < p.ranks := by omega
    have live : r < stamp.group_size := by scalar_tac
    obtain ⟨next,add,nv⟩ := next_word hr (rank_bound h.valid)
    rw [go,scenario.compile.nvls.collect_loop.eq_def,ite_eq_left live,roots.entry r hr,
      List.range'_succ,List.map_cons]
    cases entry : ent r.val with
    | Err u =>
      cases u
      refine ⟨.Err (),by simp [core.result.Result.Insts.CoreOpsTry.branch,residual],.refuse ?_⟩
      left
      rw [gather_source]
      exact ⟨by unfold Profile.gather; split <;> rfl,entry⟩
    | Ok w =>
      simp only [core.result.Result.Insts.CoreOpsTry.branch,bind_ok]
      by_cases same : r.val = p.head j.val
      · have eq := UScalar.eq_of_val_eq (same.trans hs.head.symm)
        rw [ite_eq_left eq,Profile.gather,ite_eq_left same]
        rw [same] at entry
        obtain ⟨ans,call,ok⟩ := reduction_refines h hs entry (roots.room _
          (head_lt h.valid j.val) w entry)
        cases ans with
        | none =>
          exact ⟨.Err (),by simp only [call,bind_ok,roots.overflow],.refuse (.inr ⟨rfl,w,entry,ok⟩)⟩
        | some f =>
          obtain ⟨more,push,value⟩ := push_spec flows f (by omega)
          obtain ⟨out,run,rest⟩ := ih next (by omega) more
            (by rw [value,List.length_append,List.length_singleton];omega)
          rw [nv,value] at rest
          exact ⟨out,by simp only [call,bind_ok,push,add];exact run,.push ok rest⟩
      · have ne : r ≠ s.head := by rw [ne_eq,UScalar.eq_equiv,hs.head]; exact same
        rw [ite_eq_right ne,Profile.gather,ite_eq_right same]
        obtain ⟨pos,read,props⟩ := gather_refines hs r
        rw [Profile.gather,ite_eq_right same] at props
        obtain ⟨f,call,ok⟩ := encode_wire (e := .send j.val r.val) (ent := ent) (w := w)
          h rfl props hr hs entry
        obtain ⟨more,push,value⟩ := push_spec flows f (by omega)
        obtain ⟨out,run,rest⟩ := ih next (by omega) more
          (by rw [value,List.length_append,List.length_singleton];omega)
        rw [nv,value] at rest
        refine ⟨out,?_,.push ok rest⟩
        change scenario.compile.stages.stage key stamp pos key.sources.val[p.head j.val]!
          s.chunk w = _ at call
        simp only [read,bind_ok,call,push,add]
        exact run

theorem collect (h : Setup p a key stamp S) (roots : Roots ops entries p ent)
    (hj : j.val < p.stripes) (flows : alloc.vec.Vec Flow)
    (room : flows.val.length + (p.up j.val).length ≤ Usize.max) :
    ∃ out, scenario.compile.nvls.collect ops flows key stamp j entries = ok out ∧
      Emits p a key S stamp ent (p.up j.val) flows.val (vals out) := by
  obtain ⟨t,plan,pl⟩ := h.plan
  obtain ⟨s,read,hs⟩ := pl.read j hj
  have get := source_read h hs.head (head_lt h.valid j.val)
  simp only [Profile.up,List.length_map,List.length_range] at room
  obtain ⟨out,call,run⟩ := collect_loop h roots hs p.ranks 0#u32 (Nat.zero_add _) flows room
  refine ⟨out,by simp only [scenario.compile.nvls.collect,plan,bind_ok,lift,read,get];exact call,?_⟩
  rw [Profile.up,List.range_eq_range']
  exact run

end NvlsCompiler
