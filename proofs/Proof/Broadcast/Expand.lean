import Proof.Broadcast.Path

/-! Consecutive channels concatenate in declaration order. Entry
overflow on a later channel preserves the exact earlier call trace. -/

namespace BroadcastCompiler

open Aeneas Aeneas.Std Result Protocols RustEndpoints BroadcastSpec CollectiveProof

variable {p : Profile} {key : Key} {stamp : Stamp} {S : U64}
  {E T : Type} {ops : scenario.compile.stages.Entries T E} {entries : T}
  {ent : Nat → core.result.Result Waits E}

def fromChannel (p : Profile) (k : Nat) : List CollectiveSpec.Stage :=
  (List.range' k (p.rings.length-k)).flatMap fun i => remaining p i 0

theorem fromChannel_next {k : Nat} (hk : k < p.rings.length) :
    fromChannel p k = remaining p k 0 ++ fromChannel p (k+1) := by
  unfold fromChannel
  rw [show p.rings.length-k = p.rings.length-(k+1)+1 by omega, List.range'_succ, List.flatMap_cons]

theorem order (p : Profile) : fromChannel p 0 = (edges p).map (stage p) := by
  simp only [edges,fromChannel,List.map_flatMap,path_rows,channelRows,
    Nat.sub_zero,List.range_eq_range']

theorem channels_loop (h : Setup p key stamp S) (roots : Roots ops entries p ent)
    (c : U32) (count : c.val = p.rings.length) :
    ∀ (k : U32) (flows : alloc.vec.Vec Flow), k.val ≤ p.rings.length →
      flows.val.length + (fromChannel p k.val).length ≤ Usize.max →
      ∃ out, scenario.compile.broadcast.expand_loop ops flows key stamp entries c k = ok out ∧
        Runs key S (specOf key S.val (parameters p)) stamp ent (fromChannel p k.val) flows.val (vals out) := by
  intro k flows hi room
  rw [scenario.compile.broadcast.expand_loop.eq_def]
  by_cases hk : k.val < p.rings.length
  · have live : k < c := by scalar_tac
    rw [fromChannel_next hk] at room ⊢
    rw [List.length_append] at room
    obtain ⟨res, call, run⟩ := path_refines h roots hk flows (by omega)
    cases res with
    | Err err =>
      refine ⟨.Err err, ?_, Runs.append_err run⟩
      simp [live,call,core.result.Result.Insts.CoreOpsTry.branch,residual]
    | Ok more =>
      obtain ⟨next,add,nv⟩ := next_word hk (channel_bound h.valid)
      have len := Runs.length run
      obtain ⟨out,recur,done⟩ := channels_loop h roots c count next more (by omega)
        (by rw [len,nv]; omega)
      refine ⟨out,?_,Runs.append_ok run ?_⟩
      · simp [live,call,core.result.Result.Insts.CoreOpsTry.branch,add,recur]
      · rw [nv] at done; exact done
  · have stop : ¬ k < c := by scalar_tac
    refine ⟨.Ok flows,by simp only [stop,↓reduceIte],?_⟩
    rw [show fromChannel p k.val = [] by
      simp [fromChannel,show p.rings.length - k.val = 0 by omega]]
    exact .nil _
termination_by k => p.rings.length-k.val
decreasing_by omega

theorem expand_refines (h : Setup p key stamp S) (roots : Roots ops entries p ent)
    (layout : Layout) (flows : alloc.vec.Vec Flow)
    (room : flows.val.length + (edges p).length ≤ Usize.max) :
    ∃ res, scenario.compile.stages.expand ops flows (key,layout,stamp) entries = ok res ∧
      Runs key S (specOf key S.val (parameters p)) stamp ent
        ((edges p).map (stage p)) flows.val (vals res) := by
  have hn := h.ranks
  have ht := h.total
  have pos := ranks_pos h.valid
  have nonempty := Nat.lt_of_lt_of_le (channels_pos h.valid) (limits h.valid).2.2.2.2.1
  by_cases small : key.flow_count ≤ 1#u64
  · have single : p.ranks = 1 := by scalar_tac
    refine ⟨.Ok flows,by simp only [uncurry_apply_pair,scenario.compile.stages.expand,small,↓reduceIte],?_⟩
    rw [(no_sends h.valid).mpr single]
    exact .nil _
  obtain ⟨root,lanes,plan,_,ch⟩ := h.plan
  obtain ⟨c,count,cv⟩ := channels_refines h.valid ch
  have zero : (0#u32 : U32).val = 0 := rfl
  obtain ⟨res,call,run⟩ := channels_loop h roots c cv 0#u32 flows (by simp)
    (by rwa [zero,order,List.length_map])
  have nonzero : S ≠ 0#u64 := by scalar_tac
  rw [zero,order] at run
  refine ⟨res,?_,run⟩
  simp only [scenario.compile.stages.expand,uncurry_apply_pair,small,↓reduceIte,
    total_bytes_eq key S h.bytes,bind_ok,nonzero,h.op,scenario.compile.broadcast.expand,
    plan,count,call]

end BroadcastCompiler
