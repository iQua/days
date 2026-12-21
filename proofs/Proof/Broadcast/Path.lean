import Proof.Broadcast.Waits

/-! Filter one source-rank interval by the terminal test. At each
nonterminal rank the compiler emits exactly one row or propagates
the refusal returned by the root's dependency walk. -/

namespace BroadcastCompiler

open Aeneas Aeneas.Std Result Protocols RustEndpoints BroadcastSpec CollectiveProof

variable {p : Profile} {key : Key} {stamp : Stamp} {S : U64} {k : U32}
  {E T : Type} {ops : scenario.compile.stages.Entries T E} {entries : T}
  {ent : Nat → core.result.Result Waits E}

def remaining (p : Profile) (k r : Nat) : List CollectiveSpec.Stage :=
  ((List.range' r (p.ranks-r)).filterMap (sent p k)).map (stage p)

theorem remaining_next {k r : Nat} (hr : r < p.ranks) :
    remaining p k r =
      match sent p k r with
      | none => remaining p k (r+1)
      | some e => stage p e :: remaining p k (r+1) := by
  unfold remaining
  rw [show p.ranks-r = p.ranks-(r+1)+1 by omega, List.range'_succ,List.filterMap_cons]
  cases sent p k r <;> rfl

theorem residual {α : Type} (e : E) :
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual α
      (core.convert.FromSame E) (core.result.Result.Err e) = ok (.Err e) := by
  simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
    core.convert.FromSame.from]

theorem path_rows (p : Profile) (k : Nat) :
    remaining p k 0 = (channelRows p k).map (stage p) := by
  simp only [remaining,channelRows,Nat.sub_zero,List.range_eq_range']

theorem path_loop (h : Setup p key stamp S) (roots : Roots ops entries p ent)
    {root : U32} {lanes : Slice Channel} {off b : U64}
    (rt : root.val = p.root) (ch : Channels p lanes) (hk : k.val < p.rings.length)
    (chunk : (off.val,b.val) = stripe p.total p.rings.length k.val) :
    ∀ (r : U32) (flows : alloc.vec.Vec Flow), r.val ≤ p.ranks →
      flows.val.length + (remaining p k.val r.val).length ≤ Usize.max →
      ∃ out, scenario.compile.broadcast.path_loop ops flows key stamp entries k root lanes
          (off,b) r = ok out ∧
        Runs key S (specOf key S.val (parameters p)) stamp ent
          (remaining p k.val r.val) flows.val (vals out) := by
  intro r flows hi room
  have size := h.size
  rw [scenario.compile.broadcast.path_loop.eq_def]
  by_cases hr : r.val < p.ranks
  · have live : r < stamp.group_size := by scalar_tac
    obtain ⟨peer,prev,d,hop,pv,qv,dv⟩ := hop_refines h.valid ch size rt hk hr
    obtain ⟨next,add,nv⟩ := next_word hr (rank_bound h.valid)
    rw [remaining_next hr] at room ⊢
    simp only [live,↓reduceIte,hop,bind_ok,uncurry_apply_pair,forwards_refines,pv,rt,decide_eq_true_eq]
    by_cases send : successor (p.ring k.val) p.ranks r.val = p.root
    · have skip : sent p k.val r.val = none := by simp [sent,send]
      simp only [skip] at room ⊢
      obtain ⟨out,call,run⟩ := path_loop h roots rt ch hk chunk next flows (by omega)
        (by rwa [nv])
      rw [nv] at run
      exact ⟨out,by simp [send,add,call],run⟩
    let e : Edge := ⟨k.val,r.val,d.val + 1⟩
    have step : sent p k.val r.val = some e := by simp [sent,send,e,dv]
    have he := sent_mem hk hr step
    simp only [step,List.length_cons] at room ⊢
    have hb : b.val = (e.chunk p).2 := congrArg Prod.snd chunk
    have ho : off.val = (e.chunk p).1 := congrArg Prod.fst chunk
    obtain ⟨j,inc,jv⟩ := next_word (x := d)
      (by rw [dv]; exact distance_lt _ _ hr) (rank_bound h.valid)
    let finish : Waits → Result (core.result.Result (alloc.vec.Vec Flow) E) := fun w => do
      let i ← d + 1#u32
      let pos ← scenario.compile.broadcast.position k r i
      let t ← lift (UScalar.cast .Usize peer)
      let target ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice U64) key.sources t
      let f ← scenario.compile.stages.stage key stamp pos target (off,b) w
      let more ← alloc.vec.Vec.push flows f
      let r1 ← r + 1#u32
      scenario.compile.broadcast.path_loop ops more key stamp entries k root lanes (off,b) r1
    have go (w : Waits) (hw : WaitsAre stamp ent (stage p e) w) :
        ∃ out, finish w = ok out ∧ Runs key S (specOf key S.val (parameters p)) stamp ent
          (stage p e :: remaining p k.val (r.val+1)) flows.val (vals out) := by
      obtain ⟨pos,target,f,more,hp,idx,hf,push,val,enc⟩ :=
        emit h he (k := k) (r := r) (j := j) rfl rfl jv pv ho hb w (flows := flows) (by omega)
      obtain ⟨out,call,run⟩ := path_loop h roots rt ch hk chunk next more (by omega)
        (by rw [nv,val,List.length_append]; simp only [List.length_singleton]; omega)
      rw [nv,val] at run
      exact ⟨out,by simp only [finish,inc,hp,lift,idx,hf,push,add,call,bind_ok],
        .push _ _ _ w f _ hw enc run⟩
    rw [ite_eq_left send]
    by_cases start : r = root
    · have input : (stage p e).waits = .entry := by
        simp [stage,Edge.wait,received,e,start,rt]
      have read := roots r hr
      cases answer : ent r.val with
      | Err err =>
        refine ⟨.Err err,?_,.refuse _ _ _ err input answer⟩
        rw [ite_eq_left start,read,answer]
        simp [core.result.Result.Insts.CoreOpsTry.branch,residual]
      | Ok w =>
        obtain ⟨out,call,run⟩ := go w (by rw [WaitsAre,input]; exact answer)
        refine ⟨out,?_,run⟩
        rw [ite_eq_left start,read,answer]
        simp only [core.result.Result.Insts.CoreOpsTry.branch,bind_ok]
        exact call
    · have later : e.rank ≠ p.root := by
        change r.val ≠ p.root
        rw [← rt,ne_eq,← UScalar.eq_equiv]
        exact start
      obtain ⟨x,read,hw⟩ := relay (ent := ent) stamp (k := k) (prev := prev) (dist := d)
        rfl later qv dv hb
      obtain ⟨out,call,run⟩ := go _ hw
      refine ⟨out,?_,run⟩
      rw [ite_eq_right start,read]
      simp only [bind_ok]
      exact call
  · have stop : ¬ r < stamp.group_size := by scalar_tac
    refine ⟨.Ok flows,by simp only [stop,↓reduceIte],?_⟩
    rw [show remaining p k.val r.val = [] by
      simp [remaining,show p.ranks-r.val = 0 by omega]]
    exact .nil _
termination_by r => p.ranks-r.val
decreasing_by all_goals omega

theorem path_refines (h : Setup p key stamp S) (roots : Roots ops entries p ent)
    (hk : k.val < p.rings.length) (flows : alloc.vec.Vec Flow)
    (room : flows.val.length + (remaining p k.val 0).length ≤ Usize.max) :
    ∃ out, scenario.compile.broadcast.path ops flows key stamp entries k = ok out ∧
      Runs key S (specOf key S.val (parameters p)) stamp ent
        (remaining p k.val 0) flows.val (vals out) := by
  obtain ⟨root,lanes,plan,rt,ch⟩ := h.plan
  obtain ⟨c,count,cv⟩ := channels_refines h.valid ch
  obtain ⟨off,b,bounds,chunk⟩ := stripe_refines S c k (by rwa [cv])
  rw [cv,h.total] at chunk
  obtain ⟨out,call,run⟩ := path_loop h roots rt ch hk chunk 0#u32 flows (by simp) room
  exact ⟨out,by simp only [scenario.compile.broadcast.path,plan,total_bytes_eq key S h.bytes,
    count,lift,bounds,call,bind_ok,uncurry_apply_pair],run⟩

end BroadcastCompiler
