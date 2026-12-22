import Proof.Nvls.Expand
import Proof.Nvls.Keys
import Proof.Nvls.Declaration
import Proof.Trees.Conformance

/-! Reserve the exact number of actions, then discharge the abstract
entry operations against the actual rank table and the plan. The bound
on the table includes the appended stripe receipts at every head. -/

namespace NvlsCompiler

open Aeneas Aeneas.Std Result Protocols RustEndpoints NvlsSpec CollectiveProof
open DependencySpec (Group Plan Follows EntryWaits)
open TreeProof (CompactEntry compact_roots outcome)

variable {p : Profile} {a : Rail} {key : Key} {S : U64} {stamp : Stamp}
    {G : Type} {GI : scenario.compile.entries.Groups G} {groups : G}
    {P : Plan} {ord : String → U64} {depth : String → Nat}
    {q : Group} {C : CollectiveSpec.Collective} {layout : Layout}
    {ent : Entries} {e : Action}

theorem count_refines (h : Setup p a key stamp S) (layout : Layout) :
    ∃ count, scenario.compile.stages.collective_stage_count key layout = ok count ∧
      count.val = p.actions.length ∧ count.val < 2^32 := by
  have hn := h.ranks
  have ht := h.total
  have nr := ranks_two h.valid
  have hi := rank_bound h.valid
  have bytes := total_pos h.valid
  have bound := actions_bound h.valid
  have large : ¬ key.flow_count ≤ 1#u64 := by scalar_tac
  have nz : S ≠ 0#u64 := by scalar_tac
  obtain ⟨t,plan,pl⟩ := h.plan
  obtain ⟨twice,mul,v⟩ := success (U64.mul_spec (x := 2#u64) (y := key.flow_count)
    (by scalar_tac))
  obtain ⟨width,sub,w,_⟩ := success (U64.sub_spec (x := twice) (y := 1#u64)
    (by scalar_tac))
  have eq : (UScalar.cast .U64 t.stripes).val * width.val = p.actions.length := by
    rw [NvlsProof.widen,pl.stripes,w,v,hn,actions_length h.valid]; rfl
  obtain ⟨count,read,cv⟩ := success (U64.mul_spec (x := UScalar.cast .U64 t.stripes) (y := width)
    (by rw [eq,U64.max_eq];omega))
  rw [eq] at cv
  refine ⟨count,?_,cv,cv ▸ bound⟩
  simp only [scenario.compile.stages.collective_stage_count,total_bytes_eq key S h.bytes,large,
    nz,bind_ok,↓reduceIte,h.op,scenario.compile.nvls.count,plan,lift,mul,sub,read]

theorem rooted (hG : GroupsOk GI groups P ord) (hP : PlanOk P depth) (hq : Follows P q)
    (hnd : q.hosts.Nodup) (hk : q.kind = .collective C) (hco : CollOk q C key layout S)
    {o d i : U64} (hL : GI.collective groups o = ok (key, layout))
    {R : scenario.compile.entries.AfterRanks}
    (hR : scenario.compile.entries.ranks GI groups key.after (alloc.vec.Vec.deref key.sources) = ok R)
    (h : Setup p a key (stampOf key o d i) S)
    (room : ∀ r < C.n, (entryModel P depth q q.hosts[r]!).1.length + 2^31 < Usize.max ∧
      (entryModel P depth q q.hosts[r]!).2.length + 2^31 < Usize.max)
    (flows : Flows) (cap : flows.val.length + p.actions.length ≤ Usize.max) :
    ∃ count ent res, scenario.compile.stages.collective_stage_count key layout = ok count ∧
      count.val = p.actions.length ∧ count.val < 2^32 ∧ Exact P depth ord q p ent ∧
      scenario.compile.identities.collective GI groups flows key (o,d,i) = ok (outcome res) ∧
      Emits p a key S (stampOf key o d i) ent p.actions flows.val (vals res) := by
  obtain ⟨count,call,len,small⟩ := count_refines h layout
  obtain ⟨ent,roots,model⟩ := roots_entries hG hP (keyOk_inj hG.ordInj hP.unique)
    q hq hnd C hk key layout S hco R hR room
  have nc : C.n = p.ranks := by rw [hco.spec]; exact h.ranks
  rw [nc] at model room
  have exactEntry : Exact P depth ord q p ent := by
    refine ⟨h.valid,model,fun r hr w hw => ?_⟩
    have val : (u32 r).val = r := u32_val _ (hr.trans (rank_bound h.valid))
    have vr : (u32 r).val < key.flow_count.val := by rw [val,h.ranks];exact hr
    exact compact_roots GI groups key R _ vr w (by rw [roots _ vr,val,hw])
  have hE : Roots (scenario.compile.entries.Entries.Insts.DaysScenarioCompileStagesEntriesOverflow GI)
      (RootsOf groups key R) p ent := by
    refine ⟨fun r hr => roots r (by rw [h.ranks];exact hr),rfl,?_⟩
    intro r hr w read
    have rel := exactEntry.rel hr read
    rw [rel.2.1,List.length_map,List.length_map]
    have narrow : p.ranks ≤ 2^31 := by rw [← h.ranks];exact hco.admitted.small
    exact Nat.lt_of_le_of_lt (Nat.add_le_add_left narrow _) (room r hr).2
  obtain ⟨res,expand,run⟩ := expand_refines h hE layout flows cap
  refine ⟨count,ent,res,call,len,small,exactEntry,?_,run⟩
  rw [collective_call_spec GI groups flows key o d i S (total_bytes_eq key S h.bytes) R hR key layout hL]
  have hn := h.ranks
  have narrow := rank_bound h.valid
  have two := ranks_two h.valid
  have bytes := total_pos h.valid
  have ht := h.total
  have many : ¬ key.flow_count.val ≤ 1 := by omega
  have nz : S.val ≠ 0 := by omega
  have limit : ¬ U32.max < key.flow_count.val := by rw [U32.max_eq];omega
  unfold stampOf at expand
  simp only [many,nz,or_self,limit,↓reduceIte,expand,bind_ok]
  cases res <;> rfl

def FirstRefusal (bytes : Action → Nat) (es : List Action) : Prop :=
  ∃ pre e tail, es = pre ++ e :: tail ∧ (∀ x ∈ pre, bytes x < 2^64) ∧ 2^64 ≤ bytes e

theorem refusal_iff (hw : Exact P depth ord q p ent) (he : e ∈ p.actions) :
    Refuses p ent e ↔ 2^64 ≤ demand P depth q p e := by
  have hr := (action_bounds hw.valid he).1
  have out := (hw.model _ hr).1
  rw [Out,U64.max_eq] at out
  by_cases le : isum (entryModel P depth q q.hosts[e.source p]!).2 ≤ 2^64 - 1
  · obtain ⟨w,read,_,_,bytes⟩ := out.1 le
    cases e <;> simp only [Refuses,demand,read,Action.entry,Action.isTimer,Action.inbound,
      payload,List.map_nil,List.sum_nil,↓reduceIte,core.result.Result.Ok.injEq,U64.max_eq] at *
    all_goals simp [bytes] at *
    all_goals omega
  · have read := out.2 (by omega)
    cases e <;> simp only [Refuses,demand,read,Action.entry,Action.isTimer,Action.inbound,
      payload,List.map_nil,List.sum_nil,↓reduceIte] at *
    all_goals simp at *
    all_goals omega

theorem Emits.permitted {es : List Action} {xs ys : List Flow}
    (run : Emits p a key S stamp ent es xs (.Ok ys)) :
    ∀ e ∈ es, ¬ Refuses p ent e := by
  generalize eq : (core.result.Result.Ok ys : Answer) = r at run
  induction run with
  | nil => simp
  | push first _ ih =>
    intro e he
    rcases List.mem_cons.mp he with rfl | inside
    · exact first.allowed
    · exact ih eq _ inside
  | refuse => cases eq

theorem result_spec (hw : Exact P depth ord q p ent) {xs : List Flow} {res : Answer}
    (run : Emits p a key S stamp ent p.actions xs res) :
    match res with
    | .Err _ => FirstRefusal (demand P depth q p) p.actions
    | .Ok ys => (∀ e ∈ p.actions, demand P depth q p e < 2^64) ∧
      ∃ fs, ys = xs ++ fs ∧ List.Forall₂ (Emitted p a key S stamp ent) p.actions fs := by
  cases res with
  | Err u =>
    obtain ⟨pre,e,tail,eq,before,bad⟩ := run.failure
    refine ⟨pre,e,tail,eq,?_,(refusal_iff hw (by rw [eq];simp)).mp bad⟩
    intro x hx
    exact Nat.lt_of_not_ge (fun ge => before x hx ((refusal_iff hw
      (by rw [eq];exact List.mem_append_left _ hx)).mpr ge))
  | Ok ys =>
    obtain ⟨fs,eq,pairs⟩ := run.success
    refine ⟨?_,fs,eq,pairs⟩
    intro e he
    exact Nat.lt_of_not_ge (fun ge => run.permitted _ he ((refusal_iff hw he).mpr ge))

end NvlsCompiler
