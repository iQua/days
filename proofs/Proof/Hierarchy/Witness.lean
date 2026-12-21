import Proof.Hierarchy.Check
import Proof.Hierarchy.Chain
import Proof.Hierarchy.Timers
import Proof.Hierarchy.TimerRoles

/-! Instantiate the actual compiler, importer, timers and checker on both
captures. The 2×4 group hands its result to a compute timer. The 3×1
group has no fabric phase and no named successor. -/

namespace HierarchyWitness

open Aeneas Aeneas.Std Result Protocols RustEndpoints HierarchySpec HierarchyCompiler CollectiveProof
open HierarchyGroups
open CollectiveWitness (w32 w64 vec usize_ge)
open RecursiveCompiler (flowKey)
open TreeProof (JoinTable)

theorem no_refusal (c : Fixture) :
    ¬ FirstRefusal (demand c.P depth c.group c.p) (edges c.p) := by
  rintro ⟨pre,e,tail,eq,_,large⟩
  have he : e ∈ edges c.p := by rw [eq]; simp
  have hf := (shape c).fits
  unfold demand at large
  cases prev : e.waits c.p with
  | none =>
    rw [prev] at large
    have hr := (mem_edges.mp he).1
    rw [← hosts_length c] at hr
    have bound := (bounds c (q := c.group) List.mem_cons_self _ hr).2.2
    dsimp only at large
    omega
  | some pair =>
    obtain ⟨s,t⟩ := pair
    simp only [prev] at large
    have small := ((fits_iff _).mp hf).2.2.2.2.1
    have bound := (chunk_bounds hf (waits_decrease hf he prev).2.1).2
    omega

structure Applied (c : Fixture) (x : Capture) (words : List Nat) : Prop where
  data : c.capture = x
  declaration : Declared c
  plan : PlanOk c.P depth
  groups : GroupsOk c.table c.P c.P ordOf
  setup : Setup c.p c.key c.grid (w32 c.stride) c.stamp (w64 c.p.total)
  order : c.canonical.map c.idFn = List.range x.rows.length
  unique : c.canonical.Nodup
  ranks : Ranked c
  count : ∃ count, scenario.compile.stages.collective_stage_count c.key layout = ok count ∧
    count.val = c.p.count
  calls : ∃ after ent out,
    scenario.compile.identities.collective c.table c.P (vec []) c.key (w64 0,w64 0,w64 0) =
      ok (.Ok after) ∧
    Exact c.P depth ordOf c.group c.p ent ∧
    after.val.length = c.p.count ∧
    List.Forall₂ (Compiled c.P depth ordOf c.group c.p c.key (w64 c.p.total) c.grid
      (w32 c.stride) c.stamp ent) (edges c.p) after.val ∧
    after.val.map (·.key) = ((edges c.p).map (stageKey c.p c.stride c.stamp)).map flowKey ∧
    Chain c (edges c.p) after.val (vec []) out ∧ fvals out.val = words ∧ Timed c after

theorem apply_group (c : Fixture) : Applied c c.capture [] := by
  have sh := shape c
  have decl := declared c
  have nd : c.group.hosts.Nodup := by cases c <;> decide
  have hk : c.group.kind = .collective
      (specOf c.key (w64 c.p.total).val (dimensions c.p (w32 c.stride).val)) := by
    rw [stride_val]; cases c <;> rfl
  have call : c.table.collective c.P (w64 0) = ok (c.key, layout) := by
    have zero : ordOf c.group.name = w64 0 := by cases c <;> rfl
    rw [← zero]; exact lookup c
  have capacity : (vec ([] : List Flow)).val.length + (edges c.p).length ≤ Usize.max := by
    rw [edges_length]
    exact le_trans (by cases c <;> decide) usize_ge
  have co := coll_ok c
  obtain ⟨h,count,R,ent,check,number,_,rank,hw,result⟩ :=
    conformance (groups_ok c) (plan_ok c) (follows c) nd hk sh.op sh.lanes sh.servers
      (total_bytes c) sh.layout decl.2.2.2 rfl (source_count c) rfl (small c) co.hosts co.after
      (layout := layout) rfl rfl (w64 0) (w64 0) (w64 0) call (room c) (vec []) capacity
  rcases result with ⟨_,bad⟩ | ⟨_,after,more,run,eq,sz,pairs,keys,_⟩
  · exact False.elim (no_refusal c bad)
  change after.val = [] ++ more at eq
  rw [List.nil_append] at eq
  subst more
  rw [edges_length] at number
  have size : after.val.length = c.p.count := by rw [sz,number]; exact Nat.zero_add _
  obtain ⟨out,chain,words⟩ := chained c hw pairs (vec []) (by change 2 ≤ U32.max; scalar_tac)
  rw [stride_val c] at keys
  exact ⟨rfl,decl,plan_ok c,groups_ok c,h,ids_order c,HierarchyGroups.keys_nodup c,⟨R,rank⟩,
    ⟨count,check,number⟩,after,ent,out,run,hw,size,pairs,keys,chain,words,timed c after size⟩

structure Realized (x y : Capture) (wideJoins singleJoins : List Nat) : Prop where
  checked : Verified x y
  imported : Rechecked x y
  timers : TimerRoles x y
  twoAxes : Applied .wide x wideJoins
  oneAxis : Applied .single y singleJoins

theorem applies : Realized wide single [] [] :=
  ⟨verified,rechecked,timer_roles,apply_group .wide,apply_group .single⟩

end HierarchyWitness
