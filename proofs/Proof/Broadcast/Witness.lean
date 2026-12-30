import Proof.Broadcast.Chain
import Proof.Broadcast.Timers
import Proof.Broadcast.TimerRoles

/-!
Apply the checked declarations to the collective compiler and record
each emitted dependency. Continue with the two timers using the resulting
join table. Relate this one capture to the importer and progress checker.
-/

namespace BroadcastWitness

open Aeneas Aeneas.Std Result Protocols RustEndpoints BroadcastSpec BroadcastCompiler CollectiveProof
open BroadcastGroups
open CollectiveWitness (w64 vec usize_ge)
open RecursiveCompiler (flowKey)
open TreeProof (JoinTable)

theorem no_refusal : ¬ FirstRefusal (demand P depth group p) (edges p) := by
  rintro ⟨pre,e,tail,eq,_,large⟩
  have he : e ∈ edges p := by rw [eq]; simp
  unfold demand at large
  cases prev : e.wait p with
  | none =>
    rw [prev] at large
    have bound := (bounds (q := group) List.mem_cons_self _ (mem_edges.mp he).2.1).2.2
    dsimp only at large
    omega
  | some prior =>
    rw [prev] at large
    have bound := (stripe_bounds valid (mem_edges.mp (wait_mem valid he prev)).1).2
    simp only [Edge.chunk] at large
    have := total_bound valid
    omega

structure Applied (x : Capture) (words : List Nat) : Prop where
  data : captured = x
  declaration : Declared
  plan : PlanOk P depth
  groups : GroupsOk BroadcastGroups.table P P ordOf
  setup : Setup p key stamp (w64 p.total)
  starts : ∃ xs, scenario.compile.plan.entry_hosts key none = ok xs ∧
    ulist xs.val = [1] ∧ group.starts = [1] ∧ xs.length = 1
  order : canonical.map idFn = List.range x.rows.length
  unique : canonical.Nodup
  ranks : Ranked
  count : ∃ count, scenario.compile.stages.collective_stage_count key layout = ok count ∧
    count.val = p.count
  calls : ∃ after ent out,
    scenario.compile.identities.collective BroadcastGroups.table P (vec []) key
      (w64 0,w64 0,w64 0) = ok (.Ok after) ∧
    Exact P depth ordOf group p ent ∧
    after.val.length = p.count ∧
    List.Forall₂ (Compiled P depth ordOf group p key (w64 p.total) stamp ent) (edges p) after.val ∧
    after.val.map (·.key) = ((edges p).map (stageKey stamp)).map flowKey ∧
    Chain (edges p) after.val (vec []) out ∧ Timed after out words

theorem apply_group : Applied captured [0,6] := by
  have nd : group.hosts.Nodup := by decide
  have hk : group.kind = .collective (specOf key (w64 p.total).val (parameters p)) := rfl
  have call : BroadcastGroups.table.collective P (w64 0) = ok (key, layout) := lookup
  have capacity : (vec ([] : List Flow)).val.length + (edges p).length ≤ Usize.max := by
    rw [edges_length valid]
    exact le_trans (by decide) usize_ge
  obtain ⟨h,count,R,ent,check,number,_,rank,hw,result⟩ :=
    conformance groups_ok plan_ok follows nd hk shape.op shape.ranks total_bytes
      calls small rfl source_count rfl square coll_ok.hosts coll_ok.after
      (layout := layout) rfl rfl (w64 0) (w64 0) (w64 0) call room (vec []) capacity
  rcases result with ⟨_,bad⟩ | ⟨_,after,more,run,eq,sz,pairs,keys,_⟩
  · exact False.elim (no_refusal bad)
  change after.val = [] ++ more at eq
  rw [List.nil_append] at eq
  subst more
  rw [edges_length valid] at number
  have length : after.val.length = p.count := by rw [sz,number]; exact Nat.zero_add _
  obtain ⟨out,chain,words⟩ := chained hw pairs (vec []) (by change 1 ≤ U32.max; scalar_tac)
  exact ⟨rfl,declared,plan_ok,groups_ok,h,entry_hosts h rfl group hk coll_ok.hosts,
    ids_order,BroadcastGroups.keys_nodup,⟨R,rank⟩,
    ⟨count,check,number⟩,after,ent,out,run,hw,length,pairs,keys,chain,timed after length out words⟩

structure Realized (x : Capture) (joins : List Nat) : Prop where
  checked : Checked x
  imported : Rechecked x
  timers : TimerRoles x
  compiled : Applied x joins

theorem applies : Realized captured [0,6] := ⟨checked,rechecked,timer_roles,apply_group⟩

end BroadcastWitness
