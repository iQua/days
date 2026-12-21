import Proof.Hierarchy.Conformance
import Proof.Hierarchy.Ids
import Proof.Hierarchy.ReadBack
import Proof.Recursive.Observation

/-! Read each dependency from the recorded joins. The C4 or TCP choice
follows the physical server IDs of the actual source and destination. -/

namespace HierarchyGroups

open Aeneas Aeneas.Std Result Protocols RustEndpoints HierarchySpec CollectiveProof
open HierarchyCompiler
open HierarchyWitness (Row flowId roleOf sent lane)
open HierarchyProof (stageOf)
open CollectiveWitness (w32 w64)
open RecursiveCompiler (Identity Dependencies Stored Reads ascending_unique)
open RecursiveGroups (transport amount)
open TreeProof (JoinTable toRun)
open StageRelease (members)

variable (c : Fixture) {e : Edge} {ent : Entries} {f : Flow}

theorem prerequisites (he : e ∈ edges c.p) :
    let w := HierarchyWitness.waits c.p e (c.entry (c.hosts.getD e.rank 0))
    let keys := required c.P depth ordOf c.group c.p c.stride c.stamp e
    FlowSpec.Ascending (keys.1.map c.idFn) w.1 ∧ FlowSpec.Ascending (keys.2.map c.idFn) w.2.1 ∧
      demand c.P depth c.group c.p e = w.2.2 ∧ w.1 ≠ [] := by
  dsimp only [HierarchyWitness.waits,required,demand]
  cases prev : e.waits c.p with
  | none =>
    have rank := (mem_edges.mp he).1
    rw [← hosts_length c] at rank
    change c.group.hosts.length > e.rank at rank
    have equal : c.hosts = c.group.hosts := rfl
    rw [equal,List.getElem!_eq_getElem?_getD,List.getElem?_eq_getElem rank,Option.getD_some,
      List.getD_eq_getElem _ _ rank]
    obtain ⟨l,i,n⟩ := waits c _ (List.getElem_mem rank)
    exact ⟨l,i,n,by simp [Fixture.entry,HierarchyWitness.entry]⟩
  | some pair =>
    obtain ⟨s,t⟩ := pair
    obtain ⟨hs,ht,_⟩ := waits_decrease (shape c).fits he prev
    simp [HierarchyWitness.pair, FlowSpec.Ascending,ids_stage c _ hs,ids_stage c _ ht]

def rowOf (stride n : Nat) (f : Flow) (i : Identity) (d : Dependencies) (t : List Nat) : Row :=
  let acks := members t (toRun d.local)
  let inbound := members t (toRun d.inbound)
  let routed := f.source.val / stride != f.target.val / stride
  let size := amount f.traffic.termination
  let carrier := if routed then [transport f.traffic.kind,size,f.traffic.packet_size_bytes.val]
    else [3,size,1,lane size]
  ⟨roleOf (forImport i),
    [n,f.source.val,f.target.val,f.source.val,f.target.val,f.priority.val,0,routed.toNat],
    carrier,acks,inbound,[d.inbound_predecessor_bytes.val,d.inbound_bytes_received.val,
      d.local_completed.val,(acks.isEmpty && inbound.isEmpty).toNat]⟩

theorem fixture_profile : profile c.p c.stride c.hosts = some c.p := by
  cases c <;> decide +kernel

private theorem source_at (r : Nat) (hr : r < c.p.ranks) :
    c.key.sources.val[r]!.val = c.hosts.getD r 0 := by
  have src := (coll_ok c).hosts
  change ulist c.key.sources.val = c.hosts at src
  rw [← hosts_length c,← src,ulist,List.length_map] at hr
  rw [← src,ulist,List.getD_eq_getElem _ _ (by simpa using hr),List.getElem_map,
    List.getElem!_eq_getElem?_getD,List.getElem?_eq_getElem hr,Option.getD_some]

theorem fields (he : e ∈ edges c.p)
    (emit : Emitted c.p c.stride c.key (w64 c.p.total) c.stamp ent e f) :
    f.source.val = c.hosts.getD e.rank 0 ∧ f.target.val = c.hosts.getD (e.target c.p) 0 ∧
    (f.source.val / c.stride != f.target.val / c.stride) = e.rail c.p ∧
    f.priority.val = 0 ∧ transport f.traffic.kind = 0 ∧
    amount f.traffic.termination = (e.chunk c.p).2 ∧ f.traffic.packet_size_bytes.val = 500 := by
  obtain ⟨_,_,_,_,_,_,_,n,rfl⟩ := emit
  have src := source_at c _ (mem_edges.mp he).1
  have dst := source_at c _ (target_lt (shape c).fits he)
  refine ⟨src,dst,?_,rfl,rfl,n,rfl⟩
  change (c.key.sources.val[e.rank]!.val / c.stride !=
    c.key.sources.val[e.target c.p]!.val / c.stride) = _
  rw [src,dst]
  have eq := (target_locality (fixture_profile c) he).1
  change (hostAt c.hosts e.rank / c.stride != hostAt c.hosts (e.target c.p) / c.stride) = _
  cases b : e.rail c.p <;> simp [b] at eq <;> simp [eq]

theorem observed_row (he : e ∈ edges c.p)
    (emit : Emitted c.p c.stride c.key (w64 c.p.total) c.stamp ent e f)
    {w : Waits} {j out : JoinTable} {i : Identity} {d : Dependencies}
    (role : forImport i = stageOf c.p c.stride c.stamp.collective_id e) (stored : Stored c.idFn w j out d)
    {t : List Nat}
    (read : Reads c.idFn (required c.P depth ordOf c.group c.p c.stride c.stamp e).1
      (required c.P depth ordOf c.group c.p c.stride c.stamp e).2
      (demand c.P depth c.group c.p e) t d) :
    let n := c.idFn (stageKey c.p c.stride c.stamp e)
    c.capture.rows[n]? = some (rowOf c.stride n f i d t) := by
  obtain ⟨src,dst,route,prio,kind,amt,pkt⟩ := fields c he emit
  obtain ⟨ha,hi,hn,nonempty⟩ := prerequisites c he
  have acks := ascending_unique read.1 ha
  have inbound := ascending_unique read.2.1 hi
  have held : (HierarchyWitness.waits c.p e (c.entry (c.hosts.getD e.rank 0))).1.isEmpty = false :=
    List.isEmpty_eq_false_iff.mpr nonempty
  dsimp only
  rw [ids_stage c _ he,rows c _ he]
  have roleEq := HierarchyWitness.observed_role (shape c).fits
    (profile_iff.mp (fixture_profile c)).2.2.limit he c.hosts c.entry
  change forImport i = stageOf c.p c.stride 0#u64 e at role
  simp only [rowOf,role,← roleEq,acks,inbound,read.2.2,hn,stored.2.1,stored.2.2.1,held,
    Bool.false_and,prio,kind,amt,pkt,route]
  rw [src,dst]
  rfl

end HierarchyGroups
