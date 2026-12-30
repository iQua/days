import Proof.Recursive.Conformance
import Proof.Recursive.Ids

/-! Read the actual stage record through the fixture's join table and
project the corresponding transfer. For this star each host ID equals its
LP, each transfer uses a fabric route, and feedback is in class zero. -/

namespace RecursiveGroups

open Aeneas Aeneas.Std Result Protocols RustEndpoints RecursiveSpec CollectiveProof
open DependencySpec (Group)
open RecursiveCompiler
open TreeProof (JoinTable toRun)
open StageRelease (members)
open RecursiveWitness (Row captured flowId stageOf roleOf sent waits)
open private RecursiveWitness.observed_role from Proof.Recursive.ReadBack

variable {q : Group} {p : Profile} {stamp : Stamp} {fabric : Bool} {base : Nat}
    {entry : Nat → RecursiveWitness.Waits} {key : Key} {k : U32}
    {v : RecursiveProof.Slots} {S : U64} {e : Edge} {ent : Entries} {f : Flow}

structure Observed (q : Group) (p : Profile) (stamp : Stamp)
    (fabric : Bool) (base : Nat) (entry : Nat → RecursiveWitness.Waits) : Prop where
  mem : q ∈ P ++ [gatherGroup]
  len : q.hosts.length = p.ranks
  current : ∀ g ∈ edges p, known (stageKey stamp g)
  numbers : ∀ g ∈ edges p, idFn (stageKey stamp g) = flowId p base g
  inherited : ∀ h ∈ q.hosts, ∀ k ∈ (entryModel P depth q h).1.map (toR ordOf) ++
    ((entryModel P depth q h).2.map Prod.fst).map (toR ordOf), known k
  normalized : ∀ h ∈ q.hosts, let w := entryModel P depth q h
    FlowSpec.Ascending ((w.1.map (toR ordOf)).map idFn) (entry h).1 ∧
    FlowSpec.Ascending (((w.2.map Prod.fst).map (toR ordOf)).map idFn) (entry h).2.1 ∧
    isum w.2 = (entry h).2.2
  active : ∀ h ∈ q.hosts, (entry h).1 ≠ []
  bytes : ∀ h ∈ q.hosts, ∀ x ∈ (entryModel P depth q h).2, total (idFn (toR ordOf x.1)) = x.2
  rows : RecursiveWitness.Table captured.rows p q.hosts stamp.collective_id.val fabric.toNat base entry

theorem Observed.cover (a : Observed q p stamp fabric base entry) :
    Covers P depth ordOf q p stamp known 3 := by
  refine ⟨a.current,?_⟩
  intro r hr
  rw [← a.len] at hr
  rw [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem hr, Option.getD_some]
  have h := List.getElem_mem hr
  obtain ⟨l,i,_⟩ := entry_bounds q a.mem _ h
  exact ⟨by omega,a.inherited _ h⟩

theorem Observed.sizes (a : Observed q p stamp fabric base entry) :
    Sizes P depth ordOf q p stamp idFn total := by
  constructor
  · intro g hg
    rw [a.numbers g hg,total,a.rows g hg]
    rfl
  · intro r hr
    rw [← a.len] at hr
    rw [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem hr, Option.getD_some]
    exact a.bytes _ (List.getElem_mem hr)

theorem Observed.prerequisites (a : Observed q p stamp fabric base entry)
    (hf : p.fits = true) (he : e ∈ edges p) :
    let w := waits p base e (entry (q.hosts.getD e.rank 0))
    let keys := required P depth ordOf q p stamp e
    FlowSpec.Ascending (keys.1.map idFn) w.1 ∧ FlowSpec.Ascending (keys.2.map idFn) w.2.1 ∧
      demand P depth q p e = w.2.2 ∧ w.1 ≠ [] := by
  dsimp only [waits,required,demand]
  cases prev : e.waits p with
  | none =>
    have rank := (mem_edges.mp he).2.1
    rw [← a.len] at rank
    rw [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem rank, Option.getD_some,
      List.getD_eq_getElem _ _ rank]
    obtain ⟨l,i,n⟩ := a.normalized _ (List.getElem_mem rank)
    exact ⟨l,i,n,a.active _ (List.getElem_mem rank)⟩
  | some pair =>
    obtain ⟨s,t⟩ := pair
    obtain ⟨hs,ht,_⟩ := waits_decrease hf he prev
    simp [RecursiveWitness.pair, FlowSpec.Ascending,a.numbers _ hs,a.numbers _ ht]

def transport : scenario.compile.TrafficKind → Nat
  | .Tcp _ _ => 0
  | .Roce _ => 1
  | _ => 2

def amount : scenario.compile.Termination → Nat
  | .Bytes x => x.val
  | .DurationNs _ => 0

def rowOf (n : Nat) (f : Flow) (i : Identity) (d : Dependencies) (t : List Nat) : Row :=
  let acks := members t (toRun d.local)
  let inbound := members t (toRun d.inbound)
  ⟨roleOf (forImport i),
    [n,f.source.val,f.target.val,f.source.val,f.target.val,f.priority.val,0,1],
    [transport f.traffic.kind,amount f.traffic.termination,f.traffic.packet_size_bytes.val],
    acks,inbound,[d.inbound_predecessor_bytes.val,d.inbound_bytes_received.val,
      d.local_completed.val,(acks.isEmpty && inbound.isEmpty).toNat]⟩

structure Star (q : Group) (key : Key) (fabric : Bool) : Prop where
  sources : ulist key.sources.val = q.hosts
  carrier : key.traffic.kind = if fabric then .Roce (CollectiveWitness.w64 0) else .Tcp .Reno false
  priority : key.priority.val = 0
  bytes : key.traffic.packet_size_bytes.val = 500
  delay : key.traffic.initial_delay_ns.val = 0
  interval : key.traffic.interval_ns.val = if fabric then 500 else 0

private theorem source_at (a : Star q key fabric) (r : Nat) (hr : r < q.hosts.length) :
    key.sources.val[r]!.val = q.hosts.getD r 0 := by
  rw [← a.sources,ulist,List.length_map] at hr
  rw [← a.sources,ulist,List.getD_eq_getElem _ _ (by simpa using hr),List.getElem_map,
    List.getElem!_eq_getElem?_getD,List.getElem?_eq_getElem hr,Option.getD_some]

theorem Star.fields (star : Star q key fabric)
    (h : Setup p key k v stamp S) (he : e ∈ edges p) (emit : Emitted p key S stamp ent e f) :
    f.source.val = q.hosts.getD e.rank 0 ∧ f.target.val = q.hosts.getD (e.target p) 0 ∧
    f.priority.val = 0 ∧ transport f.traffic.kind = fabric.toNat ∧
    amount f.traffic.termination = (e.chunk p).2 ∧ f.traffic.packet_size_bytes.val = 500 := by
  obtain ⟨_,_,_,_,_,_,_,n,rfl⟩ := emit
  have len : q.hosts.length = p.ranks := by
    rw [← star.sources,ulist,List.length_map]; exact h.sources
  refine ⟨source_at star _ (by rw [len]; exact (mem_edges.mp he).2.1),
    source_at star _ (by rw [len]; exact target_lt h.fits he), star.priority,?_,n,star.bytes⟩
  change transport key.traffic.kind = _
  rw [star.carrier]; cases fabric <;> rfl


/-- The exact ordered JSON row, including initial progress and traffic,
is obtained by reading the compiler's own two predecessor encodings. -/
theorem observed_row (a : Observed q p stamp fabric base entry)
    (star : Star q key fabric) (h : Setup p key k v stamp S) (he : e ∈ edges p)
    (emit : Emitted p key S stamp ent e f)
    {w : CollectiveProof.Waits} {j out : JoinTable} {i : Identity} {d : Dependencies}
    (role : forImport i = stageOf p stamp.collective_id e) (stored : Stored idFn w j out d)
    {t : List Nat}
    (read : Reads idFn (required P depth ordOf q p stamp e).1
      (required P depth ordOf q p stamp e).2 (demand P depth q p e) t d) :
    let n := idFn (stageKey stamp e)
    captured.rows[n]? = some (rowOf n f i d t) := by
  obtain ⟨src,dst,prio,kind,amt,pkt⟩ := star.fields h he emit
  obtain ⟨ha,hi,hn,nonempty⟩ := a.prerequisites h.fits he
  have acks := ascending_unique read.1 ha
  have inbound := ascending_unique read.2.1 hi
  have held : (waits p base e (entry (q.hosts.getD e.rank 0))).1.isEmpty = false :=
    List.isEmpty_eq_false_iff.mpr nonempty
  dsimp only
  rw [a.numbers _ he,a.rows _ he]
  have roleEq := RecursiveWitness.observed_role h.fits he stamp.collective_id q.hosts fabric.toNat base entry
  simp only [rowOf,role,← roleEq,acks,inbound,read.2.2,hn,stored.2.1,stored.2.2.1,
    held, Bool.false_and,src,dst,prio,kind,amt,pkt]
  rfl

end RecursiveGroups
