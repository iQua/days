import Proof.Hierarchy.Capture
import Proof.Recursive.ReadBack

/-!
The imported group check handles internal starts. These lookups cross the
group boundary in both directions. In particular an entry ACK refers to
the compute group's actual role, while the named group's successor waits
on the final two transfers and exactly the inbound transfer's bytes.
-/

namespace HierarchyWitness

open HierarchySpec
open RecursiveWitness (roleLookup timer)

variable {p : Profile} {stride : Nat} {hosts : List Nat} {rows : List Row}

/-- A host's index in the ordered physical list really is its rank. -/
private theorem rank_of (hp : profile p stride hosts = some p) {r src : Nat}
    (key : hosts[r]? = some src) : hosts.idxOf src = r := by
  have lt := List.idxOf_lt_length_of_mem (List.mem_of_getElem? key)
  have bound := (List.getElem?_eq_some_iff.mp key).choose
  apply (profile_iff.mp hp).2.2.injective lt bound
  rw [hostAt,hostAt,key,List.getElem?_eq_getElem lt,List.getElem_idxOf lt]

def Starts (rows : List Row) (p : Profile) : Prop :=
  ∀ e ∈ edges p, e.waits p = none →
    ∃ raw, rows[flowId p e]? = some raw ∧ raw.acks = [p.count + e.rank] ∧
      raw.inbound = [] ∧ raw.progress = [0,0,0,0] ∧
      roleLookup rows raw.acks = some [1,0,p.ranks,e.rank,2000]

theorem entry_timer_roles (hp : profile p stride hosts = some p)
    (transfers : Table rows p stride hosts (entry p hosts))
    (initial : TimerTable rows hosts 0 2000 p.count (fun _ => ([],[],0))) :
    Starts rows p := by
  intro e he root
  have size := (profile_iff.mp hp).2.1
  have bound : e.rank < hosts.length := by rw [size]; exact (mem_edges.mp he).1
  have key := List.getElem?_eq_getElem bound
  have rank := rank_of hp key
  have start : entry p hosts (hosts.getD e.rank 0) = ([p.count + e.rank],[],0) := by
    rw [entry,List.getD_eq_getElem _ _ bound,rank]
  refine ⟨_,transfers e he,?_⟩
  simp only [sent,transfer,waits,root,start,roleLookup,initial _ _ key,Option.map_some,
    timer,size,and_self]

def Ends (rows : List Row) (p : Profile) (stride : Nat) (hosts : List Nat) : Prop :=
  ∀ r src, hosts[r]? = some src →
    ∃ raw a b, rows[p.count + hosts.length + r]? = some raw ∧
      raw.role = [1,1,p.ranks,r,1000] ∧ last p r = some (a,b) ∧
      raw.acks = [flowId p a] ∧ raw.inbound = [flowId p b] ∧
      raw.progress = [(b.chunk p).2,0,0,0] ∧
      roleLookup rows raw.acks = some (sent p stride hosts (entry p hosts) a).role ∧
      roleLookup rows raw.inbound = some (sent p stride hosts (entry p hosts) b).role

theorem exit_timer_roles (hp : profile p stride hosts = some p) (pos : 0 < p.steps)
    (transfers : Table rows p stride hosts (entry p hosts))
    (terminal : TimerTable rows hosts 1 1000 (p.count + hosts.length) (finish p hosts)) :
    Ends rows p stride hosts := by
  intro r src key
  obtain ⟨fit,size,_⟩ := profile_iff.mp hp
  have bound : r < p.ranks := by rw [← size]; exact (List.getElem?_eq_some_iff.mp key).choose
  obtain ⟨a,b,exit,ha,hb,_⟩ := last_pair fit bound pos
  have stop : finish p hosts src = pair p a b := by
    rw [finish,rank_of hp key,exit]
  refine ⟨_,a,b,terminal _ _ key,?_,exit,?_⟩
  · simp only [timer,stop,pair,size]
  · simp [timer,stop,pair,roleLookup,transfers a ha,transfers b hb]

structure TimerRoles (x y : Capture) : Prop where
  wideStarts : Starts x.rows wideProfile
  singleStarts : Starts y.rows singleProfile
  wideEnds : Ends x.rows wideProfile 2 wideHosts

theorem timer_roles : TimerRoles wide single :=
  ⟨entry_timer_roles verified.wideTransfers.declared wide_table wide_begin,
    entry_timer_roles verified.singleTransfers.declared single_table single_begin,
    exit_timer_roles verified.wideTransfers.declared (by decide) wide_table wide_out⟩

end HierarchyWitness
