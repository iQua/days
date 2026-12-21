import Proof.Hierarchy.Cover

/-! Construct the imported index from the canonical ordered schedule.
A local transfer has no fabric transport. Routed transfers in the group
use the same TCP or RoCE transport. Each row binds both physical hosts. -/

namespace HierarchyWitness

open Aeneas Aeneas.Std HierarchySpec HierarchyProof

variable {p : Profile} {e : Edge} {id : U64} {hosts : List Nat} {fabric : Bool} {stride : Nat}

def indexed (p : Profile) (stride : Nat) (hosts : List Nat) (id : U64) (fabric : Bool) (e : Edge) : IndexedRow :=
  ⟨stageOf p stride id e,word64 (hosts.getD e.rank 0),word64 (hosts.getD (e.target p) 0),
    word32 (e.target p),word64 (e.chunk p).2,
    (if e.rail p then some fabric else none),
    (e.waits p).map (fun ab => stageOf p stride id ab.1),
    (e.waits p).map (fun ab => stageOf p stride id ab.2)⟩

def indexedRows (p : Profile) (stride : Nat) (hosts : List Nat) (id : U64) (fabric : Bool) : List IndexedRow :=
  (edges p).map (indexed p stride hosts id fabric)

private theorem rank_small (h : p.fits = true) (he : e ∈ edges p) : e.target p < 2^32 :=
  (target_lt h he).trans ((fits_iff p).mp h).2.2.1

theorem indexed_edge (h : p.fits = true) (limit : stride < 65536) (he : e ∈ edges p) :
    (indexed p stride hosts id fabric e).edge = e := (stageOf_matches h he stride limit id).decoded

theorem indexed_matches (h : p.fits = true) (limit : stride < 65536) (he : e ∈ edges p) :
    Matching p stride id (indexed p stride hosts id fabric e) := by
  constructor
  · rw [indexed_edge h limit he]
    have carrier : (indexed p stride hosts id fabric e).transport.isNone = !(e.rail p) := by
      cases rail : e.rail p <;> simp [indexed,rail]
    have dst : (indexed p stride hosts id fabric e).peer.val = e.target p :=
      word32_val (rank_small h he)
    rw [carrier,dst]
    exact stageOf_matches h he stride limit id
  · intro a b hw
    rw [indexed_edge h limit he] at hw
    obtain ⟨ha,hb,_⟩ := waits_decrease h he hw
    exact ⟨stageOf p stride id a,stageOf p stride id b,by simp [indexed,hw],by simp [indexed,hw],
      (stageOf_matches h ha stride limit id).position,(stageOf_matches h hb stride limit id).position⟩

private theorem indexed_all (h : p.fits = true) (limit : stride < 65536) :
    ∀ x ∈ indexedRows p stride hosts id fabric, Matching p stride id x := by
  intro x hx
  obtain ⟨e,he,rfl⟩ := List.mem_map.mp hx
  exact indexed_matches h limit he

theorem indexed_order (h : p.fits = true) (limit : stride < 65536) :
    (indexedRows p stride hosts id fabric).map IndexedRow.edge = edges p := by
  rw [indexedRows,List.map_map]
  exact List.map_congr_left (g := fun x => x) (fun e he => indexed_edge h limit he) |>.trans (List.map_id _)

private theorem same_key {x y : IndexedRow} (eq : x.key = y.key) : x.edge = y.edge := by
  simp only [IndexedRow.key, Prod.mk.injEq] at eq
  simp only [IndexedRow.edge,importedEdge,eq.2.1,eq.2.2.2.1,eq.2.2.2.2]

def Dense (hosts : List Nat) := ∀ n ∈ hosts, n < 2^64 - 1

theorem host_val (size : hosts.length = p.ranks) (bounded : Dense hosts)
    {r : Nat} (hr : r < p.ranks) : (word64 (hosts.getD r 0)).val = hosts.getD r 0 := by
  apply word64_val
  rw [List.getD_eq_getElem _ _ (by omega)]
  exact Nat.lt_trans (bounded _ (List.getElem_mem _)) (by decide)

private theorem host_ne (size : hosts.length = p.ranks) (bounded : Dense hosts)
    {r : Nat} (hr : r < p.ranks) : word64 (hosts.getD r 0) ≠ core.num.U64.MAX := by
  intro eq
  have val : (word64 (hosts.getD r 0)).val = 2^64 - 1 := by rw [eq]; rfl
  rw [host_val size bounded hr,List.getD_eq_getElem _ _ (by omega)] at val
  exact (Nat.ne_of_lt (bounded _ (List.getElem_mem _))) val

theorem indexed_table (h : p.fits = true) (limit : stride < 65536)
    (size : hosts.length = p.ranks) (bounded : Dense hosts) :
    HierarchyProof.Table id (word32 p.ranks) (word64 p.total) (word64 p.count)
      (indexedRows p stride hosts id fabric) := by
  obtain ⟨_,_,n,_,t,_,c⟩ := (fits_iff p).mp h
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · rw [word64_val (by omega : p.count < 2^64),indexedRows,List.length_map,edges_length]
  · rw [indexedRows,List.map_map]
    apply List.Nodup.map_on _ (edges_nodup p)
    intro x hx y hy eq
    have dec := same_key (x := indexed p stride hosts id fabric x) (y := indexed p stride hosts id fabric y) eq
    rwa [indexed_edge h limit hx,indexed_edge h limit hy] at dec
  · intro x hx
    obtain ⟨e,_,rfl⟩ := List.mem_map.mp hx
    exact ⟨rfl,rfl,rfl,rfl⟩
  · intro x hx
    have row := (indexed_all h limit x hx).row
    rw [word32_val n]
    exact ⟨row.rankLt,row.positive⟩
  · intro x hx
    obtain ⟨e,_,rfl⟩ := List.mem_map.mp hx
    rfl
  · intro x hx
    obtain ⟨e,he,rfl⟩ := List.mem_map.mp hx
    exact ⟨host_ne size bounded (mem_edges.mp he).1,host_ne size bounded (target_lt h he)⟩

theorem hosts_eq (size : hosts.length = p.ranks) (bounded : Dense hosts) :
    hostValues p (fun r => word64 (hosts.getD r 0)) = hosts := by
  apply List.ext_getElem
  · simp [hostValues,size]
  intro i hi hj
  simp only [hostValues,List.getElem_map,List.getElem_range]
  rw [host_val size bounded (show i < p.ranks by omega),List.getD_eq_getElem _ _ hj]

theorem indexed_schedule (hp : profile p stride hosts = some p) (pos : 0 < p.steps)
    (bounded : Dense hosts) : Schedule p stride id (indexedRows p stride hosts id fabric) := by
  obtain ⟨h,size,rect⟩ := profile_iff.mp hp
  have table := indexed_table (id := id) (fabric := fabric) h rect.limit size bounded
  refine ⟨h,pos,by rw [indexed_order h rect.limit],indexed_all h rect.limit,?_,?_,?_⟩
  · intro x hx
    rw [table.payload x hx,(indexed_all h rect.limit x hx).row.bytes]
  · refine ⟨fun r => word64 (hosts.getD r 0),by rw [hosts_eq size bounded]; exact hp,?_⟩
    intro x hx
    obtain ⟨e,he,rfl⟩ := List.mem_map.mp hx
    rw [indexed_edge h rect.limit he]
    exact ⟨rfl,rfl⟩
  · refine ⟨fabric,fun x hx => ?_⟩
    obtain ⟨e,_,rfl⟩ := List.mem_map.mp hx
    cases rail : e.rail p <;> simp [indexed,rail]

theorem indexed_resolved (h : p.fits = true) : Resolved id (indexedRows p stride hosts id fabric) := by
  intro x hx s selected _
  obtain ⟨e,he,rfl⟩ := List.mem_map.mp hx
  cases hw : e.waits p with
  | none => simp [indexed,hw] at selected
  | some pair =>
    obtain ⟨a,b⟩ := pair
    obtain ⟨ha,hb,_⟩ := waits_decrease h he hw
    simp only [indexed,hw,Option.map_some,Option.some.injEq] at selected
    rcases selected with rfl | rfl
    · exact ⟨_,List.mem_map.mpr ⟨a,ha,rfl⟩,rfl⟩
    · exact ⟨_,List.mem_map.mpr ⟨b,hb,rfl⟩,rfl⟩

end HierarchyWitness
