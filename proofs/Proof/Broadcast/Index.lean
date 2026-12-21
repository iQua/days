import Proof.Broadcast.Cover

/-! Rebuild the position index from the same ordered transfer list that
is observed by the checker. Local lanes in this fixture connect pairs
of consecutive physical hosts. The entry ACK count is independent of
the relay tests, which require exactly one inbound and no local ACK. -/

namespace BroadcastWitness

open Aeneas Aeneas.Std BroadcastSpec BroadcastProof

variable {p : Profile} {e : Edge} {k : Nat} {id : U64} {hosts : List Nat} {fabric : Bool}
  {entryCount : U32}

def indexed (p : Profile) (hosts : List Nat) (id : U64) (fabric : Bool) (entryCount : U32)
    (e : Edge) : IndexedRow :=
  let src := hosts.getD e.rank 0
  let dst := hosts.getD (e.target p) 0
  ⟨stageOf p id e,word64 src,word64 dst,word64 (e.chunk p).2,
    (if src / 2 != dst / 2 then some fabric else none),
    (if (e.wait p).isNone then entryCount else 0#u32),(e.wait p).map (stageOf p id)⟩

def indexedRows (p : Profile) (hosts : List Nat) (id : U64) (fabric : Bool) (entryCount : U32) :
    BroadcastProof.Index :=
  ⟨id,word32 p.ranks,word64 p.total,word64 p.rings.length,true,true,
    fun k => (channelRows p k).map (indexed p hosts id fabric entryCount)⟩

theorem indexed_edge (h : p.valid = true) (he : e ∈ edges p) :
    (indexed p hosts id fabric entryCount e).edge = e := (stageOf_matches h he id).decoded

theorem indexed_matches (h : p.valid = true) (he : e ∈ edges p) :
    Matching p id (indexed p hosts id fabric entryCount e) := by
  constructor
  · rw [indexed_edge h he]
    exact stageOf_matches h he id
  · intro prior wait
    rw [indexed_edge h he] at wait
    have mem := wait_mem h he wait
    refine ⟨?_,stageOf p id prior,by simp [indexed,wait],(stageOf_matches h mem id).position⟩
    simp [indexed,wait]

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

private theorem count_word (h : p.valid = true) :
    (word64 p.rings.length).val = p.rings.length := by
  have := channel_bound h
  exact word64_val (by omega)

private theorem member (h : p.valid = true) (hk : k < (word64 p.rings.length).val)
    (he : e ∈ channelRows p k) : e ∈ edges p :=
  List.mem_flatMap.mpr ⟨k,List.mem_range.mpr (by rwa [count_word h] at hk),he⟩

theorem indexed_table (h : p.valid = true) (size : hosts.length = p.ranks)
    (bounded : Dense hosts) :
    Table (indexedRows p hosts id fabric entryCount) := by
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · refine ⟨fun _ k hk => ?_,fun _ => ⟨rfl,rfl⟩⟩
    have lt : k < p.rings.length := (count_word h) ▸
      (show k < (word64 p.rings.length).val from hk)
    constructor
    · rw [indexedRows,List.length_map,channel_length h lt,word32_val (rank_bound h)]
    intro x hx
    obtain ⟨e,he,rfl⟩ := List.mem_map.mp hx
    exact (stageOf_matches h (member h hk he) id).channel.trans (mem_channelRows.mp he).1
  · intro k hk x hx
    obtain ⟨e,_,rfl⟩ := List.mem_map.mp hx
    exact ⟨rfl,rfl,rfl,rfl⟩
  · intro k hk x hx
    obtain ⟨e,he,rfl⟩ := List.mem_map.mp hx
    have row := stageOf_matches h (member h hk he) id
    change _ < (word32 p.ranks).val ∧ _ ∧ _ < (word32 p.ranks).val
    rw [word32_val (rank_bound h)]
    exact ⟨row.rankLt,row.positive,row.stepLt⟩
  · intro k hk x hx
    obtain ⟨e,_,rfl⟩ := List.mem_map.mp hx
    rfl
  · intro k hk x hx
    obtain ⟨e,he,rfl⟩ := List.mem_map.mp hx
    have mem := member h hk he
    exact ⟨host_ne size bounded (mem_edges.mp mem).2.1,host_ne size bounded (target_lt h mem)⟩
  · intro k hk x hx s lookup _ _
    obtain ⟨e,he,rfl⟩ := List.mem_map.mp hx
    obtain ⟨prior,wait,rfl⟩ := Option.map_eq_some_iff.mp lookup
    obtain ⟨mem,ch,target,_⟩ := wait_decreases h (member h hk he) wait
    have col := ch.trans (mem_channelRows.mp he).1
    have row : prior ∈ channelRows p k := by
      rw [←col]
      exact mem_channelRows.mpr ⟨rfl,(mem_edges.mp mem).2⟩
    exact ⟨indexed p hosts id fabric entryCount prior,List.mem_map.mpr ⟨prior,row,rfl⟩,
      rfl,by simp only [indexed,target]⟩

theorem indexed_schedule (h : p.valid = true) (active : 1 < p.ranks)
    (size : hosts.length = p.ranks) (bounded : Dense hosts) (unique : hosts.Nodup) :
    Schedule (indexedRows p hosts id fabric entryCount) p := by
  refine ⟨h,active,(word32_val (rank_bound h)).symm,(word64_val (total_bound h)).symm,
    (count_word h).symm,?_,?_,?_,⟨fun r => word64 (hosts.getD r 0),?_,?_⟩,⟨fabric,?_⟩⟩
  · intro k hk
    change ((channelRows p k).map _).map IndexedRow.edge = _
    rw [List.map_map]
    exact (List.map_congr_left (g := fun x => x)
      (fun _ he => indexed_edge h (member h hk he))).trans (List.map_id _)
  · intro k hk x hx
    obtain ⟨e,he,rfl⟩ := List.mem_map.mp hx
    exact indexed_matches h (member h hk he)
  · intro k hk x hx
    obtain ⟨e,he,rfl⟩ := List.mem_map.mp hx
    rw [indexed_edge h (member h hk he)]
    exact (stageOf_matches h (member h hk he) id).bytes
  · apply List.Nodup.map_on _ List.nodup_range
    intro i hi j hj eq
    have ilt := List.mem_range.mp hi
    have jlt := List.mem_range.mp hj
    have same := congrArg (fun x : U64 => x.val) eq
    rw [host_val size bounded ilt,host_val size bounded jlt,
      List.getD_eq_getElem _ _ (by omega),List.getD_eq_getElem _ _ (by omega)] at same
    exact unique.getElem_inj_iff.mp same
  · intro k hk x hx
    obtain ⟨e,he,rfl⟩ := List.mem_map.mp hx
    rw [indexed_edge h (member h hk he)]
    exact ⟨rfl,rfl⟩
  · intro k hk x hx
    obtain ⟨e,he,rfl⟩ := List.mem_map.mp hx
    simp only [indexed]
    split <;> simp

end BroadcastWitness
