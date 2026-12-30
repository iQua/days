import Proof.Broadcast.Index
import Proof.Broadcast.Observe
import Proof.Recursive.ReadBack

/-!
# Importing the observed broadcast

The complete transfer, including both physical endpoints and the selected
carrier, is read from its actual flow ID. At each relay the singleton
inbound ID in that row selects the exact typed predecessor. At each root
the single ACK refers to the initial timer.
-/

namespace BroadcastWitness

open Aeneas Aeneas.Std BroadcastSpec BroadcastProof
open RecursiveWitness (roleLookup)

section

variable {p : Profile} {e : Edge} {hosts : List Nat} {rows : List Row} {entry : Nat → Waits}

private def tagOf (t : RustBroadcast.image.RendezvousStage) : RustRecursive.image.RendezvousStage :=
  { task := t.task, slots := t.slots, consumes := t.consumes
    connection := t.connection, chunk := t.chunk }

private def record (s : Stage) : RecursiveProof.Stage :=
  { collective_id := s.collective_id, algorithm := s.algorithm, channel := s.channel
    group_size := s.group_size, declared_total_bytes := s.declared_total_bytes
    rank := s.rank, phase := s.phase, step := s.step
    chunk_policy := s.chunk_policy, channel_policy := s.channel_policy
    chunk_offset_bytes := s.chunk_offset_bytes, chunk_bytes := s.chunk_bytes
    rendezvous := s.rendezvous.map tagOf }

private theorem record_injective : Function.Injective record := by
  intro x y same
  have tags : x.rendezvous = y.rendezvous := by
    have eq : x.rendezvous.map tagOf = y.rendezvous.map tagOf :=
      congrArg RustRecursive.image.CollectiveStageIdentity.rendezvous same
    apply Option.map_injective _ eq
    intro a b h
    cases a; cases b; cases h; rfl
  cases x; cases y; cases tags; cases same; rfl

def roleOf (s : Stage) : List Nat := RecursiveWitness.roleOf (record s)

theorem roleOf_injective : Function.Injective roleOf :=
  RecursiveWitness.roleOf_injective.comp record_injective

theorem observed_role (h : p.valid = true) (he : e ∈ edges p)
    (hosts : List Nat) (entry : Nat → Waits) :
    (sent p hosts entry e).role = roleOf (stageOf p 0#u64 e) := by
  have m := stageOf_matches h he 0#u64
  simp only [sent,transfer,roleOf,record,RecursiveWitness.roleOf,m.size,m.total,m.rank,m.step,m.channel,m.offset,m.bytes]
  rfl

/-- The witness numbers its collective first. In that layout each
ordered-index position is exactly the corresponding raw flow ID. -/
theorem indexed_lookup (h : p.valid = true) (he : e ∈ edges p) (hosts : List Nat) :
    let a := indexedRows p hosts 0#u64 false 1#u32
    ((List.range a.channels.val).flatMap a.cols)[flowId p e]? =
      some (indexed p hosts 0#u64 false 1#u32 e) := by
  have bound := channel_bound h
  have ordered : (List.range p.rings.length).flatMap
      (fun k => (channelRows p k).map (indexed p hosts 0#u64 false 1#u32)) =
      (edges p).map (indexed p hosts 0#u64 false 1#u32) := by
    rw [edges,List.map_flatMap]; rfl
  have lt := List.idxOf_lt_length_of_mem he
  simp only [indexedRows,word64_val (by omega : p.rings.length < 2^64),ordered,
    flowId,List.getElem?_map,List.getElem?_eq_getElem lt,List.getElem_idxOf lt,Option.map_some]

def projected (x : IndexedRow) (key : Nat) (w : Waits) : Row :=
  let route := x.transport.isSome.toNat
  let size := x.bytes.val
  let carrier := match x.transport with
    | some roce => [roce.toNat,size,500]
    | none => [3,size,1,HierarchyWitness.lane size]
  ⟨roleOf x.stage,
    [key,x.source.val,x.target.val,x.source.val,x.target.val,0,0,route],
    carrier,w.1,w.2.1,[w.2.2,0,0,0]⟩

theorem projected_eq (h : p.valid = true) (he : e ∈ edges p)
    (size : hosts.length = p.ranks) (bounded : Dense hosts) :
    projected (indexed p hosts 0#u64 false 1#u32 e) (flowId p e)
      (waits p e (entry (hosts.getD e.rank 0))) = sent p hosts entry e := by
  have bv : (word64 (e.chunk p).2).val = (e.chunk p).2 := (stageOf_matches h he 0#u64).bytes
  simp only [projected,indexed,host_val size bounded (mem_edges.mp he).2.1,
    host_val size bounded (target_lt h he),bv]
  rw [← observed_role h he hosts entry]
  cases route : hosts.getD e.rank 0 / 2 != hosts.getD (e.target p) 0 / 2 <;>
    simp only [sent,transfer,route,Bool.false_eq_true,↓reduceIte] <;> rfl

def TransferRead (rows : List Row) (p : Profile) (hosts : List Nat) (entry : Nat → Waits)
    (e : Edge) : Prop :=
  let x := indexed p hosts 0#u64 false 1#u32 e
  let a := indexedRows p hosts 0#u64 false 1#u32
  ((List.range a.channels.val).flatMap a.cols)[flowId p e]? = some x ∧
  ∃ raw, rows[flowId p e]? = some raw ∧
    raw = projected x (flowId p e) (waits p e (entry (hosts.getD e.rank 0))) ∧
    raw.acks.length = x.localCount.val ∧ roleLookup rows raw.inbound = x.inbound.map roleOf ∧
    (e.wait p = none → raw.acks = [8] ∧ raw.inbound = []) ∧
    ∀ prior, e.wait p = some prior → raw.acks = [] ∧ raw.inbound = [flowId p prior]

theorem transfer_read (table : Table rows p hosts entry) (h : p.valid = true)
    (size : hosts.length = p.ranks) (bounded : Dense hosts)
    (begin : entry (hosts.getD p.root 0) = ([8],[],0))
    (he : e ∈ edges p) : TransferRead rows p hosts entry e := by
  refine ⟨indexed_lookup h he hosts,_,table e he,(projected_eq h he size bounded).symm,?_⟩
  cases wait : e.wait p with
  | none =>
    have root : e.rank = p.root := received_none.mp wait
    rw [List.getD_eq_getElem?_getD] at begin
    simp [sent,transfer,waits,wait,indexed,root,begin,roleLookup]
  | some prior =>
    have mem := wait_mem h he wait
    simp [sent,transfer,waits,wait,indexed,roleLookup,table prior mem]
    exact observed_role h mem hosts entry

theorem roleLookup_unique {ids : List Nat} {x y : Stage}
    (hx : roleLookup rows ids = some (roleOf x)) (hy : roleLookup rows ids = some (roleOf y)) :
    x = y := roleOf_injective (Option.some.inj (hx.symm.trans hy))

end

structure Rechecked (x : Capture) : Prop where
  index : BroadcastProof.Table (indexedRows p hosts 0#u64 false 1#u32)
  checked : Checked (indexedRows p hosts 0#u64 false 1#u32)
  schedule : Schedule (indexedRows p hosts 0#u64 false 1#u32) p
  observed : ∀ e ∈ edges p, TransferRead x.rows p hosts enter e
  result : ∀ k < p.rings.length, ∀ r < p.ranks, BroadcastSpec.result p k r = some p.root

theorem rechecked : Rechecked captured := by
  have size : hosts.length = p.ranks := rfl
  have bounded : Dense hosts := by simp [Dense,hosts]
  have index := indexed_table (id := 0#u64) (fabric := false) (entryCount := 1#u32)
    valid size bounded
  have schedule := indexed_schedule (id := 0#u64) (fabric := false) (entryCount := 1#u32)
    valid (by decide) size bounded (by decide)
  exact ⟨index,schedule.checked index,schedule,fun _ he => transfer_read table valid
      size bounded rfl he,fun _ hk _ hr => result_eq valid hk hr⟩

end BroadcastWitness
