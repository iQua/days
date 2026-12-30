import Proof.Recursive.Cover
import Proof.Recursive.Data
import Proof.Recursive.Capture

namespace RecursiveWitness

open Aeneas Aeneas.Std RecursiveSpec RecursiveProof

/-!
# Rechecking the observed transfer rows

Reconstruct a typed stage at every relative index. Project it back to the
observed absolute flow ID, using the extracted discriminants. For a
non-entry, resolve each singleton predecessor ID in the complete observation
and compare the entire preceding role. Entry gates are external to this
checker and handled separately by the capture and release proofs.
-/

variable {p : Profile} {e : Edge} {id : U64} {hosts : List Nat} {fabric : Bool}
  {rows : List Row} {base : Nat} {entry : Nat → Waits}

/-- The captured schedules use ordinary messages. A tagged row has extra
fields so it cannot compare equal to one of those messages. -/
private def taskFields : Option RustRecursive.image.RendezvousStage → List Nat
  | none => []
  | some t => [(read_discriminant t.task).val, t.slots.val, t.consumes.toNat,
      t.connection.val, t.chunk.val]

private theorem taskFields_eq (x y : Option RustRecursive.image.RendezvousStage) :
    taskFields x = taskFields y ↔ x = y := by
  have task (a b : RustTime.image.RendezvousTask) :
      (read_discriminant a).val = (read_discriminant b).val ↔ a = b := by
    cases a <;> cases b <;> simp only [reduceCtorEq, iff_false] <;> decide
  have flag (a b : Bool) : a.toNat = b.toNat ↔ a = b := by cases a <;> cases b <;> decide
  rcases x with _ | ⟨⟨_, _, _, _, _⟩⟩ <;> rcases y with _ | ⟨⟨_, _, _, _, _⟩⟩ <;>
    simp only [taskFields, reduceCtorEq, List.cons.injEq, Option.some.injEq, task, flag,
      RustRecursive.image.RendezvousStage.mk.injEq, UScalar.eq_equiv, and_true]

/-- All fields of a typed collective identity in the observation's order. -/
def roleOf (s : Stage) : List Nat :=
  [0,s.collective_id.val,s.group_size.val,s.rank.val,(read_discriminant s.algorithm).val,
    s.declared_total_bytes.val,(read_discriminant s.phase).val,s.channel.val,s.step.val,
    (read_discriminant s.chunk_policy).val,(read_discriminant s.channel_policy).val,
    s.chunk_offset_bytes.val,s.chunk_bytes.val] ++ taskFields s.rendezvous

def indexed (p : Profile) (hosts : List Nat) (id : U64) (fabric : Bool) (e : Edge) : IndexedRow :=
  ⟨stageOf p id e,word64 (hosts.getD e.rank 0),word64 (hosts.getD (e.target p) 0),
    word32 (e.target p),word64 (e.chunk p).2,some fabric,
    (e.waits p).map (fun ab => stageOf p id ab.1),
    (e.waits p).map (fun ab => stageOf p id ab.2)⟩

def indexedRows (p : Profile) (hosts : List Nat) (id : U64) (fabric : Bool) : List IndexedRow :=
  (edges p).map (indexed p hosts id fabric)

private theorem rank_small (h : p.fits = true) (he : e ∈ edges p) : e.target p < 2^32 :=
  (target_lt h he).trans ((fits_iff p).mp h).2.1

theorem indexed_edge (h : p.fits = true) (he : e ∈ edges p) :
    (indexed p hosts id fabric e).edge = e := (stageOf_matches h he id).decoded

theorem indexed_matches (h : p.fits = true) (he : e ∈ edges p) :
    Matching p id (indexed p hosts id fabric e) := by
  constructor
  · rw [indexed_edge h he]
    exact stageOf_matches h he id
  · rw [indexed_edge h he]
    exact word32_val (rank_small h he)
  · intro a b hw
    rw [indexed_edge h he] at hw
    obtain ⟨ha,hb,_⟩ := waits_decrease h he hw
    exact ⟨stageOf p id a,stageOf p id b,by simp [indexed,hw],by simp [indexed,hw],
      (stageOf_matches h ha id).position,(stageOf_matches h hb id).position⟩

private theorem indexed_all (h : p.fits = true) :
    ∀ x ∈ indexedRows p hosts id fabric, Matching p id x := by
  intro x hx
  obtain ⟨e,he,rfl⟩ := List.mem_map.mp hx
  exact indexed_matches h he

theorem indexed_order (h : p.fits = true) :
    (indexedRows p hosts id fabric).map IndexedRow.edge = edges p := by
  rw [indexedRows,List.map_map]
  exact List.map_congr_left (g := fun x => x) (fun e he => indexed_edge h he) |>.trans (List.map_id _)

private theorem same_key {x y : IndexedRow} (eq : x.key = y.key) : x.edge = y.edge := by
  simp only [IndexedRow.key, Prod.mk.injEq] at eq
  simp only [IndexedRow.edge,importedEdge,eq.2.1,eq.2.2.2.1,eq.2.2.2.2]

theorem indexed_table (h : p.fits = true) :
    RecursiveProof.Table p id (word32 p.ranks) (word64 p.total) (word64 p.count)
      (indexedRows p hosts id fabric) := by
  obtain ⟨_,n,_,_,t,_,c⟩ := (fits_iff p).mp h
  refine ⟨word32_val n,word64_val t,?_,?_,?_,?_⟩
  · rw [word64_val (by omega : p.count < 2^64),indexedRows,List.length_map,edges_length]
  · rw [indexedRows,List.map_map]
    apply List.Nodup.map_on _ (edges_nodup p)
    intro x hx y hy eq
    have dec := same_key (x := indexed p hosts id fabric x) (y := indexed p hosts id fabric y) eq
    rwa [indexed_edge h hx,indexed_edge h hy] at dec
  · exact fun x hx => (indexed_all h x hx).row.toRowBounds
  · intro x hx
    obtain ⟨e,_,rfl⟩ := List.mem_map.mp hx
    rfl

private theorem host_val (size : hosts.length = p.ranks) (bounded : ∀ n ∈ hosts, n < 2^64)
    {r : Nat} (hr : r < p.ranks) : (word64 (hosts.getD r 0)).val = hosts.getD r 0 := by
  apply word64_val
  rw [List.getD_eq_getElem _ _ (by omega)]
  exact bounded _ (List.getElem_mem _)

theorem indexed_schedule (h : p.fits = true) (pos : 0 < p.depth)
    (size : hosts.length = p.ranks) (distinct : hosts.Nodup)
    (bounded : ∀ n ∈ hosts, n < 2^64) :
    Schedule p id (indexedRows p hosts id fabric) := by
  have table := indexed_table (id := id) (hosts := hosts) (fabric := fabric) h
  refine ⟨h,pos,by rw [indexed_order h],indexed_all h,?_,?_,?_⟩
  · intro x hx
    rw [table.payload x hx,(indexed_all h x hx).row.bytes]
  · refine ⟨fun r => word64 (hosts.getD r 0),?_,?_⟩
    · intro r t hr ht eq
      have vals := UScalar.val_eq_of_eq eq
      rw [host_val size bounded hr,host_val size bounded ht,
        List.getD_eq_getElem _ _ (by omega),List.getD_eq_getElem _ _ (by omega)] at vals
      exact distinct.getElem_inj_iff.mp vals
    · intro x hx
      obtain ⟨e,he,rfl⟩ := List.mem_map.mp hx
      rw [indexed_edge h he]
      exact ⟨rfl,rfl⟩
  · refine ⟨fabric,fun x hx => ?_⟩
    obtain ⟨e,_,rfl⟩ := List.mem_map.mp hx
    exact .inr rfl

theorem indexed_resolved (h : p.fits = true) : Resolved id (indexedRows p hosts id fabric) := by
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

/-! ## Preserving the actual observation -/

/-- Matching the complete role vector identifies one typed stage. The
four enum comparisons use the discriminants exported by the extraction. -/
theorem roleOf_injective : Function.Injective roleOf := by
  have alg (x y : RustRecursive.image.CollectiveAlgorithm) :
      (read_discriminant x).val = (read_discriminant y).val ↔ x = y := by
    cases x <;> cases y <;> simp only [reduceCtorEq, iff_false] <;> decide
  have ph (x y : RustRecursive.image.CollectivePhase) :
      (read_discriminant x).val = (read_discriminant y).val ↔ x = y := by
    cases x <;> cases y <;> simp only [reduceCtorEq, iff_false] <;> decide
  have ch (x y : RustRecursive.image.CollectiveChannelPolicy) :
      (read_discriminant x).val = (read_discriminant y).val ↔ x = y := by
    cases x <;> cases y <;> simp only [reduceCtorEq, iff_false] <;> decide
  have cp (x y : RustRecursive.image.CollectiveChunkPolicy) :
      (read_discriminant x).val = (read_discriminant y).val ↔ x = y := by
    cases x <;> cases y <;> simp only [reduceCtorEq, iff_false] <;> decide
  intro x y eq
  cases x
  cases y
  simp only [roleOf,List.cons_append,List.nil_append,List.cons.injEq,alg,ph,ch,cp,taskFields_eq] at eq
  simp only [RustRecursive.image.CollectiveStageIdentity.mk.injEq,UScalar.eq_equiv]
  tauto

private theorem observed_role (h : p.fits = true) (he : e ∈ edges p)
    (id : U64) (hosts : List Nat) (kind base : Nat) (entry : Nat → Waits) :
    (sent p hosts id.val kind base entry e).role = roleOf (stageOf p id e) := by
  have m := stageOf_matches h he id
  have alg : (read_discriminant (algorithm p.op)).val = tag p.op := by cases p.op <;> rfl
  have ph : (read_discriminant (phase e.gather)).val = e.gather.toNat := by cases e.gather <;> rfl
  simp only [sent,transfer,roleOf,m.size,m.total,m.rank,m.step,m.offset,m.bytes]
  simp only [stageOf,alg,ph]
  rfl

def roleLookup (rows : List Row) : List Nat → Option (List Nat)
  | [key] => rows[key]?.map Row.role
  | _ => none

def carrierTag : Option Bool → Nat
  | none => 2
  | some tcpOrRoce => tcpOrRoce.toNat

def projected (x : IndexedRow) (key : Nat) (w : Waits) : Row :=
  ⟨roleOf x.stage,
    [key,x.source.val,x.target.val,x.source.val,x.target.val,0,0,1],
    [carrierTag x.transport,x.bytes.val,500],w.1,w.2.1,[w.2.2,0,0,0]⟩

theorem projected_eq (h : p.fits = true) (he : e ∈ edges p)
    (size : hosts.length = p.ranks) (bounded : ∀ n ∈ hosts, n < 2^64) :
    projected (indexed p hosts id fabric e) (flowId p base e)
      (waits p base e (entry (hosts.getD e.rank 0))) =
        sent p hosts id.val fabric.toNat base entry e := by
  have bv : (word64 (e.chunk p).2).val = (e.chunk p).2 := (stageOf_matches h he id).bytes
  simp only [projected,indexed,carrierTag,host_val size bounded (mem_edges.mp he).2.1,
    host_val size bounded (target_lt h he),bv]
  rw [← observed_role h he id hosts fabric.toNat base entry]
  rfl

/-- Resolve each *observed* predecessor ID, then recover its typed stage.
The singleton and role equalities both refer to the complete flow table. -/
def TransferRead (rows : List Row) (p : Profile) (hosts : List Nat) (id : U64) (fabric : Bool)
    (base : Nat) (entry : Nat → Waits) (e : Edge) : Prop :=
  let x := indexed p hosts id fabric e
  ∃ raw, rows[flowId p base e]? = some raw ∧
    raw = projected x (flowId p base e) (waits p base e (entry (hosts.getD e.rank 0))) ∧
    ∀ a b, e.waits p = some (a,b) →
      raw.acks = [flowId p base a] ∧ raw.inbound = [flowId p base b] ∧
      roleLookup rows raw.acks = x.localAck.map roleOf ∧
      roleLookup rows raw.inbound = x.inbound.map roleOf

theorem transfer_read (table : Table rows p hosts id.val fabric.toNat base entry)
    (h : p.fits = true) (size : hosts.length = p.ranks) (bounded : ∀ n ∈ hosts, n < 2^64)
    (he : e ∈ edges p) : TransferRead rows p hosts id fabric base entry e := by
  refine ⟨_,table e he,(projected_eq h he size bounded).symm,?_⟩
  intro a b hw
  obtain ⟨ha,hb,_⟩ := waits_decrease h he hw
  have acks : (sent p hosts id.val fabric.toNat base entry e).acks = [flowId p base a] := by
    simp [sent,transfer,waits,hw,pair]
  have inbound : (sent p hosts id.val fabric.toNat base entry e).inbound = [flowId p base b] := by
    simp [sent,transfer,waits,hw,pair]
  refine ⟨acks,inbound,?_,?_⟩
  · rw [acks,roleLookup,table a ha,Option.map_some,observed_role h ha]
    simp [indexed,hw]
  · rw [inbound,roleLookup,table b hb,Option.map_some,observed_role h hb]
    simp [indexed,hw]

/-- Exact role equality determines these two actual lookups uniquely,
including the IDs, channel, step, declared sizes and chunk fields. -/
theorem roleLookup_unique {ids : List Nat} {x y : Stage}
    (hx : roleLookup rows ids = some (roleOf x)) (hy : roleLookup rows ids = some (roleOf y)) :
    x = y := roleOf_injective (Option.some.inj (hx.symm.trans hy))

structure RecheckedGroup (rows : List Row) (p : Profile) (hosts : List Nat)
    (id : U64) (fabric : Bool) (base : Nat) (entry : Nat → Waits) : Prop where
  index : RecursiveProof.Table p id (word32 p.ranks) (word64 p.total) (word64 p.count)
    (indexedRows p hosts id fabric)
  pass : RecursiveProof.Checked p (word32 p.ranks) (word64 p.total) (word64 p.count)
    (indexedRows p hosts id fabric)
  resolved : Resolved id (indexedRows p hosts id fabric)
  read : ∀ e ∈ edges p, TransferRead rows p hosts id fabric base entry e

theorem recheck_group (table : Table rows p hosts id.val fabric.toNat base entry)
    (h : p.fits = true) (pos : 0 < p.depth) (size : hosts.length = p.ranks)
    (distinct : hosts.Nodup) (bounded : ∀ n ∈ hosts, n < 2^64) :
    RecheckedGroup rows p hosts id fabric base entry := by
  have index := indexed_table (id := id) (fabric := fabric) (hosts := hosts) h
  have schedule := indexed_schedule (id := id) (fabric := fabric) h pos size distinct bounded
  exact ⟨index,(judge_coverage index).mpr schedule,indexed_resolved h,
    fun _ he => transfer_read table h size bounded he⟩

/-- All 96 observed transfers have their typed, validated counterparts.
The remaining 24 rows are compute timers outside these three partitions. -/
structure Rechecked (x : Capture) : Prop where
  global : RecheckedGroup x.rows globalProfile xs 0#u64 false 0 globalEntry
  scatter : RecheckedGroup x.rows shardProfile ys 1#u64 true 48 shardEntry
  gather : RecheckedGroup x.rows gatherProfile ys 2#u64 false 72 gatherEntry
  count : globalProfile.count + shardProfile.count + gatherProfile.count = 96

theorem rechecked : Rechecked captured := by
  constructor
  · apply recheck_group global_table (by decide) (by decide) rfl (by decide)
    simp [xs]
  · apply recheck_group shard_table (by decide) (by decide) rfl (by decide)
    simp [ys]
  · apply recheck_group gather_table (by decide) (by decide) rfl (by decide)
    simp [ys]
  · rfl

/-- An item is the symbolic pair (logical block b, original source i).
These quantify independently, including out-of-range and absent items. -/
structure Correct (x : Capture) : Prop where
  checked : Rechecked x
  allReduce : ∀ r < 8, ∀ b i, output globalProfile r b i ↔ b < 8 ∧ i < 8
  reduceScatter : ∀ r < 8, ∀ b i, output shardProfile r b i ↔ b = r ∧ i < 8
  allGather : ∀ r < 8, ∀ b i, output gatherProfile r b i ↔ b < 8 ∧ i = b

theorem correct : Correct captured :=
  ⟨rechecked,
    fun _ hr => all_reduce_result (p := globalProfile) (by decide) rfl hr,
    fun _ hr => reduce_scatter_result (p := shardProfile) (by decide) rfl hr,
    fun _ hr => all_gather_result (p := gatherProfile) (by decide) rfl hr⟩

end RecursiveWitness
