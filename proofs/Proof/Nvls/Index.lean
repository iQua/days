import Proof.Nvls.Inverse

/-!
# NVLS at the import boundary

The runtime's ordered maps are represented by their keys, the flow IDs
returned for keys, and the stage records read at those IDs. A missing
lookup fails the membership or key check. The index includes precisely
the current collective's wires and the singleton timers in its ID range.
The common stage checks establish increasing wait runs and actual byte
totals. No coverage, head sequence, permutation or fan-in property is
assumed of the index.
-/

namespace NvlsProof

open Aeneas Aeneas.Std Result Protocols RustNvls NvlsSpec

inductive Kind where
  | wire (s : Stage)
  | timer (id : U64) (rank size : U32) (duration : U64)

structure IndexedRow where
  kind : Kind
  source : U64
  target : U64
  acks : List Nat
  inbound : List Nat
  required : Nat
  lane : U64
  lead : U64

abbrev Waits := List Nat × List Nat × Nat

def requiredWaits (p : Profile) (fid : Action → Nat) (e : Action) (entry : Waits) : Waits :=
  let w := if e.entry then entry else ([],[],0)
  (w.1 ++ e.localWaits.map fid, w.2.1 ++ (e.inbound p).map fid, w.2.2 + payload p (e.inbound p))

structure HasWaits (x : IndexedRow) (w : Waits) : Prop where
  acks : x.acks.Perm w.1
  inbound : x.inbound.Perm w.2.1
  required : x.required = w.2.2

/-- The projected compiler record. The source and target are physical
host IDs. Entry lists are allowed in declaration order because the
common pass sorts each resolved run. -/
structure SourceRow (p : Profile) (a : Rail) (hosts : List Nat) (enter : Nat → Waits)
    (fid : Action → Nat) (id : U64) (width : U32) (e : Action) (x : IndexedRow) : Prop where
  source : x.source.val = hosts.getD (e.source p) 0
  target : x.target.val = hosts.getD (e.target p) 0
  role : x.kind = if e.isTimer then
      .timer (word64 (timerId id.val e.index)) 0#u32 1#u32 (word64 (p.duration a e.index))
    else .wire (stageOf p id width e)
  service : e.isTimer = false → 0 < x.lane.val ∧ 0 < x.lead.val ∧
    x.lane.val + x.lead.val = a.service (p.range e.index).2
  waits : HasWaits x (requiredWaits p fid e (enter x.source.val))

structure Index where
  id : U64
  n : U32
  total : U64
  k : U64
  width : U32
  previous : U32
  gpus : U64
  first : U64
  samples : Slice U32
  slots : Slice U32
  hosts : Slice U64
  ids : List Nat
  fid : Action → Nat
  read : Nat → IndexedRow
  enter : Nat → Waits
  delay : Nat → U64
  duration : Nat → Nat → U64

def Index.row (a : Index) (e : Action) := a.read (a.fid e)
def Index.observed (a : Index) := a.samples.val.map (·.val)
def Index.hostList (a : Index) := a.hosts.val.map (·.val)
def Index.host (a : Index) (r : Nat) := a.hosts.val.getD r 0#u64
def Index.size (a : Index) (i : Nat) :=
  match (a.read i).kind with
  | .wire s => s.chunk_bytes.val
  | .timer .. => 0

/-- For structural checks, d fills the reduction latency field in the
recovered profile. Separate timing checks recover this latency from
direct link rates and the private timer charges. -/
def Index.reconstructed (a : Index) (d : U64) : Profile :=
  ⟨a.n.val,a.total.val,a.slots.val.map (·.val),a.first.val,d.val⟩

def Index.internal (a : Index) (ids : List Nat) := ids.filter (· ∈ a.ids)
def Index.external (a : Index) (ids : List Nat) := ids.filter (· ∉ a.ids)

/-- Common flow-index and stage-run contracts. Values from the ordered
map are carried here as read-only observations. The length equality is
the sum of the per-channel counts and the size of the private ID range. -/
structure Table (a : Index) : Prop where
  distinct : a.ids.Nodup
  bounds : ∀ i ∈ a.ids, i < 2^64
  ackBound : ∀ i ∈ a.ids, ∀ j ∈ (a.read i).acks, j < 2^64
  increasing : ∀ i ∈ a.ids, (a.read i).acks.Pairwise (· < ·) ∧
      (a.read i).inbound.Pairwise (· < ·)
  run : ∀ i ∈ a.ids, (a.read i).inbound.length < 2^32
  bytes : ∀ i ∈ a.ids, (a.read i).required = ((a.read i).inbound.map a.size).sum
  external : ∀ i ∈ a.ids, let x := a.read i
    (a.enter x.source.val).2.2 = ((a.enter x.source.val).2.1.map a.size).sum

/-- Conditions on the measured lengths and the actual head sample.
The first broadcast lookup in each interval supplies its rank. Only
stripe zero supplies a proposed width. -/
def Sampled (a : Index) : Prop :=
  a.observed.length = a.k.val ∧ ∀ j < a.k.val,
    ∃ i ∈ a.ids, ∃ s : Stage, (a.read i).kind = .wire s ∧ s.phase = .Broadcast ∧
      s.channel.val = channel a.width.val j ∧ s.rank.val = a.observed[j]! ∧
      (j = 0 → s.chunk_bytes = a.first)

def Index.counts (a : Index) : Bool :=
  a.ids.length == a.k.val * (2*a.n.val - 1)

/-- Executable decisions at the entry to the validator. Channel counts
include all wires and the singleton timer for each stripe. -/
structure HeaderPass (a : Index) : Prop where
  judge : validate.nvls.judge (a.id,a.n,a.total) a.k a.counts a.width a.previous a.gpus = ok true
  sampled : Sampled a
  period : ∃ m, validate.nvls.period a.samples = ok m ∧ a.slots.val = a.samples.val.take m.val
  distinct : nvls.distinct a.slots a.n = ok true
  shape : validate.nvls.shape a.total (word32 a.slots.length) a.first (word32 a.k.val) = ok true
  length : a.hostList.length = a.n.val
  unique : a.hostList.Nodup
  dense : ∀ x ∈ a.hostList, x < a.gpus.val
  placed : nvls.placed a.hosts a.width = ok true

structure Shape (a : Index) (p : Profile) : Prop where
  valid : p.valid = true
  ranks : p.ranks = a.n.val
  total : p.total = a.total.val
  stripes : p.stripes = a.k.val
  heads : p.heads = a.slots.val.map (·.val)
  chunk : p.chunk = a.first.val
  dimensions : Dimensions a.id.val a.n.val a.total.val a.k.val a.counts
    a.width.val a.previous.val a.gpus.val
  sampled : Sampled a
  period : Period a.observed p.heads.length
  slots : a.observed.take p.heads.length = p.heads
  length : a.hostList.length = p.ranks
  unique : a.hostList.Nodup
  dense : ∀ x ∈ a.hostList, x < a.gpus.val
  placed : placed a.hostList a.width.val = true

variable {a : Index} {p : Profile} {d : U64}

theorem Shape.headsLength (s : Shape a p) : a.slots.length = p.heads.length := by
  rw [s.heads,List.length_map]

theorem Shape.groupBound (s : Shape a p) : a.id.val < 2^30 := s.dimensions.1

theorem Shape.widthBound (s : Shape a p) : a.width.val + p.stripes ≤ 2^32 := by
  rw [s.stripes]
  exact s.dimensions.2.2.2.2.2.2.2.2.2.2.1

theorem Shape.size (s : Shape a p) : a.ids.length = p.actions.length := by
  have counts := s.dimensions.2.2.2.2.2.2.1
  rw [Index.counts,beq_iff_eq] at counts
  rw [actions_length s.valid,s.stripes,s.ranks,counts]

theorem Shape.hostBound (s : Shape a p) {r : Nat} (hr : r < p.ranks) :
    (a.host r).val < a.gpus.val ∧ a.gpus.val < 2^32 := by
  have len := s.length
  rw [Index.hostList,List.length_map] at len
  have hit : r < a.hosts.val.length := by omega
  rw [Index.host,List.getD_eq_getElem _ _ hit]
  exact ⟨s.dense _ (List.mem_map_of_mem (List.getElem_mem hit)),s.dimensions.2.1⟩

theorem Shape.recovered (s : Shape a p) (hd : d.val = p.reduceNs) :
    a.reconstructed d = p := by
  rw [Index.reconstructed,← s.ranks,← s.total,← s.heads,← s.chunk,hd]


theorem Shape.headBound (s : Shape a p) : p.heads.length < 2^32 :=
  Nat.lt_of_le_of_lt (limits s.valid).2.2.2.2.2.1 (rank_bound s.valid)

theorem HeaderPass.reconstruct (g : HeaderPass a) (hd : 0 < d.val) :
    Shape a (a.reconstructed d) := by
  have dim := (judge_iff ..).mp g.judge
  obtain ⟨_,_,lo,ht,hk,bk,_,cap,_⟩ := dim
  have sampleLen : a.samples.length = a.k.val := by
    rw [← g.sampled.1,Index.observed,List.length_map]
  obtain ⟨m,run,first⟩ := period_refines a.samples (by rw [sampleLen]; exact hk)
  change Period a.observed m.val at first
  obtain ⟨i,ri,slot⟩ := g.period
  rw [run,Result.ok.injEq] at ri
  subst i
  have hs : (a.reconstructed d).heads = a.observed.take m.val := by
    rw [Index.reconstructed,slot,List.map_take]
    rfl
  have len : (a.reconstructed d).heads.length = m.val := by
    rw [hs,List.length_take,Nat.min_eq_left first.bound]
  have short : a.slots.length = m.val := by
    rw [← len,Index.reconstructed,List.length_map]
  have maxSlots := first.bound
  rw [g.sampled.1] at maxSlots
  have chk := g.shape
  rw [shape_refines,Result.ok.injEq,decide_eq_true_eq,short,word32_val (by omega),
    word32_val bk] at chk
  have validSlots := g.distinct
  simp only [distinct_refines,Result.ok.injEq,Bool.and_eq_true,decide_eq_true_eq,
    List.all_eq_true] at validSlots
  have size := validSlots.1.length_le_of_subset
    (l₂ := List.range a.n.val) (fun {r} hr => List.mem_range.mpr (validSlots.2 r hr))
  rw [List.length_range] at size
  have eq : (a.reconstructed d).stripes = a.k.val := by
    rw [Profile.stripes,len]
    exact chk.2.2
  have hosts := g.placed
  rw [placed_refines,Result.ok.injEq,Bool.and_eq_true] at hosts
  refine ⟨(valid_iff _).mpr ⟨(fits_iff ..).mpr ?_,validSlots⟩,rfl,rfl,eq,rfl,rfl,
    (judge_iff ..).mp g.judge,g.sampled,by rw [len]; exact first,by rw [len]; exact hs.symm,g.length,g.unique,
    g.dense,hosts.2⟩
  refine ⟨lo,?_,ht,?_,by rw [len];exact chk.1,size,chk.2.1,?_,hd,?_,?_⟩
  · change a.n.val < 2^32
    scalar_tac
  · change a.total.val < 2^64
    scalar_tac
  · change a.first.val < 2^64
    scalar_tac
  · change d.val < 2^64
    scalar_tac
  · change (a.reconstructed d).stripes * (2 * a.n.val - 1) < 2^32
    rwa [eq]

theorem Shape.checked (s : Shape a p) : HeaderPass a := by
  have rank := ranks_two s.valid
  have len : a.samples.length = p.stripes := by
    rw [s.stripes,← s.sampled.1,Index.observed,List.length_map]
  refine ⟨(judge_iff ..).mpr s.dimensions,s.sampled,?_,?_,?_,
    s.ranks ▸ s.length,s.unique,s.dense,?_⟩
  · obtain ⟨m,run,first⟩ := period_refines a.samples (by rw [len]; exact stripes_pos s.valid)
    refine ⟨m,run,?_⟩
    apply (List.map_injective_iff (f := fun x : U32 => x.val)).mpr
      (fun _ _ => UScalar.eq_of_val_eq)
    rw [List.map_take,first.unique s.period,← s.heads]
    exact s.slots.symm
  · obtain ⟨_,nodup,all⟩ := (valid_iff _).mp s.valid
    simp only [distinct_refines,Result.ok.injEq,Bool.and_eq_true,decide_eq_true_eq,
      List.all_eq_true,← s.heads,← s.ranks]
    exact ⟨nodup,all⟩
  · rw [shape_refines,Result.ok.injEq,decide_eq_true_eq,s.headsLength,word32_val s.headBound,
      ← s.stripes,word32_val (by have := stripes_bound s.valid; omega),← s.total,← s.chunk]
    exact ⟨heads_pos s.valid,chunk_pos s.valid,rfl⟩
  · have hosts := s.length
    rw [Index.hostList,List.length_map] at hosts
    have nonempty : !a.hosts.val.isEmpty = true := by
      simpa using List.ne_nil_of_length_pos (show 0 < a.hosts.val.length by omega)
    rw [placed_refines,Result.ok.injEq,Bool.and_eq_true]
    exact ⟨nonempty,s.placed⟩

theorem header_iff (hd : 0 < d.val) :
    HeaderPass a ↔ Shape a (a.reconstructed d) :=
  ⟨fun hp => hp.reconstruct hd,Shape.checked⟩

end NvlsProof
