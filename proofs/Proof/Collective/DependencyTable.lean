import Proof.Collective.Entry
import Proof.Collective.Plan
import Proof.Collective.Witness

/-! A group table for the dependency fixture. The captured rows are in (kind, ID) order.
A key uses the actual hosts, parents and chunk policy. Transport fields play no part in
the entry walk. The two seeded shapes come from `tests/fixtures/dependency_witness.toml`. -/

namespace DependencyWitness

open Aeneas Aeneas.Std Result Protocols RustEndpoints CollectiveProof DependencySpec CollectiveSpec
open CollectiveWitness (w64 w32 w8 vec usize_ge plainTraffic rustAlgorithm algorithmOf)

/-- One captured stage group: name, hosts in rank order, `after` names, and for a collective its
algorithm (AllGather, ReduceScatter, all-reduce, all-to-all, send/recv from 0), size, chunk
policy (EqualRemainderLast, UniformFloor, seeded from 0), channel rings and pair sizes. -/
structure GroupRow where
  label : String
  hosts : List Nat
  after : List String
  compute : Bool
  algorithm : Nat
  total : Nat
  chunk : Nat
  channels : List (List Nat)
  pairs : List Nat
  deriving Repr, DecidableEq

def chunkOf : Nat → Chunk
  | 0 => .equalRemainderLast
  | 1 => .uniformFloor
  | _ => .seeded

def collectiveOf (g : GroupRow) : Collective :=
  ⟨algorithmOf g.algorithm, g.hosts.length, g.total, chunkOf g.chunk, g.channels, g.pairs⟩

/-- The specification group a captured row is. -/
def groupOf (g : GroupRow) : Group :=
  ⟨g.label, g.hosts, g.after, if g.compute then .compute else .collective (collectiveOf g)⟩

/-- The table gives the full slice back in the many-name case. -/
def names : Option scenario.compile.AfterGroups → Slice String
  | none => Slice.from [] (by simp)
  | some (.One s) => Slice.from [s] (by have := usize_ge; simp; omega)
  | some (.Many sl) => sl

def afterOf : List String → Option scenario.compile.AfterGroups
  | [] => none
  | [s] => some (.One s)
  | xs => some (.Many (alloc.vec.Vec.deref (vec xs)))

/-- Sort any rank table by host, preserving each original rank. -/
def sorted (t : alloc.vec.Vec (U64 × U32)) : alloc.vec.Vec (U64 × U32) :=
  alloc.vec.Vec.from (t.val.mergeSort (fun a b => decide (a.1.val ≤ b.1.val)))
    (by rw [List.length_mergeSort]; exact t.property)

/-- In addition to the permutation required by `TablesOk`, hosts are nondecreasing. -/
theorem sorted_hosts (t : alloc.vec.Vec (U64 × U32)) :
    (sorted t).val.Pairwise (fun a b => a.1.val ≤ b.1.val) := by
  simpa [sorted] using List.pairwise_mergeSort
    (le := fun a b : U64 × U32 => decide (a.1.val ≤ b.1.val))
    (by simp only [decide_eq_true_eq]; exact fun _ _ _ => Nat.le_trans)
    (by simp only [Bool.or_eq_true, decide_eq_true_eq]; exact fun _ _ => Nat.le_total _ _) t.val

/-- First matching host, with an index bounded by the input slice. -/
def search (sl : Slice (U64 × U32)) (h : U64) : Option Usize :=
  let i := sl.val.findIdx (fun p => decide (p.1 = h))
  if hi : i < sl.val.length then some (UScalar.ofNatCore i (by have := sl.property; scalar_tac))
  else none

theorem search_ok (sl : Slice (U64 × U32)) (h : U64) :
    (search sl h = none ↔ ∀ p ∈ sl.val, p.1 ≠ h) ∧
    ∀ pos : Usize, search sl h = some pos →
      ∃ hp : pos.val < sl.val.length, (sl.val[pos.val]'hp).1 = h := by
  unfold search
  dsimp only
  split
  · next hi =>
    have hm := List.findIdx_getElem (w := hi)
    simp only [decide_eq_true_eq] at hm
    refine ⟨iff_of_false (by simp) (fun hn => hn _ (List.getElem_mem hi) hm), ?_⟩
    rintro pos hpos
    cases hpos
    simp only [UScalar.ofNatCore_val_eq]
    exact ⟨hi, hm⟩
  · next hi =>
    simp only [List.findIdx_lt_length, decide_eq_true_eq] at hi
    exact ⟨⟨fun _ p hp he => hi ⟨p, hp, he⟩, fun _ => rfl⟩, fun _ ho => by cases ho⟩

/-- IDs are positions within a kind, so compute 0 and collective 0 can coexist. -/
def ordinal (rows : List GroupRow) (nm : String) : U64 :=
  let compute := ((find (rows.map groupOf) nm).map Group.isCompute).getD false
  w64 (((rows.filter (fun r => r.compute == compute)).map (·.label)).idxOf nm)

def matrix (id : Nat) : days_executor.seeded_matrix.SeededAllToAll where
  seed := w64 9
  matrix := w64 id
  group := w64 0
  transpose := false
  experts := w64 4
  topk := w64 1
  tokens := w64 2
  bytes_per_copy := w64 700
  skew := .Uniform

/-- The dependency-relevant fields of the fixture's five collective keys. -/
def collectiveKey (r : GroupRow) : CollectiveProof.Key where
  issue_order := w32 0
  algorithm := rustAlgorithm r.algorithm
  flow_count := w64 r.hosts.length
  sources := vec (r.hosts.map w64)
  sinks := if r.algorithm < 3 then vec ((r.hosts.rotateLeft 1).map w64) else vec []
  priority := w8 0
  traffic :=
    let roce := r.label = "ar" ∨ r.chunk = 2
    { plainTraffic r.total with
      kind := if roce then .Roce (w64 0) else .Tcp .Reno false
      interval_ns := w64 (if roce then 500 else 1) }
  «name» := some r.label
  after := afterOf r.after
  shape := if r.chunk = 2 then
    some (.Seeded (matrix (if r.label = "d1" then 1 else 2)))
    else none
  rendezvous := none
  chunk := match r.chunk with
    | 0 => .EqualRemainderLast
    | 1 => .UniformFloor
    | _ => .Seeded

def layoutOf (r : GroupRow) : Layout where
  rings := vec []
  positions := vec []
  pair_bytes := vec (r.pairs.map w64)

def table : scenario.compile.entries.Groups (List GroupRow) where
  names _ a := ok (names a)
  lists _ sl nm := ok (decide (nm ∈ sl.val))
  group rows nm :=
    match find (rows.map groupOf) nm with
    | none => fail .panic
    | some q => ok (if q.isCompute then .Compute (ordinal rows nm) else .Collective (ordinal rows nm))
  hosts rows nm :=
    match find (rows.map groupOf) nm with
    | none => fail .panic
    | some q => ok (alloc.vec.Vec.deref (vec (q.hosts.map w64)))
  sorted _ t := ok (sorted t)
  search _ sl h := ok (search sl h)
  collective rows id :=
    match (rows.filter (fun r => !r.compute))[id.val]? with
    | none => fail .panic
    | some r => ok (collectiveKey r, layoutOf r)

/-- All rank tables have a permutation and an exact host search. The finite host facts
below check the conversion of the fixture's host lists to machine words. -/
theorem tables_ok (rows : List GroupRow) (hu : ((rows.map groupOf).map (·.name)).Nodup)
    (hv : ∀ q ∈ rows.map groupOf, ulist (vec (q.hosts.map w64)).val = q.hosts ∧
      (vec (q.hosts.map w64)).val.length < 2 ^ 32) :
    TablesOk table rows (fun nm => ∃ q ∈ rows.map groupOf, q.name = nm)
      (hostsOf (rows.map groupOf)) := by
  constructor
  · rintro _ ⟨q, hq, rfl⟩
    refine ⟨alloc.vec.Vec.deref (vec (q.hosts.map w64)), ?_⟩
    simp only [table, hostsOf, find_self hu hq, true_and]
    simpa using hv q hq
  · intro t
    refine ⟨sorted t, rfl, ?_, fun h => ⟨_, rfl, ?_⟩⟩
    · simpa [sorted] using List.mergeSort_perm t.val (fun a b => decide (a.1.val ≤ b.1.val))
    · simpa using search_ok (alloc.vec.Vec.deref (sorted t)) h

/-- Each fixture collective uses the implicit rank ring. The admission theorem provides
the word and stage bounds. The layout's pair bytes are checked separately from ring agreement. -/
theorem coll_ok_of (r : GroupRow)
    (hspec : collectiveOf r = specOf (collectiveKey r) (w64 r.total).val r.pairs)
    (hadm : admits (collectiveOf r)) (hsmall : (collectiveKey r).flow_count.val ≤ 4)
    (hlen : (collectiveKey r).sources.length = (collectiveKey r).flow_count.val)
    (hch : channelsOf (collectiveKey r) = [])
    (hhosts : ulist (collectiveKey r).sources.val = r.hosts)
    (ha : afterNamesOf (collectiveKey r).after = r.after)
    (hpairs : AllToAllProof.vals (alloc.vec.Vec.deref (layoutOf r).pair_bytes) = r.pairs)
    (hstd : (collectiveOf r).algorithm.standard = true) :
    CollOk (groupOf r) (collectiveOf r) (collectiveKey r) (layoutOf r) (w64 r.total) := by
  refine ⟨admitted_of_admits _ _ r.pairs rfl (hspec ▸ hadm) (by omega) hlen (by simp [hch])
    ((Nat.mul_le_mul hsmall hsmall).trans (le_trans (by decide) usize_ge)), hspec, ?_, hhosts, ha,
    fun _ => hpairs, hadm.2.2.2.2.2.2.2.1, fun h => by rw [h] at hstd; contradiction,
    fun _ h => by rw [h] at hstd; contradiction, fun h => by rw [h] at hstd; contradiction,
    fun h => by rw [h] at hstd; contradiction, fun h => by rw [h] at hstd; contradiction⟩
  rw [hspec]
  exact identity_agrees _ _ _ hch _ rfl rfl

end DependencyWitness
