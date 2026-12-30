import Proof.Trees.Witness
import Proof.Trees.Accounting

/-! Read the witness back through the validator. Both summaries count the
edges actually paired with the compiler's outputs. Reconstruct the rank
and node slices independently of the compiler's branch arrays. -/

namespace TreeWitness

open Aeneas Aeneas.Std Result Protocols RustEndpoints RustTrees
open TreeSpec CollectiveProof TreeProof TreeGroups
open CollectiveWitness (vec w64 w32)
open DependencySpec (Group)

def tally (p : Profile) : List (Nat × Nat) :=
  (List.range p.channels).map fun k => (k, ((edges p).filter (·.channel == k)).length)

def summary : validate.partitions.Summary Profile where
  channels p := ok (w64 (tally p).length)
  contiguous p := ok (decide ((tally p).map Prod.fst = List.range (tally p).length))
  stages p := ok (w64 (edges p).length)
  every_channel p m := ok ((tally p).all fun x => x.2 == m.val)
  every_size p b := ok ((edges p).all fun e => (e.stripe p).2 == b.val)
  owners _ := ok (w64 0)
  copied _ := ok (w64 0)
  every_copy _ _ := ok true
  bounds_of _ _ := ok none

def byRank (q : Group) := (vec (q.hosts.map fun h => some (w64 h))).slice

def hostAt (q : Group) (r : Nat) := w64 q.hosts[r]!

def localMask (p : Profile) := (vec (List.replicate p.ranks false)).slice

def idFn (k : SKey) := (idOf k).val

/-- The byte count of a stage in the two captured groups. -/
def keyBytes : SKey → Nat
  | .Collective id _ (.Message pos) =>
    let p := if id.val = 0 then odd else even
    (CollectiveSpec.block p.total p.channels pos.channel.val).2
  | .Collective _ _ (.Chunk _) | .Compute _ _ => 0

def flowBytes (i : Nat) : Nat := (canonical[i]?.map keyBytes).getD 0

theorem key_bytes :
    (∀ e ∈ edges odd, keyBytes (stageKey oddStamp odd e) = (e.stripe odd).2) ∧
    (∀ e ∈ edges even, keyBytes (stageKey evenStamp even e) = (e.stripe even).2) := by
  decide +kernel

def SizeTable (q : Group) (stamp : Stamp) (p : Profile) : Prop :=
  ∀ e ∈ edges p, Accounted idFn flowBytes (requiredKeys P depth ordOf q stamp p e)
    (gateDemand P depth q p e)

private theorem account {xs : List SKey} {n : Nat} (h : (∀ k ∈ xs, known k) ∧ xs.Nodup ∧
    (xs.map keyBytes).sum = n) : Accounted idFn flowBytes xs n := by
  refine ⟨List.Nodup.map_on (fun a ha b hb eq => id_inj (h.1 a ha) (h.1 b hb) eq) h.2.1, ?_⟩
  rw [List.map_map, ← h.2.2]
  congr 1
  refine List.map_congr_left fun k hk => ?_
  have hit := h.1 k hk
  simp only [Function.comp_apply, idFn, flowBytes, id_index hit, List.getElem?_idxOf hit]
  rfl

private theorem sizeTable {q : Group} {stamp : Stamp} {p : Profile}
    (good : ∀ e ∈ edges p, let xs := requiredKeys P depth ordOf q stamp p e
      (∀ k ∈ xs, known k) ∧ xs.Nodup ∧ (xs.map keyBytes).sum = gateDemand P depth q p e) :
    SizeTable q stamp p := fun e he => account (good e he)

set_option maxHeartbeats 1500000 in
theorem odd_bytes : SizeTable named oddStamp odd := by
  apply sizeTable
  simp only [known_iff]
  decide +kernel

set_option maxHeartbeats 1500000 in
theorem even_bytes : SizeTable anon evenStamp even := by
  apply sizeTable
  simp only [known_iff]
  decide +kernel

def ReadBack (p : Profile) (q : Group) (key : Key) (o : U64) (before after : Flows) : Prop :=
  ∃ heads pair channels ent more,
    SummaryOk summary p (tally p) ∧ ((tally p).map Prod.snd).sum = (edges p).length ∧
    validate.trees.judge summary (w32 p.ranks) (w64 p.total) p = ok (some channels) ∧
    validate.trees.infer_heads (w32 p.ranks) (localMask p) = ok heads ∧
    trees.pair (w32 p.ranks) heads.slice = ok (some pair) ∧
    ImportIndex p pair (byRank q) (localMask p) (hostAt q) ∧
    scenario.compile.identities.collective table P before key (o,0#u64,o) = ok (.Ok after) ∧
    ExactEntries P depth ordOf q p ent ∧
    after.val = before.val ++ more ∧
    List.Forall₂ (Rechecked ids () idFn flowBytes (fun j => j.val.length ≤ 500) P depth ordOf
      q p (stampOf key o 0#u64 o) ent channels pair (byRank q) (localMask p) (hostAt q)) (edges p) more

variable {q : Group} {p : Profile} {key : Key} {c : U32} {bs : alloc.vec.Vec TreeProof.Branch}
  {o S : U64} {before after : Flows}

private theorem readBack (h : Shape p key c bs)
    (nr : (w32 p.ranks).val = p.ranks) (size : (w64 p.total).val = p.total)
    (len : (w64 (tally p).length).val = (tally p).length)
    (sum : ((tally p).map Prod.snd).sum = (edges p).length)
    (pass : validCounts p.ranks p.total (tally p) = true)
    (hl : (localMask p).val.length = p.ranks) (heads : inferred (localMask p) p.ranks = p.heads)
    (a : ∀ r ∈ List.range p.ranks, (byRank q).val[r]? = some (some (hostAt q r)))
    (b : ∀ r ∈ List.range p.ranks, ∀ t ∈ List.range p.ranks, hostAt q r = hostAt q t → r = t)
    (sizes : SizeTable q (stampOf key o 0#u64 o) p)
    (built : Built ids idFn q p key S o before after) : ReadBack p q key o before after := by
  have hs : SummaryOk summary p (tally p) := ⟨⟨_,rfl,len⟩,rfl,fun _ => rfl⟩
  obtain ⟨xs,hj,hx⟩ := judge_refines summary (w32 p.ranks) (w64 p.total) p (tally p) hs
  rw [nr,size,ite_eq_left pass] at hx
  cases xs with
  | none => contradiction
  | some channels =>
    have hc : channels.val = p.channels := by simpa [tally] using hx
    obtain ⟨hh,hi,_,_,yes⟩ := inferred_pair_refines (w32 p.ranks) (localMask p) nr hl heads
    obtain ⟨pair,hp,ok⟩ := yes (pair_admissible h.valid h.fits)
    have idx : ImportIndex p pair (byRank q) (localMask p) (hostAt q) :=
      ⟨ok,fun r hr => a r (List.mem_range.mpr hr),
        fun r t hr ht => b r (List.mem_range.mpr hr) t (List.mem_range.mpr ht),hl,heads⟩
    obtain ⟨_,ent,more,_,_,hw,hr,ha,hf⟩ := built
    exact ⟨hh,pair,channels,ent,more,hs,sum,hj,hi,hp,idx,hr,hw,ha,
      recheck h.valid h.fits hc idx (List.Subset.refl _) hw sizes hf⟩

set_option maxHeartbeats 1200000 in
/-- Concrete rank tables, partition summaries and re-import of all forty messages. -/
theorem read_back :
    ∃ f g, ReadBack odd named oddKey (w64 0) (alloc.vec.Vec.new Flow) f ∧
      ReadBack even anon evenKey (w64 1) f g := by
  obtain ⟨f,g,_,_,oddRun,evenRun,_⟩ := compiled
  exact ⟨f,g,
    readBack odd_shape rfl rfl rfl rfl rfl rfl rfl
      (by decide +kernel) (by decide +kernel) odd_bytes oddRun,
    readBack even_shape rfl rfl rfl rfl rfl rfl rfl
      (by decide +kernel) (by decide +kernel) even_bytes evenRun⟩

end TreeWitness
