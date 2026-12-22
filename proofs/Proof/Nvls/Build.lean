import Proof.Nvls.Placement
import Proof.Nvls.Validate
import Proof.Collective.Descriptor

/-! The independent rank, head and placement checks precede slot
construction. The table handed across the crate boundary is precisely
the typed output of the checked loop, including the last stripe. -/

namespace NvlsCompiler

open Aeneas Aeneas.Std Result Protocols RustEndpoints NvlsSpec CollectiveProof
open NvlsProof (word32 word64 word32_val word64_val)
open RustNvls.nvls (distinct)

variable {p : Profile} {a : Rail} {key : Key} {S : U64} {plan : Table}

def Checks (key : Key) (S : U64) (t : Table) (width : U32) : Prop :=
  RustNvls.nvls.fits key.flow_count S (word64 t.heads.val.length) t.chunk t.reduce = ok true ∧
  RustNvls.nvls.placed key.sources.slice width = ok true ∧
  distinct t.heads.slice (word32 key.flow_count.val) = ok true

theorem checks_iff (ranks : key.flow_count.val = p.ranks) (total : S.val = p.total)
    (heads : plan.heads.val.map (·.val) = p.heads) (chunk : plan.chunk.val = p.chunk)
    (reduce : plan.reduce.val = p.reduceNs) (width : U32) :
    Checks key S plan width ↔ p.valid = true ∧ key.sources.val ≠ [] ∧
      NvlsSpec.placed (ulist key.sources.val) width.val = true := by
  have len : (word64 plan.heads.val.length).val = p.heads.length := by
    have bounded : plan.heads.val.length < 2^64 :=
      Nat.lt_of_le_of_lt plan.heads.property usize_max_lt
    rw [word64_val bounded,← heads,List.length_map]
  have e : (!key.sources.slice.val.isEmpty) = true ↔ key.sources.val ≠ [] := by
    change (!key.sources.val.isEmpty) = true ↔ _
    simp
  have hs : plan.heads.slice.val.map (·.val) = p.heads := heads
  simp only [Checks,NvlsProof.fits_refines,NvlsProof.placed_refines,NvlsProof.distinct_refines,
    ranks,total,len,chunk,reduce,hs,valid_iff,e,ulist,
    Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq,Result.ok.injEq]
  by_cases fit : NvlsSpec.fits p.ranks p.total p.heads.length p.chunk p.reduceNs = true
  · have n := ((fits_iff ..).mp fit).2.1
    rw [word32_val n]
    change _ ∧ ((key.sources.val ≠ [] ∧ NvlsSpec.placed (ulist key.sources.val) width.val = true) ∧ _) ↔ _
    unfold ulist
    tauto
  · simp [fit]

theorem count_eq (v : p.valid = true) (total : S.val = p.total)
    (heads : plan.heads.val.map (·.val) = p.heads) (chunk : plan.chunk.val = p.chunk) :
    ∃ k, RustNvls.nvls.count S (word32 plan.heads.val.length) plan.chunk = ok k ∧
      k.val = p.stripes := by
  have len : (word32 plan.heads.val.length).val = p.heads.length := by
    have e : plan.heads.val.length = p.heads.length := (List.length_map ..).symm.trans
      (congrArg List.length heads)
    rw [e,word32_val (lt_of_le_of_lt (limits v).2.2.2.2.2.1 (rank_bound v))]
  obtain ⟨k,run,kv⟩ := NvlsProof.count_refines S (word32 plan.heads.val.length) plan.chunk
    (by rw [len];exact heads_pos v) (by rw [chunk];exact chunk_pos v)
  exact ⟨k,run,by rw [kv,total,len,chunk];rfl⟩

/-- Boundary data identify the fields copied out of the source and the
two checked casts. The slots themselves must come from the extracted loop. -/
structure Produced (p : Profile) (a : Rail) (key : Key) (S : U64) (t : Table)
    (width : U32) (rate : U64) : Prop where
  op : key.algorithm = .NvlsAllReduce
  table : key.shape = some (.Nvls t)
  ranks : key.flow_count.val = p.ranks
  total : S.val = p.total
  heads : t.heads.val.map (·.val) = p.heads
  chunk : t.chunk.val = p.chunk
  reduce : t.reduce.val = p.reduceNs
  site : width.val = a.width
  link : rate.val = a.rate
  positive : 0 < rate.val
  checks : Checks key S t width
  count : ∃ k, RustNvls.nvls.count S (word32 t.heads.val.length) t.chunk = ok k ∧
    UScalar.cast .U32 k = t.stripes
  space : width.val + t.stripes.val ≤ 2^32
  built : ∃ out, RustNvls.nvls.slots S (alloc.vec.Vec.deref t.heads) t.chunk t.reduce
    width rate t.stripes = ok (some out) ∧ out.val.map translateSlot = t.slots.val

theorem Produced.shape {width : U32} {rate : U64}
    (built : Produced p a key S plan width rate) :
    Shape p a key ∧ NvlsSpec.placed (ulist key.sources.val) a.width = true ∧ 0 < a.rate := by
  obtain ⟨v,_,site⟩ := (checks_iff built.ranks built.total built.heads built.chunk
    built.reduce width).mp built.checks
  rw [built.site] at site
  have ratePos : 0 < a.rate := built.link ▸ built.positive
  obtain ⟨k,call,kv⟩ := count_eq v built.total built.heads built.chunk
  obtain ⟨n,nc,cast⟩ := built.count
  rw [call] at nc
  cases Result.ok_injective nc
  have size : plan.stripes.val = p.stripes := by
    have bound := stripes_bound v
    rw [← cast,UScalar.cast_val_mod_pow_of_inBounds_eq _ _ (by scalar_tac),kv]
  have room : ∀ j < p.stripes, a.width + j < 2^32 := by
    have bound := built.space
    rw [size,built.site] at bound
    omega
  obtain ⟨out,run,eq⟩ := built.built
  obtain ⟨res,loop,rows⟩ := slots_result (heads := alloc.vec.Vec.deref plan.heads)
    v (by simpa using built.heads) built.total built.chunk built.reduce built.site built.link
    ratePos size room
  rw [run] at loop
  cases Result.ok_injective loop
  change Rows p a out.val p.stripes at rows
  refine ⟨⟨v,built.op,built.ranks,plan,built.table,built.heads,built.chunk,built.reduce,size,
    by rw [← eq,List.length_map,rows.len],?_⟩,site,ratePos⟩
  rw [← eq]
  intro i hi
  rw [List.getElem_map]
  exact rows.row _ _

end NvlsCompiler
