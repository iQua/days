import Proof.Hierarchy.Index
import Proof.Hierarchy.Fabric
import Proof.Recursive.ReadBack
import Proof.Hierarchy.Data
import Proof.Hierarchy.Capture

/-! From observed numeric roles and predecessor IDs back to the two
typed, imported schedules. Both captures use group zero and TCP on
the fabric. Local rows carry C4 delays. -/

namespace HierarchyWitness

open Aeneas Aeneas.Std HierarchySpec HierarchyProof
open RecursiveWitness (roleLookup)

variable {p : Profile} {e : Edge} {stride : Nat} {hosts : List Nat}
    {rows : List Row} {entry : Nat → Waits}

/-- All fields of a typed collective identity in the observation's order. -/
def roleOf (s : Stage) : List Nat :=
  [0,s.collective_id.val,s.group_size.val,s.rank.val,(read_discriminant s.algorithm).val,
    s.declared_total_bytes.val,(read_discriminant s.phase).val,s.channel.val,s.step.val,
    (read_discriminant s.chunk_policy).val,(read_discriminant s.channel_policy).val,
    s.chunk_offset_bytes.val,s.chunk_bytes.val]

/-- Matching the complete role vector identifies one typed stage. The
four enum comparisons use the discriminants exported by the extraction. -/
theorem roleOf_injective : Function.Injective roleOf := by
  have alg (x y : RustHierarchy.image.CollectiveAlgorithm) :
      (read_discriminant x).val = (read_discriminant y).val ↔ x = y := by
    cases x <;> cases y <;> simp only [reduceCtorEq, iff_false] <;> decide
  have ph (x y : RustHierarchy.image.CollectivePhase) :
      (read_discriminant x).val = (read_discriminant y).val ↔ x = y := by
    cases x <;> cases y <;> simp only [reduceCtorEq, iff_false] <;> decide
  have ch (x y : RustHierarchy.image.CollectiveChannelPolicy) :
      (read_discriminant x).val = (read_discriminant y).val ↔ x = y := by
    cases x <;> cases y <;> simp only [reduceCtorEq, iff_false] <;> decide
  have cp (x y : RustHierarchy.image.CollectiveChunkPolicy) :
      (read_discriminant x).val = (read_discriminant y).val ↔ x = y := by
    cases x <;> cases y <;> simp only [reduceCtorEq, iff_false] <;> decide
  intro x y eq
  cases x
  cases y
  simp only [roleOf,List.cons.injEq,alg,ph,ch,cp] at eq
  simp only [RustHierarchy.image.CollectiveStageIdentity.mk.injEq,UScalar.eq_equiv]
  tauto

theorem observed_role (h : p.fits = true) (limit : stride < 65536) (he : e ∈ edges p)
    (hosts : List Nat) (entry : Nat → Waits) :
    (sent p stride hosts entry e).role = roleOf (stageOf p stride 0#u64 e) := by
  have m := stageOf_matches h he stride limit 0#u64
  have ph : (read_discriminant (phase e.gather)).val = e.gather.toNat := by
    cases e.gather <;> rfl
  simp only [sent,transfer,roleOf,m.size,m.total,m.rank,m.step,m.channel,m.offset,m.bytes]
  simp only [stageOf,ph]
  rfl

def projected (x : IndexedRow) (key : Nat) (w : Waits) : Row :=
  let route := x.transport.isSome.toNat
  let size := x.bytes.val
  let carrier := match x.transport with
    | some roce => [roce.toNat,size,500]
    | none => [3,size,1,lane size]
  ⟨roleOf x.stage,
    [key,x.source.val,x.target.val,x.source.val,x.target.val,0,0,route],
    carrier,w.1,w.2.1,[w.2.2,0,0,0]⟩

theorem projected_eq (h : p.fits = true) (limit : stride < 65536) (he : e ∈ edges p)
    (size : hosts.length = p.ranks) (bounded : Dense hosts) :
    projected (indexed p stride hosts 0#u64 false e) (flowId p e)
      (waits p e (entry (hosts.getD e.rank 0))) =
        sent p stride hosts entry e := by
  have bv : (word64 (e.chunk p).2).val = (e.chunk p).2 :=
    (stageOf_matches h he stride limit 0#u64).bytes
  simp only [projected,indexed,host_val size bounded (mem_edges.mp he).1,
    host_val size bounded (target_lt h he),bv]
  rw [← observed_role h limit he hosts entry]
  cases rail : e.rail p <;> simp only [sent,transfer,rail,Bool.false_eq_true,↓reduceIte] <;> rfl

/-- Resolve each *observed* predecessor ID, then recover its typed stage.
The singleton and role equalities both refer to the complete flow table. -/
def TransferRead (rows : List Row) (p : Profile) (stride : Nat) (hosts : List Nat)
    (entry : Nat → Waits) (e : Edge) : Prop :=
  let x := indexed p stride hosts 0#u64 false e
  ∃ raw, rows[flowId p e]? = some raw ∧
    raw = projected x (flowId p e) (waits p e (entry (hosts.getD e.rank 0))) ∧
    ∀ a b, e.waits p = some (a,b) →
      raw.acks = [flowId p a] ∧ raw.inbound = [flowId p b] ∧
      roleLookup rows raw.acks = x.localAck.map roleOf ∧
      roleLookup rows raw.inbound = x.inbound.map roleOf

theorem transfer_read (table : Table rows p stride hosts entry)
    (h : p.fits = true) (limit : stride < 65536) (size : hosts.length = p.ranks) (bounded : Dense hosts)
    (he : e ∈ edges p) : TransferRead rows p stride hosts entry e := by
  refine ⟨_,table e he,(projected_eq h limit he size bounded).symm,?_⟩
  intro a b hw
  obtain ⟨ha,hb,_⟩ := waits_decrease h he hw
  have acks : (sent p stride hosts entry e).acks = [flowId p a] := by
    simp [sent,transfer,waits,hw,pair]
  have inbound : (sent p stride hosts entry e).inbound = [flowId p b] := by
    simp [sent,transfer,waits,hw,pair]
  refine ⟨acks,inbound,?_,?_⟩
  · rw [acks,roleLookup,table a ha,Option.map_some,observed_role h limit ha]
    simp [indexed,hw]
  · rw [inbound,roleLookup,table b hb,Option.map_some,observed_role h limit hb]
    simp [indexed,hw]

/-- Exact role equality determines these two actual lookups uniquely,
including the IDs, channel, step, declared sizes and chunk fields. -/
theorem roleLookup_unique {ids : List Nat} {x y : Stage}
    (hx : roleLookup rows ids = some (roleOf x)) (hy : roleLookup rows ids = some (roleOf y)) :
    x = y := roleOf_injective (Option.some.inj (hx.symm.trans hy))

structure RecheckedGroup (rows : List Row) (p : Profile) (stride : Nat) (hosts : List Nat)
    (entry : Nat → Waits) : Prop where
  index : HierarchyProof.Table 0#u64 (word32 p.ranks) (word64 p.total) (word64 p.count)
    (indexedRows p stride hosts 0#u64 false)
  pass : HierarchyProof.Checked (word32 p.ranks) (word64 p.total) (word64 p.count)
    (indexedRows p stride hosts 0#u64 false)
  resolved : Resolved 0#u64 (indexedRows p stride hosts 0#u64 false)
  read : ∀ e ∈ edges p, TransferRead rows p stride hosts entry e
  symbolic : ∀ d l j u, output p d l j u ↔ result p d l j u

theorem recheck_group (table : Table rows p stride hosts entry)
    (hp : profile p stride hosts = some p) (pos : 0 < p.steps) (bounded : Dense hosts) :
    RecheckedGroup rows p stride hosts entry := by
  obtain ⟨h,size,rect⟩ := profile_iff.mp hp
  have index := indexed_table (id := 0#u64) (fabric := false) h rect.limit size bounded
  have schedule := indexed_schedule (id := 0#u64) (fabric := false) hp pos bounded
  obtain ⟨_,_,n,_,t,_⟩ := (fits_iff p).mp h
  exact ⟨index,(judge_coverage index).mpr ⟨p,stride,word32_val n,word64_val t,schedule⟩,
    indexed_resolved h,fun _ he => transfer_read table h rect.limit size bounded he,
    fun _ _ _ _ => all_reduce_result h⟩

structure Rechecked (x y : Capture) : Prop where
  wide : RecheckedGroup x.rows wideProfile 2 wideHosts wideEntry
  single : RecheckedGroup y.rows singleProfile 3 singleHosts singleEntry
  widePhysical : RustHierarchy.validate.hierarchy.same_fabric 8#u64 7#u64 0#u32 2#u32 = .ok true
  singlePhysical : RustHierarchy.validate.hierarchy.same_fabric 6#u64 2#u64 0#u32 3#u32 = .ok true
  count : wideProfile.count + singleProfile.count = 76

theorem rechecked : Rechecked wide single := by
  refine ⟨recheck_group wide_table (by decide) (by decide) ?_,
    recheck_group single_table (by decide) (by decide) ?_,?_,?_,rfl⟩
  · simp [Dense,wideHosts]
  · simp [Dense,singleHosts]
  · obtain ⟨b,run,pass⟩ := same_fabric_refines 8#u64 7#u64 0#u32 2#u32
    rwa [pass.mpr (by decide)] at run
  · obtain ⟨b,run,pass⟩ := same_fabric_refines 6#u64 2#u64 0#u32 3#u32
    rwa [pass.mpr (by decide)] at run

end HierarchyWitness
