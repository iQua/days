import Proof.Recursive.Layout

namespace RecursiveProof

open Aeneas Aeneas.Std Result Protocols RustRecursive RecursiveSpec

/-! ## Imported positions

Each key in a recursive group has one allowed phase and channel zero.
The common pass has already matched the group identity and shape, checked
the rank bound and rejected zero steps. This file proves the remaining
stage, peer and predecessor decisions. -/

variable {p : Profile} {e a b : Edge} {id : U64} {s : Stage} {k slot : U32}

def importedEdge (s : Stage) : Edge :=
  ⟨(asGather s.phase).getD false, s.rank.val, s.step.val⟩

def position (id : U64) (e : Edge) (s : Stage) : Prop :=
  s.collective_id = id ∧ s.phase = phase e.gather ∧ s.rank.val = e.rank ∧ s.step.val = e.step

structure RowBounds (p : Profile) (id : U64) (s : Stage) : Prop where
  group : s.collective_id = id
  op : s.algorithm = algorithm p.op
  size : s.group_size.val = p.ranks
  total : s.declared_total_bytes.val = p.total
  rankLt : s.rank.val < p.ranks
  positive : 0 < s.step.val

structure RowMatches (p : Profile) (id : U64) (e : Edge) (s : Stage) : Prop
    extends RowBounds p id s where
  edge : e ∈ edges p
  policy : Policy s
  tag : s.phase = phase e.gather
  rank : s.rank.val = e.rank
  step : s.step.val = e.step
  offset : s.chunk_offset_bytes.val = (e.chunk p).1
  bytes : s.chunk_bytes.val = (e.chunk p).2

theorem position_decodes (hm : position id e s) : importedEdge s = e := by
  obtain ⟨_,hg,hr,hs⟩ := hm
  simp only [importedEdge, (asGather_iff _ _).mpr hg, hr, hs]
  rfl

theorem RowMatches.position (hm : RowMatches p id e s) : position id e s :=
  ⟨hm.group,hm.tag,hm.rank,hm.step⟩

theorem RowMatches.decoded (hm : RowMatches p id e s) : importedEdge s = e :=
  position_decodes hm.position

theorem RowMatches.entry (hm : RowMatches p id e s) :
    validate.recursive.entry s = ok (e.waits p).isNone :=
  entry_refines hm.edge s hm.op hm.tag hm.step

theorem RowMatches.complete (hm : RowMatches p id e s) (h : p.fits = true) :
    validate.recursive.complete s = ok true ↔ last p e.rank = some (e,e.opposite p) :=
  complete_iff_last h hm.edge s hm.op hm.tag hm.step hm.size

theorem RowMatches.policy_checked (hm : RowMatches p id e s) :
    validate.recursive.policy s = ok true :=
  (policy_iff s hm.op).mpr ⟨hm.policy,e.gather,hm.tag,(mem_edges.mp hm.edge).1⟩

private theorem depth_of_step (he : e ∈ edges p) (hk : k.val = p.depth)
    (step : U32) (hs : step.val = e.step) :
    ∃ d, (if e.gather then k - step else step - 1#u32) = ok d ∧ d.val = e.depth p := by
  obtain ⟨_,_,lo,hi⟩ := mem_edges.mp he
  cases g : e.gather
  · obtain ⟨d,sub,dv,_⟩ := success (U32.sub_spec (x := step) (y := 1#u32) (by scalar_tac))
    exact ⟨d,sub,by simp [Edge.depth,g,dv,hs]⟩
  · obtain ⟨d,sub,dv,_⟩ := success (U32.sub_spec (x := k) (y := step) (by omega))
    exact ⟨d,sub,by simp [Edge.depth,g,dv,hs,hk]⟩

private theorem offset_word (h : p.fits = true) (he : e ∈ edges p) (own bytes)
    (ownVal : (own : U32).val = rev p.depth e.rank / 2^(p.depth-e.depth p-1))
    (bytesVal : (bytes : U64).val = (e.chunk p).2) :
    ∃ off, UScalar.cast .U64 (if e.gather then own else own ^^^ 1#u32) * bytes = ok off ∧
      off.val = (e.chunk p).1 := by
  let half := if e.gather then own else own ^^^ 1#u32
  have raw : (UScalar.cast .U64 half).val * bytes.val = (e.chunk p).1 := by
    rw [widen, bytesVal, chunk_bytes_eq_total_div he h, offset_eq he h]
    cases g : e.gather <;> simp [half,g,ownVal]
  have bound := (chunk_bounds h he).2
  have total := ((fits_iff p).mp h).2.2.2.2.1
  obtain ⟨off,mul,mv⟩ := success (U64.mul_spec (x := UScalar.cast .U64 half) (y := bytes)
    (by rw [raw,U64.max_eq]; omega))
  exact ⟨off,mul,mv.trans raw⟩

private theorem row_at (h : p.fits = true) (he : e ∈ edges p)
    (pos : position id e s) (total : s.declared_total_bytes.val = p.total)
    (hk : k.val = p.depth) (hv : slot.val = rev p.depth e.rank) :
    ∃ out, validate.recursive.row s k slot = ok out ∧
      out.map (·.val) = if s.chunk_offset_bytes.val = (e.chunk p).1 ∧
          s.chunk_bytes.val = (e.chunk p).2 then some (e.target p) else none := by
  obtain ⟨_,tag,rank,step⟩ := pos
  have top := depth_bound h
  have hs : ¬s.step > k := by have := (mem_edges.mp he).2.2.2; scalar_tac
  obtain ⟨d,sub,dv⟩ := depth_of_step he hk s.step step
  have lt := depth_lt he
  obtain ⟨j,add,jv⟩ := success (U32.add_spec (x := d) (y := 1#u32) (by scalar_tac))
  change j.val = d.val+1 at jv
  obtain ⟨bytes,shr,value⟩ := shr_val64 s.declared_total_bytes j (by omega)
  have bv : bytes.val = (e.chunk p).2 := by
    rw [value,total,jv,dv,chunk_bytes_eq_total_div he h]
  obtain ⟨rem,minus,rv,_⟩ := success (U32.sub_spec (x := k) (y := d) (by omega))
  obtain ⟨skip,dec,sv,_⟩ := success (U32.sub_spec (x := rem) (y := 1#u32) (by scalar_tac))
  change skip.val = rem.val-1 at sv
  obtain ⟨own,read,ov⟩ := shr_val slot skip (by omega)
  rw [hv,sv,rv,hk,dv] at ov
  obtain ⟨off,mul,mv⟩ := offset_word h he own bytes ov bv
  obtain ⟨mask,shl,maskVal⟩ := shift_one d (by omega)
  have target : (s.rank ^^^ mask).val = e.target p := by
    rw [UScalar.val_xor, maskVal, dv, rank, Edge.target, peer_xor]
  have bytesEq : s.chunk_bytes = bytes ↔ s.chunk_bytes.val = (e.chunk p).2 :=
    (UScalar.eq_equiv _ _).trans (by rw [bv])
  have offsetEq : s.chunk_offset_bytes = off ↔ s.chunk_offset_bytes.val = (e.chunk p).1 :=
    (UScalar.eq_equiv _ _).trans (by rw [mv])
  rw [validate.recursive.row, ite_eq_right hs]
  rw [tag]
  cases g : e.gather <;>
    simp only [phase, g, Bool.false_eq_true, ↓reduceIte] at sub mul ⊢ <;>
    simp only [bind_ok, sub, add, shr, minus, dec, read, Bool.false_eq_true, ↓reduceIte,
      bytesEq, lift, mul, offsetEq, shl]
  all_goals
    by_cases len : s.chunk_bytes.val = (e.chunk p).2
    · by_cases off : s.chunk_offset_bytes.val = (e.chunk p).1
      · exact ⟨some (s.rank ^^^ mask),by simp only [len,off,↓reduceIte],
          by simp only [len,off,and_self,↓reduceIte,Option.map_some,target]⟩
      · exact ⟨none,by simp [len,off],by simp [off]⟩
    · exact ⟨none,by simp [len],by simp [len]⟩

/-- Exact refusal and exact destination. In particular the caller need
not assume an upper step bound or a correct interval. -/
theorem row_refines (h : p.fits = true) (bounds : RowBounds p id s)
    (checked : validate.recursive.policy s = ok true) (hk : k.val = p.depth)
    (hv : slot.val = rev p.depth s.rank.val) :
    ∃ out, validate.recursive.row s k slot = ok out ∧
      (out = none ↔ ¬ ∃ e, RowMatches p id e s) ∧
      ∀ dest, out = some dest ↔ RowMatches p id (importedEdge s) s ∧
        dest.val = (importedEdge s).target p := by
  obtain ⟨policy,g,tag,allowed⟩ := (policy_iff s bounds.op).mp checked
  let e : Edge := ⟨g,s.rank.val,s.step.val⟩
  have pos : position id e s := ⟨bounds.group,tag,rfl,rfl⟩
  rw [position_decodes pos]
  have unique : (∃ f, RowMatches p id f s) ↔ RowMatches p id e s := by
    refine ⟨?_,fun m => ⟨e,m⟩⟩
    rintro ⟨f,m⟩
    rw [← position_decodes pos, m.decoded]
    exact m
  rw [unique]
  by_cases high : s.step > k
  · have no : ¬ RowMatches p id e s := by
      intro m
      have := (mem_edges.mp m.edge).2.2.2
      change k.val < s.step.val at high
      rw [← m.step] at this
      omega
    exact ⟨none,by simp [validate.recursive.row,high],by simp [no],by simp [no]⟩
  have he : e ∈ edges p := mem_edges.mpr ⟨allowed, bounds.rankLt, bounds.positive,
    by change s.step.val ≤ p.depth; rw [← hk]; exact Nat.le_of_not_gt high⟩
  have valid : RowMatches p id e s ↔
      s.chunk_offset_bytes.val = (e.chunk p).1 ∧ s.chunk_bytes.val = (e.chunk p).2 :=
    ⟨fun m => ⟨m.offset,m.bytes⟩,fun ⟨off,len⟩ => ⟨bounds,he,policy,tag,rfl,rfl,off,len⟩⟩
  obtain ⟨out,row,value⟩ := row_at h he pos bounds.total hk hv
  refine ⟨out,row,?_⟩
  simp only [valid]
  split at value
  · rename_i yes
    obtain ⟨dest,rfl,target⟩ := Option.map_eq_some_iff.mp value
    refine ⟨by simp [yes],fun other => ?_⟩
    rw [and_iff_right yes, Option.some.injEq, ← target, UScalar.eq_equiv, eq_comm]
  · rename_i no
    have absent := Option.map_eq_none_iff.mp value
    simp [absent,no]

/-! ## Internal dependencies -/

private theorem prior_step (he : e ∈ edges p) (hp : e.previous p = some a)
    (hk : k.val = p.depth) (step : U32) (hs : step.val = e.step) :
    ∃ j, (if step = 1#u32 then ok k else step - 1#u32) = ok j ∧ j.val = a.step ∧
      (if e.gather then ok (decide (step > 1#u32)) else ok false) = ok a.gather := by
  have lo := (mem_edges.mp he).2.2.1
  unfold Edge.previous at hp
  split at hp
  · cases hp
    have gt : step > 1#u32 := by scalar_tac
    have ne : step ≠ 1#u32 := by scalar_tac
    obtain ⟨j,sub,jv,_⟩ := success (U32.sub_spec (x := step) (y := 1#u32) (by scalar_tac))
    exact ⟨j,by rw [ite_eq_right ne,sub], by simp [jv,hs], by cases e.gather <;> simp [gt]⟩
  · split at hp
    · cases hp
      have one : step = 1#u32 := by scalar_tac
      exact ⟨k,by simp [one],hk,by simp [one]⟩
    · contradiction

private theorem phase_word (x y : image.CollectivePhase) :
    UScalar.cast .U8 (read_discriminant x) = UScalar.cast .U8 (read_discriminant y) ↔ x = y := by
  cases x <;> cases y <;> simp only [reduceCtorEq, iff_false] <;> decide

private theorem gate {P : Prop} [Decidable P] (b : Bool) :
    (if P then ok b else ok false) = ok (decide P && b) := by
  split <;> simp_all

/-- An arbitrary local and incoming candidate pass exactly at the two
required positions. This includes the last scatter to first gather join. -/
theorem join_refines (h : p.fits = true) (hm : RowMatches p id e s)
    (hk : k.val = p.depth) (hw : e.waits p = some (a,b)) (left right : Stage) :
    ∃ yes, validate.recursive.join s k left right = ok yes ∧
      (yes = true ↔ position id a left ∧ position id b right) := by
  obtain ⟨prior,hp,eq⟩ := Option.map_eq_some_iff.mp hw
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
  obtain ⟨mem,rank,_⟩ := previous_mem hm.edge hp
  obtain ⟨j,step,jv,pick⟩ := prior_step hm.edge hp hk s.step hm.step
  obtain ⟨d,sub,dv⟩ := depth_of_step mem hk j jv
  have lt := depth_lt mem
  have top := depth_bound h
  obtain ⟨mask,shl,mv⟩ := shift_one d (by omega)
  have target : (s.rank ^^^ mask).val = prior.target p := by
    rw [UScalar.val_xor, mv, dv, hm.rank, ← rank, Edge.target, peer_xor]
  have label : (if prior.gather then ok image.CollectivePhase.AllGather
      else ok image.CollectivePhase.ReduceScatter) = ok (phase prior.gather) := by
    cases prior.gather <;> rfl
  rw [validate.recursive.join, step, hm.tag]
  cases g : e.gather <;>
    simp only [phase, Bool.false_eq_true, ↓reduceIte]
  all_goals
    rw [bind_ok,bind_ok]
    rw [g] at pick
    rw [pick]
    simp only [bind_ok, sub, label, lift, shl, gate]
    refine ⟨_,rfl,?_⟩
    simp only [Bool.and_eq_true, decide_eq_true_eq, phase_word, position, Edge.opposite, hm.group]
    simp only [UScalar.eq_equiv, hm.rank, target, rank, jv]
    tauto

end RecursiveProof
