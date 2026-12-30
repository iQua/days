import Proof.Hierarchy.Layout
import Proof.Hierarchy.Final
import Proof.Hierarchy.Volume

/-!
Imported positions are already indexed by collective, phase, channel, rank
and step. The common pass knows the identity, common dimensions and rank
bounds, and rules out step zero. The extracted checks here determine the
allowed tags, carriers, blocks, peers, completion and internal wait pairs.
-/

namespace HierarchyProof

open Aeneas Aeneas.Std Result Protocols RustHierarchy HierarchySpec

abbrev Stage := image.CollectiveStageIdentity

def phase (gather : Bool) : image.CollectivePhase :=
  if gather then .AllGather else .ReduceScatter

def asGather : image.CollectivePhase → Option Bool
  | .ReduceScatter => some false
  | .AllGather => some true
  | _ => none

theorem asGather_iff (tag : image.CollectivePhase) (g : Bool) :
    asGather tag = some g ↔ tag = phase g := by
  cases tag <;> cases g <;> simp [asGather,phase]

def Policy (s : Stage) : Prop :=
  s.channel_policy = .Hierarchy ∧ s.chunk_policy = .EqualRemainderLast

theorem policy_refines (s : Stage) :
    ∃ yes, validate.hierarchy.policy s = ok yes ∧
      (yes = true ↔ Policy s ∧ ∃ g, s.phase = phase g) := by
  cases tag : s.phase <;>
    simp only [validate.hierarchy.policy,tag,bind_ok,Bool.false_eq_true,↓reduceIte,
      ← asGather_iff,asGather,reduceCtorEq,Option.some.injEq]
  all_goals
    first
    | exact ⟨false,rfl,by simp⟩
    | cases cp : s.channel_policy <;>
        simp only [Policy,cp,bind_ok,Bool.false_eq_true,↓reduceIte,reduceCtorEq]
      all_goals
        first
        | exact ⟨false,rfl,by simp⟩
        | cases s.chunk_policy <;> simp

theorem policy_iff (s : Stage) :
    validate.hierarchy.policy s = ok true ↔ Policy s ∧ ∃ g, s.phase = phase g := by
  obtain ⟨_,eq,spec⟩ := policy_refines s
  rw [eq,Result.ok.injEq,spec]

variable {p : Profile} {e a b : Edge} {stride peer : Nat} {id : U64} {s : Stage}
    {notify : Bool} {t : Shape}

def importedEdge (s : Stage) : Edge :=
  ⟨(asGather s.phase).getD false,s.rank.val,s.step.val⟩

def position (id : U64) (e : Edge) (s : Stage) : Prop :=
  s.collective_id = id ∧ s.phase = phase e.gather ∧ s.rank.val = e.rank ∧ s.step.val = e.step

structure RowBounds (p : Profile) (stride : Nat) (id : U64) (s : Stage) : Prop where
  group : s.collective_id = id
  op : s.algorithm = .HierarchicalAllReduce
  size : s.group_size.val = p.ranks
  total : s.declared_total_bytes.val = p.total
  channel : s.channel.val = p.channel stride
  rankLt : s.rank.val < p.ranks
  positive : 0 < s.step.val

structure RowMatches (p : Profile) (stride : Nat) (id : U64) (e : Edge)
    (s : Stage) (notify : Bool) (peer : Nat) : Prop extends RowBounds p stride id s where
  edge : e ∈ edges p
  policy : Policy s
  tag : s.phase = phase e.gather
  rank : s.rank.val = e.rank
  step : s.step.val = e.step
  offset : s.chunk_offset_bytes.val = (e.chunk p).1
  bytes : s.chunk_bytes.val = (e.chunk p).2
  carrier : notify = !(e.rail p)
  target : peer = e.target p

theorem position_decodes (hm : position id e s) : importedEdge s = e := by
  obtain ⟨_,hg,hr,hs⟩ := hm
  simp only [importedEdge,(asGather_iff _ _).mpr hg,hr,hs]
  rfl

theorem RowMatches.position (hm : RowMatches p stride id e s notify peer) : position id e s :=
  ⟨hm.group,hm.tag,hm.rank,hm.step⟩

theorem RowMatches.decoded (hm : RowMatches p stride id e s notify peer) : importedEdge s = e :=
  position_decodes hm.position

theorem RowMatches.policy_checked (hm : RowMatches p stride id e s notify peer) :
    validate.hierarchy.policy s = ok true :=
  (policy_iff s).mpr ⟨hm.policy,e.gather,hm.tag⟩

/-- All remaining dimension and byte guards in the common stage pass
    follow from the matched row, including the strict group-size test. -/
theorem RowMatches.common_bounds (hm : RowMatches p stride id e s notify peer)
    (h : p.fits = true) :
    2 ≤ s.group_size.val ∧ s.rank.val < s.group_size.val ∧
      0 < s.step.val ∧ s.step.val < s.group_size.val ∧
      0 < s.declared_total_bytes.val ∧ 0 < s.chunk_bytes.val ∧
      s.chunk_offset_bytes.val + s.chunk_bytes.val < 2^64 := by
  obtain ⟨gp,sp,_,total,limit,_⟩ := (fits_iff p).mp h
  obtain ⟨hr,lo,hi⟩ := mem_edges.mp hm.edge
  obtain ⟨len,endpoint⟩ := chunk_bounds h hm.edge
  have strict : p.steps < p.ranks := by
    have same : (p.localRanks-1+1) * (p.servers-1+1) = p.ranks := by
      rw [Nat.sub_add_cancel gp,Nat.sub_add_cancel sp]; rfl
    rw [Nat.succ_mul,Nat.mul_succ] at same
    unfold Profile.steps
    omega
  rw [hm.size,hm.rank,hm.step,hm.total,hm.bytes,hm.offset]
  omega

theorem entry_refines (he : e ∈ edges p) (s : Stage) (tag : s.phase = phase e.gather)
    (step : s.step.val = e.step) :
    validate.hierarchy.entry s = ok (e.waits p).isNone := by
  have lo := (mem_edges.mp he).2.1
  have one : s.step = 1#u32 ↔ e.step = 1 := by rw [← step]; scalar_tac
  by_cases eq : e.step = 1
  · cases g : e.gather <;> simp [validate.hierarchy.entry,one,eq,tag,phase,g,Edge.waits,Edge.previous]
  · have later : e.step > 1 := by omega
    simp [validate.hierarchy.entry,one,eq,later,Edge.waits,Edge.previous]

theorem RowMatches.entry (hm : RowMatches p stride id e s notify peer) :
    validate.hierarchy.entry s = ok (e.waits p).isNone :=
  entry_refines hm.edge s hm.tag hm.step

/-- The flag is queried even before the predecessor's dimensions are checked. -/
theorem complete_refines (s : Stage) :
    validate.hierarchy.complete s = ok (decide (asGather s.phase = some true ∧
      0 < s.channel.val % 65536 ∧
      s.step.val + 2 = s.channel.val % 65536 + s.group_size.val / (s.channel.val % 65536))) := by
  obtain ⟨w,rem,_⟩ := success (U32.rem_spec s.channel (y := 65536#u32) (by decide))
  cases tag : s.phase <;> simp only [validate.hierarchy.complete,tag,asGather,bind_ok,lift,
    Option.some.injEq,reduceCtorEq,Bool.false_eq_true,false_and,true_and,↓reduceIte,decide_false]
  all_goals first | exact final_step _ _ _ | rw [rem,bind_ok]

theorem RowMatches.complete (hm : RowMatches p stride id e s notify peer) (h : p.fits = true) :
    validate.hierarchy.complete s = ok true ↔ last p e.rank = some (e,e.incoming p) := by
  obtain ⟨_,lo,hi⟩ := mem_edges.mp hm.edge
  have nonzero : p.steps ≠ 0 := by omega
  obtain ⟨gp,sp,_⟩ := (fits_iff p).mp h
  have g : p.channel stride % 65536 = p.localRanks :=
    congrArg Profile.localRanks (decode_channel h stride).1
  have dim : p.ranks / p.localRanks = p.servers := Nat.mul_div_cancel_left _ gp
  have step : e.step + 2 = p.localRanks + p.servers ↔ e.step = p.steps := by
    unfold Profile.steps; omega
  have phaseEq : asGather s.phase = some true ↔ e.gather = true := by
    rw [(asGather_iff _ _).mpr hm.tag,Option.some.injEq]
  simp only [complete_refines,Result.ok.injEq,decide_eq_true_eq,phaseEq,hm.channel,hm.size,
    hm.step,g,gp,dim,step,true_and,last,nonzero,↓reduceIte,Option.some.injEq,Prod.mk.injEq]
  constructor
  · rintro ⟨ph,st⟩
    rw [← ph,← st]
    exact ⟨rfl,rfl⟩
  · rintro ⟨eq,_⟩
    exact ⟨congrArg Edge.gather eq.symm,congrArg Edge.step eq.symm⟩


/-! ## Row and predecessor checks -/

private theorem row_at (h : p.fits = true) (he : e ∈ edges p) (pos : position id e s)
    (total : s.declared_total_bytes.val = p.total)
    (shape : shapeVals t = (p.localRanks,p.servers,p.steps)) (notify : Bool) :
    ∃ x : U32, x.val = e.target p ∧
      validate.hierarchy.row s t notify =
        if notify = !(e.rail p) ∧ s.chunk_bytes.val = (e.chunk p).2 ∧
            s.chunk_offset_bytes.val = (e.chunk p).1 then ok (some x) else ok none := by
  obtain ⟨g,w,m⟩ := t
  simp only [shapeVals,Prod.mk.injEq] at shape
  obtain ⟨hg,hw,hm⟩ := shape
  obtain ⟨_,tag,rank,step⟩ := pos
  have le : ¬s.step > m := by
    change ¬m.val < s.step.val
    rw [hm,step]
    exact Nat.not_lt_of_ge (mem_edges.mp he).2.2
  obtain ⟨x,hop,eq⟩ := hop_refines h he hg hw total rank step
  have carrier : (x.rail != notify) = true ↔ notify = !(e.rail p) := by
    rw [eq.rail]; cases notify <;> cases e.rail p <;> decide
  have len : s.chunk_bytes = x.bytes ↔ s.chunk_bytes.val = (e.chunk p).2 := by
    rw [UScalar.eq_equiv,eq.bytes]
  have start : s.chunk_offset_bytes = x.offset ↔ s.chunk_offset_bytes.val = (e.chunk p).1 := by
    rw [UScalar.eq_equiv,eq.offset]
  refine ⟨x.target,eq.target,?_⟩
  cases a : e.gather <;> rw [a] at hop <;>
    simp only [validate.hierarchy.row,uncurry_apply_pair,le,tag,a,phase,Bool.false_eq_true,
      ↓reduceIte,bind_ok,hop,carrier,len,start,ite_and]

/-- No upper step bound, carrier agreement or interval match is presumed. -/
theorem row_refines (h : p.fits = true) (bounds : RowBounds p stride id s)
    (checked : validate.hierarchy.policy s = ok true)
    (shape : shapeVals t = (p.localRanks,p.servers,p.steps)) (notify : Bool) :
    ∃ out, validate.hierarchy.row s t notify = ok out ∧
      ∀ r, out.map (·.val) = some r ↔ RowMatches p stride id (importedEdge s) s notify r := by
  obtain ⟨policy,g,tag⟩ := (policy_iff s).mp checked
  let edge : Edge := ⟨g,s.rank.val,s.step.val⟩
  have pos : position id edge s := ⟨bounds.group,tag,rfl,rfl⟩
  rw [position_decodes pos]
  by_cases high : s.step.val > p.steps
  · have bad : ¬edge ∈ edges p := fun he => Nat.not_lt_of_ge (mem_edges.mp he).2.2 high
    have over : s.step > t.2.2 := by
      change t.2.2.val < s.step.val
      rw [show t.2.2.val = p.steps from congrArg (fun q => q.2.2) shape]
      exact high
    refine ⟨none,?_,?_⟩
    · obtain ⟨g,w,m⟩ := t
      change s.step > m at over
      simp only [validate.hierarchy.row,uncurry_apply_pair,ite_eq_left over]
    · exact fun _ => ⟨by simp,fun m => (bad m.edge).elim⟩
  have mem : edge ∈ edges p :=
    mem_edges.mpr ⟨bounds.rankLt,bounds.positive,Nat.le_of_not_gt high⟩
  obtain ⟨x,target,row⟩ := row_at h mem pos bounds.total shape notify
  split at row
  · next valid =>
    refine ⟨some x,row,fun r => ?_⟩
    rw [Option.map_some,Option.some.injEq,target,eq_comm]
    exact ⟨fun hr => ⟨bounds,mem,policy,tag,rfl,rfl,valid.2.2,valid.2.1,valid.1,hr⟩,
      fun m => m.target⟩
  · next invalid =>
    exact ⟨none,row,fun _ => ⟨by simp,fun m => (invalid ⟨m.carrier,m.bytes,m.offset⟩).elim⟩⟩

theorem row_refused_iff (h : p.fits = true) (bounds : RowBounds p stride id s)
    (checked : validate.hierarchy.policy s = ok true)
    (shape : shapeVals t = (p.localRanks,p.servers,p.steps)) (notify : Bool) :
    validate.hierarchy.row s t notify = ok none ↔
      ¬∃ f r, RowMatches p stride id f s notify r := by
  obtain ⟨out,eq,spec⟩ := row_refines h bounds checked shape notify
  rw [eq,Result.ok.injEq]
  constructor
  · rintro rfl ⟨f,r,hm⟩
    rw [← hm.decoded,← spec] at hm
    contradiction
  · intro no
    cases out with
    | none => rfl
    | some r => exact (no ⟨_,r.val,(spec r.val).mp rfl⟩).elim

private theorem prior_step (he : e ∈ edges p) (hp : e.previous p = some a)
    {m : U32} (hm : m.val = p.steps) (step : U32) (hs : step.val = e.step) :
    ∃ j, (if step = 1#u32 then ok m else step - 1#u32) = ok j ∧ j.val = a.step ∧
      (if e.gather then ok (decide (step > 1#u32)) else ok false) = ok a.gather := by
  have lo := (mem_edges.mp he).2.1
  unfold Edge.previous at hp
  split at hp
  · cases hp
    have gt : step > 1#u32 := by scalar_tac
    have ne : step ≠ 1#u32 := by scalar_tac
    obtain ⟨j,sub,jv,_⟩ := success (U32.sub_spec (x := step) (y := 1#u32) (by scalar_tac))
    exact ⟨j,by rw [ite_eq_right ne,sub],by simp [jv,hs],by cases e.gather <;> simp [gt]⟩
  · split at hp
    · cases hp
      have one : step = 1#u32 := by scalar_tac
      exact ⟨m,by simp [one],hm,by simp [one]⟩
    · contradiction

private theorem phase_word (x y : image.CollectivePhase) :
    UScalar.cast .U8 (read_discriminant x) = UScalar.cast .U8 (read_discriminant y) ↔ x = y := by
  cases x <;> cases y <;> simp only [reduceCtorEq,iff_false] <;> decide

private theorem gate {P : Prop} [Decidable P] (b : Bool) :
    (if P then ok b else ok false) = ok (decide P && b) := by
  split <;> simp_all

/-- The inbound source is recomputed with the phase, step and axis of the
    prior send. This covers both axis crossings and the phase boundary. -/
theorem join_refines (h : p.fits = true) (hm : RowMatches p stride id e s notify peer)
    (shape : shapeVals t = (p.localRanks,p.servers,p.steps))
    (hw : e.waits p = some (a,b)) (left right : Stage) :
    ∃ yes, validate.hierarchy.join s t left right = ok yes ∧
      (yes = true ↔ position id a left ∧ position id b right) := by
  obtain ⟨g,w,m⟩ := t
  simp only [shapeVals,Prod.mk.injEq] at shape
  obtain ⟨hg,hwid,steps⟩ := shape
  obtain ⟨prior,hp,eq⟩ := Option.map_eq_some_iff.mp hw
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
  obtain ⟨mem,rank,_⟩ := previous_mem hm.edge hp
  obtain ⟨j,step,jv,pick⟩ := prior_step hm.edge hp steps s.step hm.step
  obtain ⟨x,hop,values⟩ := hop_refines h mem hg hwid hm.total (hm.rank.trans rank.symm) jv
  have label : (if prior.gather then ok image.CollectivePhase.AllGather
      else ok image.CollectivePhase.ReduceScatter) = ok (phase prior.gather) := by
    cases prior.gather <;> rfl
  simp only [validate.hierarchy.join,uncurry_apply_pair,step,hm.tag]
  cases gt : e.gather <;> simp only [phase,Bool.false_eq_true,↓reduceIte]
  all_goals
    rw [bind_ok,bind_ok]
    rw [gt] at pick
    rw [pick]
    simp only [bind_ok,label,lift,hop,gate]
    refine ⟨_,rfl,?_⟩
    simp only [Bool.and_eq_true,decide_eq_true_eq,phase_word,position,hm.group]
    simp only [UScalar.eq_equiv,hm.rank,values.source,rank,jv,Edge.incoming]
    tauto


/-! ## Canonical identity at the compiler/import boundary -/

def word32 (x : Nat) : U32 :=
  UScalar.ofNatCore (x % 2^UScalarTy.U32.numBits) (Nat.mod_lt x (Nat.two_pow_pos _))

def word64 (x : Nat) : U64 :=
  UScalar.ofNatCore (x % 2^UScalarTy.U64.numBits) (Nat.mod_lt x (Nat.two_pow_pos _))

theorem word32_val {x : Nat} (h : x < 2^32) : (word32 x).val = x := by
  rw [word32,UScalar.ofNatCore_val_eq,UScalarTy.U32_numBits_eq,Nat.mod_eq_of_lt h]

theorem word64_val {x : Nat} (h : x < 2^64) : (word64 x).val = x := by
  rw [word64,UScalar.ofNatCore_val_eq,UScalarTy.U64_numBits_eq,Nat.mod_eq_of_lt h]

def stageOf (p : Profile) (stride : Nat) (id : U64) (e : Edge) : Stage :=
  { collective_id := id, algorithm := .HierarchicalAllReduce, channel := word32 (p.channel stride)
    group_size := word32 p.ranks, declared_total_bytes := word64 p.total
    rank := word32 e.rank, phase := phase e.gather, step := word32 e.step
    chunk_policy := .EqualRemainderLast, channel_policy := .Hierarchy
    chunk_offset_bytes := word64 (e.chunk p).1, chunk_bytes := word64 (e.chunk p).2
    rendezvous := none }

theorem stageOf_matches (h : p.fits = true) (he : e ∈ edges p)
    (stride : Nat) (hs : stride < 65536) (id : U64) :
    RowMatches p stride id e (stageOf p stride id e) (!(e.rail p)) (e.target p) := by
  obtain ⟨_,_,n,_,t,_,_⟩ := (fits_iff p).mp h
  obtain ⟨r,lo,hi⟩ := mem_edges.mp he
  obtain ⟨_,size⟩ := chunk_bounds h he
  have channel : p.channel stride < 2^32 := flatten_lt hs (local_bound h)
  have k := step_bound h
  have rank := word32_val (r.trans n)
  have step := word32_val (show e.step < 2^32 by omega)
  exact ⟨⟨rfl,rfl,word32_val n,word64_val t,word32_val channel,rank.symm ▸ r,step.symm ▸ lo⟩,
    he,⟨rfl,rfl⟩,rfl,rank,step,word64_val (by omega),word64_val (by omega),rfl,rfl⟩

end HierarchyProof
