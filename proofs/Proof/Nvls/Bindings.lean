import Proof.Nvls.Index

/-!
Import by indexed positions. Each position uses its own actual stage role
and the dense host binding. All valid lookups are injective, so the count
bound suffices for complete coverage. Timer durations are indexed by
both byte length and sharing factor. This pass checks common service
for equal lengths. The physical timing checks also relate distinct lengths.
-/

namespace NvlsProof

open Aeneas Aeneas.Std Result Protocols RustNvls NvlsSpec

def Index.elapsed (a : Index) (p : Profile) (j : Nat) :=
  a.duration (p.range j).2 (sharing p.stripes p.heads.length j)

/-- The same slot must work at both the first visit and each later one. -/
def Binding (slot value : U64) :=
  ∀ old, old = core.num.U64.MAX ∨ old = slot →
    validate.nvls.bind old value = ok (true,slot)

theorem binding_iff (slot value : U64) : Binding slot value ↔ value = slot := by
  constructor
  · exact fun run => ((bind_iff ..).mp (run _ (.inl rfl))).2.symm
  · rintro rfl old h
    exact (bind_iff ..).mpr ⟨h,rfl⟩

def CheckRole (a : Index) (p : Profile) (e : Action) (x : IndexedRow) : Prop :=
  if e.isTimer then
    ∃ id n t, x.kind = .timer id 0#u32 n t ∧
      nvls.timer_id a.id (word32 e.index) = ok id ∧
      validate.nvls.timing n t (a.elapsed p e.index) = ok true
  else
    ∃ s, x.kind = .wire s ∧ Position p a.id a.width e s ∧
      validate.nvls.policy s = ok true ∧
      validate.nvls.row s (word32 a.slots.length) a.first (word32 e.index)
        (word32 (p.head e.index)) = ok true ∧
      validate.nvls.service x.lane x.lead = ok (some (a.delay (p.range e.index).2))

structure CheckRow (a : Index) (p : Profile) (e : Action) (x : IndexedRow) : Prop where
  source : Binding (a.host (e.source p)) x.source
  target : Binding (a.host (e.target p)) x.target
  role : CheckRole a p e x

def ExactRole (a : Index) (p : Profile) (e : Action) (x : IndexedRow) : Prop :=
  if e.isTimer then
    x.kind = .timer (word64 (timerId a.id.val e.index)) 0#u32 1#u32 (a.elapsed p e.index) ∧
    1 < (a.elapsed p e.index).val
  else
    ∃ s, x.kind = .wire s ∧ RowMatches p a.id a.width e s ∧
      0 < x.lane.val ∧ 0 < x.lead.val ∧
      (a.delay (p.range e.index).2).val = x.lane.val + x.lead.val

structure Bound (a : Index) (p : Profile) (e : Action) (x : IndexedRow) : Prop where
  source : x.source = a.host (e.source p)
  target : x.target = a.host (e.target p)
  role : ExactRole a p e x

variable {a : Index} {p : Profile} {e f : Action} {x : IndexedRow} {j : Nat}

theorem Shape.timer (s : Shape a p) (hj : j < p.stripes) :
    nvls.timer_id a.id (word32 j) = ok (word64 (timerId a.id.val j)) ∧
    validate.nvls.owner (word64 (timerId a.id.val j)) = ok (some a.id) := by
  have small : j < 2^32 := by have := stripes_bound s.valid; omega
  obtain ⟨id,run,val⟩ := timer_id_refines a.id (word32 j) s.groupBound
  rw [word32_val small] at val
  have low := timerId_bound s.groupBound small
  have eq : id = word64 (timerId a.id.val j) := by
    apply UScalar.eq_of_val_eq
    rw [word64_val (by omega),val]
  obtain ⟨out,found,owner⟩ := owner_timer a.id (word32 j) s.groupBound
  rw [run,Result.ok.injEq] at found
  rw [← eq,found]
  exact ⟨run ▸ congrArg ok found,owner⟩

theorem Shape.channel (s : Shape a p) (hj : j < p.stripes) :
    nvls.channel a.width (word32 j) = ok (word32 (NvlsSpec.channel a.width.val j)) := by
  have small : j < 2^32 := by have := stripes_bound s.valid; omega
  have bound : a.width.val + j < 2^32 := by have := s.widthBound; omega
  obtain ⟨c,run,val⟩ := channel_refines a.width (word32 j) (by rwa [word32_val small])
  rw [run,Result.ok.injEq,UScalar.eq_equiv,val,word32_val small,NvlsSpec.channel,word32_val bound]

theorem role_iff (s : Shape a p) (he : e ∈ p.actions) :
    CheckRole a p e x ↔ ExactRole a p e x := by
  have j := action_index_lt s.valid he
  unfold CheckRole ExactRole
  by_cases timer : e.isTimer = true
  · simp only [timer,↓reduceIte,(s.timer j).1,Result.ok.injEq,timing_iff]
    constructor
    · rintro ⟨id,n,t,role,rfl,size,pos,rfl⟩
      have one : n = 1#u32 := UScalar.eq_of_val_eq size
      exact ⟨by rw [role,one],pos⟩
    · rintro ⟨role,pos⟩
      exact ⟨_,_,_,role,rfl,rfl,pos,rfl⟩
  · have wire : e.isTimer = false := Bool.eq_false_iff.mpr timer
    have hj := word32_val (show e.index < 2^32 by have := stripes_bound s.valid;omega)
    have hh := word32_val (Nat.lt_trans (head_lt s.valid e.index) (rank_bound s.valid))
    have hm : (word32 a.slots.length).val = p.heads.length := by
      rw [s.headsLength,word32_val s.headBound]
    simp only [timer,service_iff]
    constructor
    · rintro ⟨stage,role,pos,policy,row,charge⟩
      exact ⟨stage,role,(matches_iff s.valid he wire pos _ _ _ _ hm hh hj s.chunk.symm).mp
        ⟨policy,row⟩,charge⟩
    · rintro ⟨stage,role,ok,charge⟩
      obtain ⟨policy,row⟩ := (matches_iff s.valid he wire ok.toPosition _ _ _ _
        hm hh hj s.chunk.symm).mpr ok
      exact ⟨stage,role,ok.toPosition,policy,row,charge⟩

theorem check_row_iff (s : Shape a p) (he : e ∈ p.actions) :
    CheckRow a p e x ↔ Bound a p e x := by
  exact ⟨fun g => ⟨(binding_iff ..).mp g.source,(binding_iff ..).mp g.target,
    (role_iff s he).mp g.role⟩,
    fun b => ⟨(binding_iff ..).mpr b.source,(binding_iff ..).mpr b.target,
      (role_iff s he).mpr b.role⟩⟩

theorem Bound.size (b : Bound a p e (a.row e)) : a.size (a.fid e) = e.bytes p := by
  have role := b.role
  unfold ExactRole at role
  change (match (a.row e).kind with
    | .wire s => s.chunk_bytes.val
    | .timer .. => 0) = _
  by_cases timer : e.isTimer = true
  · rw [ite_eq_left timer] at role
    rw [role.1,Action.bytes,ite_eq_left timer]
  · rw [ite_eq_right timer] at role
    obtain ⟨_,kind,matchRow,_⟩ := role
    rw [kind,Action.bytes,ite_eq_right timer]
    exact matchRow.bytes


private theorem wire_unique (h : p.valid = true) {s : Stage} {id : U64} {width : U32}
    (x : RowMatches p id width e s) (y : RowMatches p id width f s) : e = f := by
  have j := Nat.add_left_cancel (x.channel.symm.trans y.channel)
  have step := x.step.symm.trans y.step
  have phase := x.phase.symm.trans y.phase
  have wx := x.wire
  have wy := y.wire
  have hx := (mem_actions h).mp x.member
  have hy := (mem_actions h).mp y.member
  cases e <;> cases f <;>
    simp only [phaseOf,Action.index,stepOf,Action.isTimer,Action.Valid] at j phase step wx wy hx hy
  all_goals
    first
    | contradiction
    | cases j
      have r := (peer_step hx.2.2).symm.trans
        ((congrArg (peer _) step).trans (peer_step hy.2.2))
      rw [r]

theorem Bound.unique (shape : Shape a p) (he : e ∈ p.actions) (hf : f ∈ p.actions)
    (left : Bound a p e x) (right : Bound a p f x) : e = f := by
  have h := shape.valid
  have l := left.role
  have r := right.role
  unfold ExactRole at l r
  by_cases et : e.isTimer = true
  · rw [ite_eq_left et] at l
    by_cases ft : f.isTimer = true
    · rw [ite_eq_left ft] at r
      have ej : e.index < 2^32 := by
        have := action_index_lt h he
        have := stripes_bound h
        omega
      have fj : f.index < 2^32 := by
        have := action_index_lt h hf
        have := stripes_bound h
        omega
      have eq := l.1.symm.trans r.1
      rw [Kind.timer.injEq] at eq
      have same := congrArg UScalar.val eq.1
      have small := shape.groupBound
      rw [word64_val (by have := timerId_bound small ej;omega),
        word64_val (by have := timerId_bound small fj;omega)] at same
      have j := ((timerId_inj ej fj).mp same).2
      cases e <;> cases f <;> simp [Action.isTimer,Action.index] at et ft j ⊢
      exact j
    · rw [ite_eq_right ft] at r
      obtain ⟨_,kind,_⟩ := r
      have := l.1.symm.trans kind
      contradiction
  · rw [ite_eq_right et] at l
    obtain ⟨s,kind,xs,_⟩ := l
    by_cases ft : f.isTimer = true
    · rw [ite_eq_left ft] at r
      have := kind.symm.trans r.1
      contradiction
    · rw [ite_eq_right ft] at r
      obtain ⟨t,kt,yt,_⟩ := r
      have eq := Kind.wire.inj (kind.symm.trans kt)
      subst t
      exact wire_unique h xs yt

/-- Equal cardinality upgrades a scan of distinct keys to a permutation.
This uses no promise that the entries in the scan exhaust the table. -/
theorem full_list {α : Type} {xs ys : List α} (nx : xs.Nodup) (ny : ys.Nodup)
    (inc : xs ⊆ ys) (len : xs.length = ys.length) : xs.Perm ys := by
  classical
  apply (List.perm_ext_iff_of_nodup nx ny).mpr
  intro i
  refine ⟨fun hi => inc hi,fun hi => ?_⟩
  apply Decidable.byContradiction
  intro absent
  have longer := (List.nodup_cons.mpr ⟨absent,nx⟩).length_le_of_subset
    (List.cons_subset.mpr ⟨hi,inc⟩)
  rw [List.length_cons] at longer
  omega

structure Bindings (a : Index) (p : Profile) : Prop where
  shape : Shape a p
  rows : ∀ e ∈ p.actions, Bound a p e (a.row e)
  all : (p.actions.map a.fid).Perm a.ids

theorem bindings_of_scan (t : Table a) (s : Shape a p)
    (scan : ∀ e ∈ p.actions, a.fid e ∈ a.ids ∧ CheckRow a p e (a.row e)) :
    Bindings a p := by
  have rows : ∀ e ∈ p.actions, Bound a p e (a.row e) :=
    fun e he => (check_row_iff s he).mp (scan e he).2
  refine ⟨s,rows,full_list ((actions_nodup s.valid).map_on ?_) t.distinct ?_ ?_⟩
  · intro e he f hf eq
    have same : a.row e = a.row f := congrArg a.read eq
    exact Bound.unique s he hf (rows e he) (same.symm ▸ rows f hf)
  · intro i hi
    obtain ⟨e,he,rfl⟩ := List.mem_map.mp hi
    exact (scan e he).1
  · rw [List.length_map,s.size]

theorem Bindings.present (b : Bindings a p) (he : e ∈ p.actions) : a.fid e ∈ a.ids :=
  b.all.subset (List.mem_map_of_mem he)

theorem Bindings.read (b : Bindings a p) {i : Nat} (hi : i ∈ a.ids) :
    ∃ e ∈ p.actions, a.fid e = i ∧ Bound a p e (a.read i) := by
  obtain ⟨e,he,rfl⟩ := List.mem_map.mp (b.all.symm.subset hi)
  exact ⟨e,he,rfl,b.rows e he⟩


theorem Bound.wire {s : Stage} (b : Bound a p e x) (r : x.kind = .wire s) :
    RowMatches p a.id a.width e s := by
  have role := b.role
  unfold ExactRole at role
  split at role
  · have := r.symm.trans role.1
    contradiction
  · obtain ⟨t,kind,ok,_⟩ := role
    exact (Kind.wire.inj (kind.symm.trans r)) ▸ ok

theorem Bindings.observation (b : Bindings a p) (hj : j < p.stripes) :
    a.observed[j]! = p.head j ∧ (j = 0 → a.first.val = (p.range j).2) := by
  obtain ⟨i,hi,s,kind,phase,ch,rank,first⟩ := b.shape.sampled.2 j
    (by rwa [← b.shape.stripes])
  obtain ⟨e,_,_,row⟩ := b.read hi
  have r := row.wire kind
  have eq : e.index = j := Nat.add_left_cancel (r.channel.symm.trans ch)
  have dir := r.phase.symm.trans phase
  have src : e.source p = p.head e.index := by
    cases e <;> first | rfl | contradiction
  rw [← rank,r.rank,src,eq]
  exact ⟨rfl,fun zero => by rw [← first zero,r.bytes,eq]⟩

theorem Bindings.published (b : Bindings a p) : a.observed = NvlsProof.published p := by
  apply List.ext_getElem
  · rw [b.shape.sampled.1,published_length,b.shape.stripes]
  · intro j hj hk
    have lt : j < p.stripes := by simpa [published_length] using hk
    have same := (b.observation lt).1.trans (published_at lt).symm
    simpa [hj,hk] using same

def Index.isTimer (a : Index) (i : Nat) : Bool :=
  match (a.read i).kind with
  | .timer .. => true
  | .wire .. => false

def Index.atChannel (a : Index) (j i : Nat) : Bool :=
  match (a.read i).kind with
  | .timer .. => false
  | .wire s => s.channel.val == channel a.width.val j

theorem Bindings.timer_count (b : Bindings a p) :
    a.ids.countP a.isTimer = a.k.val := by
  rw [← b.all.countP_eq,List.countP_map,← b.shape.stripes,← NvlsSpec.timer_count b.shape.valid]
  apply List.countP_congr
  intro e he
  have role := (b.rows e he).role
  unfold ExactRole Index.row at role
  split at role
  · next yes => simp [Index.isTimer,role.1,yes]
  · next no =>
    obtain ⟨_,kind,_⟩ := role
    simp [Index.isTimer,kind,no]

def onStripe (j : Nat) (e : Action) : Bool := !e.isTimer && e.index == j

theorem stripe_wires (h : p.valid = true) (hj : j < p.stripes) :
    (p.actions.filter (onStripe j)).Perm (p.inputs j ++ p.returns j) := by
  have same : (p.inputs j ++ p.returns j).Nodup := by
    have clean : (peers p.ranks (p.head j)).Nodup := List.nodup_range.filter _
    refine List.nodup_append.mpr
      ⟨List.Nodup.map (f := Action.send j) (fun _ _ eq => (Action.send.inj eq).2) clean,
        List.Nodup.map (f := Action.deliver j) (fun _ _ eq => (Action.deliver.inj eq).2) clean,?_⟩
    intro x hx y hy
    obtain ⟨_,_,_,rfl⟩ := mem_inputs.mp hx
    obtain ⟨_,_,_,rfl⟩ := mem_returns.mp hy
    nofun
  apply (List.perm_ext_iff_of_nodup ((actions_nodup h).filter _) same).mpr
  intro e
  cases e <;>
    simp [List.mem_filter,onStripe,mem_actions h,Action.Valid,Action.isTimer,Action.index,
      mem_inputs,mem_returns] <;> grind

theorem Bindings.every_channel (b : Bindings a p) (hj : j < p.stripes) :
    a.ids.countP (a.atChannel j) = 2 * (a.n.val - 1) := by
  rw [← b.all.countP_eq,List.countP_map]
  have count : p.actions.countP (onStripe j) = 2 * (a.n.val - 1) := by
    rw [List.countP_eq_length_filter,(stripe_wires b.shape.valid hj).length_eq,
      List.length_append,input_length b.shape.valid,return_length b.shape.valid,b.shape.ranks]
    omega
  rw [← count]
  apply List.countP_congr
  intro e he
  have role := (b.rows e he).role
  unfold ExactRole Index.row at role
  split at role
  · next yes => simp [Index.atChannel,role.1,onStripe,yes]
  · next no =>
    obtain ⟨_,kind,ok,_⟩ := role
    simp [Index.atChannel,kind,onStripe,no,ok.channel,channel]

end NvlsProof
