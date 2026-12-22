import Proof.Nvls.Cover

/-!
The re-import direction uses the actual physical rank table, flow IDs,
typed stage records and resolved wait runs supplied by a compiler. Inactive
head slots are unobservable. Replacing them by the published prefix
preserves the full action sequence, width, service and every wait list.
-/

namespace NvlsProof

open Aeneas Aeneas.Std Result Protocols RustNvls NvlsSpec

/-- Input facts about the emitted table. The first head cycle and first
return width are observations. The two maps hold the C4 service and
the one timer charge for that size and sharing factor. -/
structure Source (a : Index) (p : Profile) (rail : Rail) (hosts : List Nat) : Prop where
  admitted : p.admitted rail hosts = true
  group : a.id.val < 2^30
  ranks : a.n.val = p.ranks
  total : a.total.val = p.total
  stripes : a.k.val = p.stripes
  width : a.width.val = rail.width
  previous : a.previous.val = 0 ∨ a.previous.val = a.width.val
  gpus : a.gpus.val = rail.gpus
  physical : a.hostList = hosts
  samples : a.observed = published p
  slots : a.slots.val.map (·.val) = p.canonical.heads
  first : a.first.val = (p.range 0).2
  ids : (p.actions.map a.fid).Perm a.ids
  rows : ∀ e ∈ p.actions, SourceRow p rail hosts a.enter a.fid a.id a.width e (a.row e)
  outside : ∀ e ∈ p.actions, e.entry = true → Outside a (a.enter (a.row e).source.val)
  delay : ∀ j < p.stripes, (a.delay (p.range j).2).val = rail.service (p.range j).2
  duration : ∀ j < p.stripes, (a.elapsed p j).val = p.duration rail j

variable {a : Index} {p : Profile} {rail : Rail} {hosts : List Nat} {j : Nat} {e : Action}

theorem Source.valid (q : Source a p rail hosts) : p.valid = true :=
  ((admitted_iff ..).mp q.admitted).1

theorem Source.bound (q : Source a p rail hosts) : a.width.val + p.stripes ≤ 2^32 := by
  rw [q.width]
  exact ((admitted_iff ..).mp q.admitted).2.2.2.2.2.2.2.1

theorem Source.sampled (q : Source a p rail hosts) : Sampled a := by
  have h := q.valid
  refine ⟨by rw [q.samples,published_length,q.stripes],?_⟩
  intro j hj
  rw [q.stripes] at hj
  let r := peer (p.head j) 1
  let e := Action.deliver j r
  have he : e ∈ p.actions :=
    (mem_actions h).mpr ⟨hj,peer_bounds _ Nat.zero_lt_one (ranks_two h)⟩
  have hit := q.ids.subset (List.mem_map_of_mem he)
  have row := q.rows e he
  have stage := stageOf_matches h he rfl a.id a.width q.bound
  refine ⟨_,hit,_,row.role,stage.phase,stage.channel,?_,?_⟩
  · rw [stage.rank,q.samples,published_at hj]
    rfl
  · intro zero
    apply UScalar.eq_of_val_eq
    rw [stage.bytes,q.first]
    exact congrArg (fun i => (p.range i).2) zero

theorem Source.shape (q : Source a p rail hosts) : Shape a p.canonical := by
  have h := q.valid
  obtain ⟨_,len,nd,dense,placed,divides,cap,_⟩ := (admitted_iff ..).mp q.admitted
  have counts : a.counts = true := by
    rw [Index.counts,beq_iff_eq,← q.ids.length_eq,List.length_map,actions_length h,q.stripes,q.ranks]
  have dim : Dimensions a.id.val a.n.val a.total.val a.k.val a.counts
      a.width.val a.previous.val a.gpus.val := by
    rw [q.ranks,q.total,q.stripes,q.gpus]
    exact ⟨q.group,cap,ranks_two h,total_pos h,stripes_pos h,
      by have := stripes_bound h;omega,counts,(limits h).2.2.2.2.2.2.2.2.2.2,
      by rw [q.width]; exact ((placed_iff ..).mp placed).1,
      q.previous,q.bound,by rwa [q.width]⟩
  refine ⟨canonical_valid h,q.ranks.symm,q.total.symm,(canonical_stripes h).trans q.stripes.symm,
    q.slots.symm,q.first.symm,dim,q.sampled,?_,?_,?_,?_,?_,?_⟩
  · rw [q.samples]
    exact period_canonical h
  · rw [q.samples,take_canonical]
  · rw [q.physical]
    exact len
  · rwa [q.physical]
  · rwa [q.physical,q.gpus]
  · rwa [q.physical,q.width]

theorem canonical_source (hj : e.index < p.stripes) :
    e.source p.canonical = e.source p := by
  cases e <;> first | rfl | exact canonical_head hj

theorem canonical_target (hj : e.index < p.stripes) :
    e.target p.canonical = e.target p := by
  cases e <;> first | rfl | exact canonical_head hj

theorem canonical_stage (h : p.valid = true) (hj : e.index < p.stripes)
    (id : U64) (width : U32) :
    stageOf p.canonical id width e = stageOf p id width e := by
  have st : stepOf p.canonical e = stepOf p e := by
    cases e <;> simp only [stepOf,Action.index] at hj ⊢ <;> rw [canonical_head hj]
  rw [stageOf,stageOf,canonical_source hj,canonical_range h hj,st]
  rfl

theorem canonical_waits (h : p.valid = true) (he : e ∈ p.actions) (fid : Action → Nat)
    (w : Waits) :
    requiredWaits p.canonical fid e w = requiredWaits p fid e w := by
  have inside : e.inbound p.canonical = e.inbound p := by
    have hj := action_index_lt h he
    cases e with
    | send | deliver => rfl
    | reduce j =>
      rw [Action.inbound,Action.inbound,Profile.inputs,Profile.inputs,
        canonical_head (p := p) (j := j) hj]
      rfl
  have same : payload p.canonical (e.inbound p) = payload p (e.inbound p) := by
    unfold payload
    apply congrArg List.sum
    apply List.map_congr_left
    intro f hf
    have member := (wait_decreases h he (List.mem_append_right _ hf)).1
    rw [Action.bytes,Action.bytes,canonical_range h (action_index_lt h member)]
  rw [requiredWaits,requiredWaits,inside,same]


theorem Index.host_val (a : Index) (r : Nat) : (a.host r).val = a.hostList.getD r 0 := by
  rw [Index.host,Index.hostList,List.getD_eq_getElem?_getD,List.getD_eq_getElem?_getD,
    List.getElem?_map]
  cases a.hosts.val[r]? <;> rfl

/-- The physical binding excludes self-messages even at a restored cut
where the original declaration is unavailable. -/
theorem Bindings.locality (b : Bindings a p) (he : e ∈ p.actions) :
    let x := a.row e
    x.source.val < a.gpus.val ∧ x.target.val < a.gpus.val ∧
    x.source.val / a.width.val = x.target.val / a.width.val ∧
    (x.source = x.target ↔ e.isTimer = true) := by
  have s := b.shape
  obtain ⟨src,dst⟩ := action_bounds s.valid he
  have x := b.rows e he
  dsimp only
  rw [x.source,x.target]
  refine ⟨(s.hostBound src).1,(s.hostBound dst).1,?_⟩
  have left : e.source p < a.hostList.length := by rwa [s.length]
  have right : e.target p < a.hostList.length := by rwa [s.length]
  have same := ((placed_iff ..).mp s.placed).2
  rw [UScalar.eq_equiv,Index.host_val,Index.host_val,
    List.getD_eq_getElem _ _ left,List.getD_eq_getElem _ _ right]
  refine ⟨(same _ (List.getElem_mem left)).trans (same _ (List.getElem_mem right)).symm,?_⟩
  rw [s.unique.getElem_inj_iff,local_iff s.valid he]
  cases e <;> simp [Action.index,Action.isTimer]

theorem Source.charged (q : Source a p rail hosts) (hj : j < p.stripes) :
    word64 (p.duration rail j) = a.elapsed p.canonical j ∧
      1 < (a.elapsed p.canonical j).val := by
  have duration : (a.elapsed p.canonical j).val = p.duration rail j := by
    rw [Index.elapsed,canonical_share q.valid hj,canonical_range q.valid hj]
    exact q.duration _ hj
  have positive := duration_pos (a := rail) q.valid
    ((admitted_iff ..).mp q.admitted).2.2.2.2.2.2.2.2.1 hj
  have reduced := (limits q.valid).2.2.2.2.2.2.2.2.1
  have bound : p.duration rail j < 2^64 := by rw [← duration]; scalar_tac
  rw [UScalar.eq_equiv,word64_val bound,duration]
  omega

theorem Source.bound_row (q : Source a p rail hosts) (he : e ∈ p.actions) :
    Bound a p.canonical e (a.row e) := by
  have row := q.rows e he
  have hj := action_index_lt q.valid he
  refine ⟨?_,?_,?_⟩
  · rw [UScalar.eq_equiv,Index.host_val,q.physical,canonical_source hj,row.source]
  · rw [UScalar.eq_equiv,Index.host_val,q.physical,canonical_target hj,row.target]
  · have role := row.role
    unfold ExactRole
    by_cases timer : e.isTimer = true
    · rw [ite_eq_left timer,(q.charged hj).1] at role
      rw [ite_eq_left timer]
      exact ⟨role,(q.charged hj).2⟩
    · have wire := Bool.eq_false_iff.mpr timer
      rw [ite_eq_right timer] at role
      rw [ite_eq_right timer,canonical_range q.valid hj,q.delay _ hj]
      obtain ⟨lo,hi,sum⟩ := row.service wire
      have member : e ∈ p.canonical.actions := by rwa [canonical_actions q.valid]
      rw [← canonical_stage q.valid hj] at role
      exact ⟨_,role,stageOf_matches q.shape.valid member wire _ _ q.shape.widthBound,
        lo,hi,sum.symm⟩

theorem Source.schedule (q : Source a p rail hosts) : Schedule a p.canonical := by
  refine ⟨⟨q.shape,?_,?_⟩,?_⟩
  · rw [canonical_actions q.valid]
    exact fun _ he => q.bound_row he
  · rw [canonical_actions q.valid]
    exact q.ids
  · rw [canonical_actions q.valid]
    intro e he
    refine ⟨q.outside _ he,?_⟩
    rw [canonical_waits q.valid he]
    exact (q.rows e he).waits

/-- Structural acceptance checks the observed timer charges directly.
Changing d leaves these checks unchanged. The separate timing guards
constrain the latency through the direct links. -/
theorem Accepted.change_latency {d : U64} (run : Accepted a d) (d' : U64) : Accepted a d' :=
  by
    refine ⟨run.header,run.judge,run.timers,?_,run.waits⟩
    intro e he
    obtain ⟨hit,source,target,role⟩ := run.rows e he
    refine ⟨hit,source,target,?_⟩
    unfold CheckRole at role ⊢
    by_cases timer : e.isTimer = true
    · rw [ite_eq_left timer] at role ⊢
      exact role
    · rw [ite_eq_right timer] at role ⊢
      obtain ⟨stage,kind,pos,w⟩ := role
      exact ⟨stage,kind,⟨pos.group,pos.algorithm,pos.size,pos.total,pos.phase,pos.channel,pos.step⟩,w⟩

theorem source_passes (t : Table a) (q : Source a p rail hosts) (d : U64) :
    Accepted a d := by
  have bound := (limits q.valid).2.2.2.2.2.2.2.2.2.1
  have positive := (limits q.valid).2.2.2.2.2.2.2.2.1
  have actual : 0 < (word64 p.reduceNs).val := by rwa [word64_val bound]
  apply Accepted.change_latency (d := word64 p.reduceNs)
  rw [accepted_iff t actual,q.shape.recovered (d := word64 p.reduceNs) (word64_val bound)]
  exact q.schedule

end NvlsProof
