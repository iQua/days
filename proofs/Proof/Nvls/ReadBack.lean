import Proof.Nvls.Source
import Proof.Nvls.Observe
import Proof.Recursive.ReadBack

/-!
Read the actual participant ordering, all three classes of NVLS stage
and the bookending compute groups at their absolute IDs in the captured
image. The typed record includes the measured C4 delay split. Projecting
that record checks the full row and every predecessor lookup.
-/

namespace NvlsWitness

open Aeneas Aeneas.Std NvlsProof NvlsSpec

private def tagOf (t : RustNvls.image.RendezvousStage) : RustRecursive.image.RendezvousStage :=
  { task := t.task, slots := t.slots, consumes := t.consumes
    connection := t.connection, chunk := t.chunk }

private def record (s : Stage) : RecursiveProof.Stage :=
  { collective_id := s.collective_id, algorithm := s.algorithm, channel := s.channel
    group_size := s.group_size, declared_total_bytes := s.declared_total_bytes
    rank := s.rank, phase := s.phase, step := s.step
    chunk_policy := s.chunk_policy, channel_policy := s.channel_policy
    chunk_offset_bytes := s.chunk_offset_bytes, chunk_bytes := s.chunk_bytes
    rendezvous := s.rendezvous.map tagOf }

private theorem record_injective : Function.Injective record := by
  intro x y same
  have tags : x.rendezvous = y.rendezvous := by
    have eq : x.rendezvous.map tagOf = y.rendezvous.map tagOf :=
      congrArg RustRecursive.image.CollectiveStageIdentity.rendezvous same
    apply Option.map_injective _ eq
    intro a b h
    cases a; cases b; cases h; rfl
  cases x; cases y; cases tags; cases same; rfl

def roleOf : Kind → List Nat
  | .timer id rank size duration => [1,id.val,size.val,rank.val,duration.val]
  | .wire s => RecursiveWitness.roleOf (record s)

theorem roleOf_injective : Function.Injective roleOf := by
  intro lhs rhs eq
  cases lhs with
  | wire x =>
    cases rhs with
    | timer => simp [roleOf,RecursiveWitness.roleOf] at eq
    | wire y =>
      exact congrArg Kind.wire (record_injective (RecursiveWitness.roleOf_injective eq))
  | timer id rank size duration =>
    cases rhs with
    | wire => simp [roleOf,RecursiveWitness.roleOf] at eq
    | timer =>
      simp only [roleOf,List.cons.injEq] at eq
      simp only [Kind.timer.injEq,UScalar.eq_equiv]
      tauto

def projected (i : Nat) (x : IndexedRow) : Row :=
  let carrier := match x.kind with
    | .timer .. => [2,0,0]
    | .wire s => [3,s.chunk_bytes.val,x.lead.val,x.lane.val]
  ⟨roleOf x.kind,[i,x.source.val,x.target.val,x.source.val,x.target.val,0,0,0],
    carrier,x.acks,x.inbound,[x.required,0,0,(x.acks.isEmpty && x.inbound.isEmpty).toNat]⟩

def indexed (e : Action) : IndexedRow :=
  let src := hosts.getD (e.source p) 0
  let dst := hosts.getD (e.target p) 0
  let w := waits p e (enter src)
  let l := lane p a (e.source p) (e.target p)
  let s := a.service (p.range e.index).2
  let k := if e.isTimer then
      Kind.timer (word64 (timerId 0 e.index)) 0#u32 1#u32 (word64 (p.duration a e.index))
    else Kind.wire (stageOf p 0#u64 4#u32 e)
  ⟨k,word64 src,word64 dst,w.1,w.2.1,w.2.2,
    word64 (if e.isTimer then 0 else l),word64 (if e.isTimer then 0 else s-l)⟩

def terminal (id duration : U64) (r : Nat) (w : Waits) : IndexedRow :=
  ⟨.timer id (word32 r) 4#u32 duration,word64 r,word64 r,w.1,w.2.1,w.2.2,0#u64,0#u64⟩

def readStage (i : Nat) : IndexedRow :=
  match p.actions[i]? with
  | some e => indexed e
  | none =>
    if i < 32 then terminal 0#u64 2000#u64 (i-28) ([],[],0)
    else terminal 1#u64 1000#u64 (i-32) (finish p hosts (i-32))

def observed : Index where
  id := 0#u64
  n := 4#u32
  total := 151073#u64
  k := 4#u64
  width := 4#u32
  previous := 0#u32
  gpus := 8#u64
  first := 65536#u64
  samples := Slice.from [2#u32,0#u32,2#u32,0#u32] (by simp only [List.length_cons,List.length_nil];scalar_tac)
  slots := Slice.from [2#u32,0#u32] (by simp only [List.length_cons,List.length_nil];scalar_tac)
  hosts := Slice.from [3#u64,1#u64,0#u64,2#u64] (by simp only [List.length_cons,List.length_nil];scalar_tac)
  ids := List.range 28
  fid := flowId p
  read := readStage
  enter := enter
  delay b := word64 (a.service b)
  duration b c := word64 (timer a.rate p.reduceNs b c)

theorem indexed_read {e : Action} (he : e ∈ p.actions) :
    observed.row e = indexed e := by
  change readStage (p.actions.idxOf e) = _
  have lt := List.idxOf_lt_length_of_mem he
  rw [readStage,List.getElem?_eq_getElem lt,List.getElem_idxOf lt]

theorem observed_table : NvlsProof.Table observed := by
  refine ⟨List.nodup_range,?_,?_,?_,?_,?_,?_⟩
  · intro i hi
    have : i < 28 := List.mem_range.mp hi
    omega
  all_goals decide +kernel

theorem projected_read :
    ∀ i ∈ List.range 36, captured.rows[i]? = some (projected i (observed.read i)) := by
  decide +kernel

theorem observed_bounds : ∀ i ∈ List.range 36,
    ∀ prior ∈ (observed.read i).acks ++ (observed.read i).inbound, prior < 36 := by
  decide +kernel


theorem observed_role {p : Profile} {a : Rail} {hosts : List Nat} {e : Action} {width : U32}
    (h : p.admitted a hosts = true) (he : e ∈ p.actions) (hw : width.val = a.width) :
    role p a e = roleOf (if e.isTimer then
      .timer (word64 (timerId 0 e.index)) 0#u32 1#u32 (word64 (p.duration a e.index))
    else .wire (stageOf p 0#u64 width e)) := by
  obtain ⟨v,_,_,_,_,_,_,bound,_,_,_,_,_,charges⟩ := (admitted_iff ..).mp h
  have hj := action_index_lt v he
  by_cases timer : e.isTimer = true
  · have high : e.index < 2^32 := by have := stripes_bound v; omega
    have num := timerId_bound (i := 0) (by decide) high
    have charge := (charges _ hj).2.2.2.1
    rw [ite_eq_left timer,roleOf,word64_val (x := timerId 0 e.index) (by omega),word64_val charge]
    cases e <;> first | rfl | contradiction
  · have ok := stageOf_matches v he (Bool.eq_false_iff.mpr timer) 0#u64 width (by rwa [hw])
    rw [ite_eq_right timer]
    simp only [roleOf,record,RecursiveWitness.roleOf,ok.size,ok.total,ok.rank,ok.channel,
      ok.step,ok.offset,ok.bytes,hw]
    cases e <;> first | rfl | contradiction

theorem observed_rows : ∀ e ∈ p.actions,
    SourceRow p a hosts enter (flowId p) 0#u64 4#u32 e (observed.row e) := by
  have src : ∀ e ∈ p.actions, (indexed e).source.val = hosts.getD (e.source p) 0 := by decide +kernel
  have dst : ∀ e ∈ p.actions, (indexed e).target.val = hosts.getD (e.target p) 0 := by decide +kernel
  have cost : ∀ e ∈ p.actions, e.isTimer = false →
      0 < (indexed e).lane.val ∧ 0 < (indexed e).lead.val ∧
      (indexed e).lane.val + (indexed e).lead.val = a.service (p.range e.index).2 := by decide +kernel
  intro e he
  rw [indexed_read he]
  refine ⟨src e he,dst e he,rfl,cost e he,?_⟩
  rw [src e he]
  exact ⟨.refl _,.refl _,rfl⟩

theorem observed_source : Source observed p a hosts := by
  refine ⟨admitted,by decide,rfl,rfl,rfl,rfl,.inl rfl,rfl,rfl,rfl,rfl,rfl,
    ?_,observed_rows,?_,?_,?_⟩
  · exact List.Perm.of_eq (by decide +kernel)
  · intro e _ _ i hi
    change i ∈ [28+(observed.row e).source.val] ++ [] at hi
    simp only [List.append_nil,List.mem_singleton] at hi
    change i ∉ List.range 28
    rw [hi,List.mem_range]
    omega
  · have limit := ((admitted_iff ..).mp admitted).2.2.2.2.2.2.2.2.2.2.2.2.2
    intro j hj
    exact word64_val (limit _ hj).2.2.1
  · have limit := ((admitted_iff ..).mp admitted).2.2.2.2.2.2.2.2.2.2.2.2.2
    intro j hj
    exact word64_val (limit _ hj).2.2.2.1

def Faithful (x : Capture) (i : Nat) : Prop :=
  x.rows[i]? = some (projected i (observed.read i)) ∧
    ∀ prior ∈ (observed.read i).acks ++ (observed.read i).inbound,
      x.rows[prior]? = some (projected prior (observed.read prior))

theorem faithful {i : Nat} (hi : i < captured.rows.length) : Faithful captured i := by
  rw [size] at hi
  have mem := List.mem_range.mpr hi
  exact ⟨projected_read i mem,fun prior hp =>
    projected_read prior (List.mem_range.mpr (observed_bounds _ mem _ hp))⟩

structure Rechecked (x : Capture) : Prop where
  count : x.rows.length = 36
  index : NvlsProof.Table observed
  source : Source observed p a hosts
  checked : Accepted observed 37#u64
  schedule : Schedule observed p
  lookup : ∀ i < x.rows.length, Faithful x i
  result : ∀ j < p.stripes, ∀ r < p.ranks, (p.result j r).Perm (List.range p.ranks)

theorem rechecked : Rechecked captured := by
  refine ⟨size,observed_table,observed_source,source_passes observed_table observed_source _,
    ?_,fun _ hi => faithful hi,fun j _ _ hr => result_perm valid j hr⟩
  exact observed_source.schedule

end NvlsWitness
