import Proof.Dispatch.Route
import Proof.Dispatch.Started
import Proof.Stage.Progress
import Proof.Stage.OrderSpec

/-! # The stage index agrees with the stage records

The index of a host has two tables, which name the stages that wait for a flow, and the set of
the stages that can start. `StageIndexed` says that all three are what the stage records say.
`StageIndexed.fresh` proves it for the index that a run starts with. -/

namespace DispatchProof.HostArm

open Aeneas Aeneas.Std Result RustTime DaysExecutor DispatchSpec EventProof FelProof.Live
open Model Completion SwitchArm

attribute [local simp] core.result.Result.Insts.CoreOpsTry.branch
  core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual

/-! ## The set of stages that can start -/

/-- The stage has all its inputs and has not started. -/
def startable (stage : Option image.CollectiveStage) : Bool :=
  stage.any fun s => StageSpec.member s.activated (StageProof.required s.dependencies) (StageProof.current s.dependencies)

/-- The positions in the set. -/
abbrev members (set : stage_index.ReleasableStages) : List Nat := set.entries.map (·.val)

private theorem compared (a b : Usize) : core.cmp.OrdUsize.cmp a b = ok (compare a.val b.val) := by
  simp [core.cmp.OrdUsize, core.cmp.impls.OrdUsize.cmp]

private theorem split_set (k : Usize) (es : List (Usize × Unit)) :
    (Entries.split ok core.cmp.OrdUsize.cmp k es = ok none ∧ ∀ e ∈ es, e.1.val ≠ k.val) ∨
    ∃ before after, Entries.split ok core.cmp.OrdUsize.cmp k es = ok (some (before, k, (), after)) ∧
      es = before ++ (k, ()) :: after := by
  induction es with
  | nil => exact .inl ⟨rfl, by simp⟩
  | cons e es ih =>
    obtain ⟨t, ⟨⟩⟩ := e
    by_cases eq : k.val = t.val
    · obtain rfl : k = t := UScalar.eq_of_val_eq eq
      refine .inr ⟨[], es, ?_, rfl⟩
      simp only [Entries.split, bind_ok, compared, Nat.compare_eq_eq.mpr]
    · have other : compare k.val t.val ≠ .eq := fun h => eq (Nat.compare_eq_eq.mp h)
      rcases ih with ⟨run, absent⟩ | ⟨before, after, run, rfl⟩
      · refine .inl ⟨?_, ?_⟩
        · simp only [Entries.split, bind_ok, compared, run]
        · intro e mem
          rcases List.mem_cons.mp mem with rfl | mem
          · exact fun h => eq h.symm
          · exact absent e mem
      · refine .inr ⟨(t, ()) :: before, after, ?_, rfl⟩
        simp only [Entries.split, bind_ok, compared, run]

private theorem place_set (k : Usize) : ∀ (es : List (Usize × Unit)), (es.map (·.1.val)).Pairwise (· < ·) →
    (∀ e ∈ es, e.1.val ≠ k.val) → ∃ out, Entries.place core.cmp.OrdUsize.cmp k () es = ok out ∧
      (out.map (·.1.val)).Pairwise (· < ·) ∧ ∀ p, p ∈ out.map (·.1.val) ↔ p = k.val ∨ p ∈ es.map (·.1.val)
  | [], _, _ => ⟨[(k, ())], rfl, by simp, by simp⟩
  | (t, ⟨⟩) :: es, sorted, absent => by
    rw [List.map_cons, List.pairwise_cons] at sorted
    have ne := absent (t, ()) (List.mem_cons_self ..)
    rcases Nat.lt_or_gt_of_ne ne with less | more
    · obtain ⟨out, run, order, same⟩ := place_set k es sorted.2 fun e mem => absent e (List.mem_cons_of_mem _ mem)
      refine ⟨(t, ()) :: out, ?_, ?_, ?_⟩
      · simp only [Entries.place, compared, bind_ok, Nat.compare_eq_gt.mpr less, run]
      · rw [List.map_cons, List.pairwise_cons]
        refine ⟨fun p mem => ?_, order⟩
        rcases (same p).mp mem with rfl | mem
        · exact less
        · exact sorted.1 p mem
      · intro p; rw [List.map_cons, List.mem_cons, same, List.map_cons, List.mem_cons]; tauto
    · refine ⟨(k, ()) :: (t, ()) :: es, ?_, ?_, ?_⟩
      · simp only [Entries.place, compared, bind_ok, Nat.compare_eq_lt.mpr more]
      · rw [List.map_cons, List.pairwise_cons]
        refine ⟨fun p mem => ?_, by rw [List.map_cons, List.pairwise_cons]; exact sorted⟩
        rcases List.mem_cons.mp mem with rfl | mem
        · exact more
        · exact Nat.lt_trans more (sorted.1 p mem)
      · intro p; simp

private theorem others_set (k : Usize) (es : List (Usize × Unit)) :
    Entries.others ok core.cmp.OrdUsize.cmp k es = ok (es.filter fun e => e.1.val ≠ k.val) := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    obtain ⟨t, ⟨⟩⟩ := e
    simp only [Entries.others, bind_ok, show core.cmp.impls.OrdUsize.cmp k t = compare k.val t.val from same (compared k t),
      ih, List.filter_cons]
    rcases Nat.lt_trichotomy k.val t.val with less | eq | more
    · rw [Nat.compare_eq_lt.mpr less]; simp [Nat.ne_of_gt less]
    · rw [Nat.compare_eq_eq.mpr eq]; simp [eq]
    · rw [Nat.compare_eq_gt.mpr more]; simp [Nat.ne_of_lt more]

private theorem units (set : stage_index.ReleasableStages) :
    (alloc.collections.btree.set.BTreeSet.units set).map (·.1.val) = members set := by
  simp [alloc.collections.btree.set.BTreeSet.units, members, List.map_map, Function.comp_def]

private theorem back (es : List (Usize × Unit)) :
    members (⟨es.map Prod.fst⟩ : alloc.collections.btree.set.BTreeSet Usize alloc.alloc.Global) = es.map (·.1.val) := by
  simp [members, List.map_map, Function.comp_def]

/-- **What `BTreeSet::insert` does to a set of positions.** -/
theorem set_inserted {set set' : stage_index.ReleasableStages} {position : Usize} {fresh : Bool}
    (run : alloc.collections.btree.set.BTreeSet.insert alloc.alloc.Global.Insts.CoreAllocAllocatorClone core.cmp.OrdUsize set position =
      ok (fresh, set')) (sorted : (members set).Pairwise (· < ·)) :
    (members set').Pairwise (· < ·) ∧ ∀ p, p ∈ members set' ↔ p = position.val ∨ p ∈ members set := by
  unfold alloc.collections.btree.set.BTreeSet.insert Entries.insert at run
  rcases split_set position (alloc.collections.btree.set.BTreeSet.units set) with ⟨look, absent⟩ | ⟨before, after, look, eq⟩
  · obtain ⟨out, place, order, mem⟩ := place_set position _ (units set ▸ sorted) absent
    simp only [look, bind_ok, place, uncurry] at run
    cases same run
    exact ⟨by rw [back]; exact order, fun p => by rw [back, mem, units]⟩
  · simp only [look, bind_ok, uncurry] at run
    cases same run
    rw [back, ← eq, units]
    have : position.val ∈ members set := by rw [← units, eq]; simp
    exact ⟨sorted, fun p => ⟨.inr, fun h => h.elim (fun h => h ▸ this) id⟩⟩

/-- **What `BTreeSet::remove` does to a set of positions.** -/
theorem set_removed {set set' : stage_index.ReleasableStages} {position : Usize} {there : Bool}
    (run : alloc.collections.btree.set.BTreeSet.remove alloc.alloc.Global.Insts.CoreAllocAllocatorClone
      (core.borrow.Borrow.Blanket Usize) core.cmp.OrdUsize core.cmp.OrdUsize set position = ok (there, set'))
    (sorted : (members set).Pairwise (· < ·)) :
    (members set').Pairwise (· < ·) ∧ ∀ p, p ∈ members set' ↔ p ≠ position.val ∧ p ∈ members set := by
  unfold alloc.collections.btree.set.BTreeSet.remove Entries.remove at run
  obtain ⟨⟨old, kept⟩, both, run⟩ := bound run
  obtain ⟨_, _, both⟩ := bound both
  have others : Entries.others (core.borrow.Borrow.Blanket Usize).borrow core.cmp.OrdUsize.cmp position
      (alloc.collections.btree.set.BTreeSet.units set) = _ := others_set position _
  rw [others] at both
  simp only [bind_ok] at both
  cases same both
  cases same run
  have eq : ((alloc.collections.btree.set.BTreeSet.units set).filter fun e => e.1.val ≠ position.val).map (·.1.val) =
      (members set).filter fun p => p ≠ position.val := by
    rw [← units, List.filter_map]; rfl
  rw [back, eq]
  exact ⟨sorted.filter _, fun p => by rw [List.mem_filter, decide_eq_true_eq]; exact and_comm⟩

/-- **The set after one stage was written**: the stage is in it exactly if it can start. -/
theorem refreshed {set set' : stage_index.ReleasableStages} {position : Usize} {stage : Option image.CollectiveStage}
    (run : stage_index.ReleasableStages.refresh set position stage = ok set') (sorted : (members set).Pairwise (· < ·)) :
    (members set').Pairwise (· < ·) ∧
      ∀ p, p ∈ members set' ↔ if p = position.val then startable stage = true else p ∈ members set := by
  unfold stage_index.ReleasableStages.refresh at run
  obtain ⟨b, test, run⟩ := bound run
  rw [StageProof.releasable_refines] at test
  have test : startable stage = b := same test
  split at run
  · rename_i yes
    obtain ⟨⟨_, bs⟩, insert, run⟩ := bound run
    cases same run
    obtain ⟨order, mem⟩ := set_inserted insert sorted
    refine ⟨order, fun p => ?_⟩
    rw [mem]
    by_cases h : p = position.val <;> simp [h, test, yes]
  · rename_i no
    obtain ⟨⟨_, bs⟩, remove, run⟩ := bound run
    cases same run
    obtain ⟨order, mem⟩ := set_removed remove sorted
    refine ⟨order, fun p => ?_⟩
    rw [mem]
    by_cases h : p = position.val
    · have : startable stage ≠ true := by rw [test]; exact no
      simp [h, this]
    · simp [h]

/-! ## The tables of the waiting stages -/

abbrev Successors := alloc.collections.btree.map.BTreeMap event.FlowId (alloc.vec.Vec Usize) alloc.alloc.Global

/-- The stages that the table names for a flow. -/
def listed (m : Successors) (flow : event.FlowId) : List Nat :=
  ((m.entries.find? fun e => e.1 = flow).map fun e => e.2.val.map (·.val)).getD []

private theorem compared_flow (a b : event.FlowId) :
    event.FlowId.Insts.CoreCmpOrd.cmp a b = ok (compare a.val b.val) := by
  simp [event.FlowId.Insts.CoreCmpOrd.cmp, core.cmp.impls.OrdU64.cmp]

private theorem find_flow {V : Type} (k : event.FlowId) (es : List (event.FlowId × V)) :
    Entries.find ok event.FlowId.Insts.CoreCmpOrd.cmp k es = ok ((es.find? fun e => e.1 = k).map (·.2)) := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    obtain ⟨t, w⟩ := e
    by_cases eq : k = t
    · subst eq; simp [Entries.find, compared_flow]
    · have other : compare k.val t.val ≠ .eq := fun h => eq (UScalar.eq_of_val_eq (Nat.compare_eq_eq.mp h))
      simp only [Entries.find, bind_ok, compared_flow, ih, List.find?_cons, show decide (t = k) = false by simp [Ne.symm eq]]

theorem listed_get {m : Successors} {flow : event.FlowId} {o : Option (alloc.vec.Vec Usize)}
    (run : alloc.collections.btree.map.BTreeMap.get alloc.alloc.Global.Insts.CoreAllocAllocatorClone
      (core.borrow.Borrow.Blanket event.FlowId) event.FlowId.Insts.CoreCmpOrd event.FlowId.Insts.CoreCmpOrd m flow = ok o) :
    listed m flow = (o.map fun v => v.val.map (·.val)).getD [] := by
  have : Entries.find ok event.FlowId.Insts.CoreCmpOrd.cmp flow m.entries = ok o := run
  rw [find_flow] at this
  cases same this
  simp [listed, Option.map_map, Function.comp_def]

private theorem split_flow {V : Type} (k : event.FlowId) (es : List (event.FlowId × V)) :
    (Entries.split ok event.FlowId.Insts.CoreCmpOrd.cmp k es = ok none ∧ ∀ e ∈ es, e.1 ≠ k) ∨
    ∃ before w after, Entries.split ok event.FlowId.Insts.CoreCmpOrd.cmp k es =
      ok (some (before, k, w, after)) ∧ es = before ++ (k, w) :: after ∧ ∀ e ∈ before, e.1 ≠ k := by
  induction es with
  | nil => exact .inl ⟨rfl, by simp⟩
  | cons e es ih =>
    obtain ⟨t, w⟩ := e
    by_cases eq : k = t
    · subst eq
      refine .inr ⟨[], w, es, ?_, rfl, by simp⟩
      simp only [Entries.split, bind_ok, compared_flow, Nat.compare_eq_eq.mpr]
    · have other : compare k.val t.val ≠ .eq := fun h => eq (UScalar.eq_of_val_eq (Nat.compare_eq_eq.mp h))
      rcases ih with ⟨run, absent⟩ | ⟨before, v, after, run, rfl, first⟩
      · refine .inl ⟨by simp only [Entries.split, bind_ok, compared_flow, run], ?_⟩
        intro e mem
        rcases List.mem_cons.mp mem with rfl | mem
        · exact fun h => eq h.symm
        · exact absent e mem
      · refine .inr ⟨(t, w) :: before, v, after, by simp only [Entries.split, bind_ok, compared_flow, run], rfl, ?_⟩
        intro e mem
        rcases List.mem_cons.mp mem with rfl | mem
        · exact fun h => eq h.symm
        · exact first e mem

private theorem cut_flow {V : Type} (k : event.FlowId) (es : List (event.FlowId × V)) :
    Entries.cut ok event.FlowId.Insts.CoreCmpOrd.cmp k es =
      ok (es.filter (·.1.val < k.val), es.filter (k.val ≤ ·.1.val)) := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    simp only [Entries.cut, bind_ok, compared_flow, ih, List.filter_cons]
    rcases Nat.lt_trichotomy k.val e.1.val with less | eq | more
    · rw [Nat.compare_eq_lt.mpr less]; simp [Nat.not_lt.mpr less.le, less.le]
    · rw [Nat.compare_eq_eq.mpr eq]; simp [eq]
    · rw [Nat.compare_eq_gt.mpr more]; simp [more, Nat.not_le.mpr more]

/-- **`list_successor` names one more stage for one flow.** -/
theorem successor_listed {m m' : Successors} {flow : event.FlowId} {position : Usize}
    (run : stage_index.list_successor m flow position = ok m') (g : event.FlowId) :
    listed m' g = listed m g ++ if g = flow then [position.val] else [] := by
  have pushed : ∀ {v w : alloc.vec.Vec Usize}, alloc.vec.Vec.push v position = ok w → w.val.map (·.val) = v.val.map (·.val) ++ [position.val] :=
    fun run => by rw [Route.pushed run]; simp
  unfold stage_index.list_successor alloc.collections.btree.map.BTreeMap.entry at run
  rcases split_flow flow m.entries with ⟨look, absent⟩ | ⟨before, w, after, look, eq, first⟩
  · simp only [look, bind_ok, cut_flow, uncurry, alloc.collections.btree.map.entry.Entry.or_default,
      alloc.vec.Vec.Insts.CoreDefaultDefault.default] at run
    obtain ⟨v, push, run⟩ := bound run
    cases same run
    have value := pushed push
    simp only [listed, alloc.collections.btree.map.entry.Entry.close, List.find?_append, List.find?_cons, List.find?_filter]
    by_cases h : g = flow
    · subst h
      have none1 : m.entries.find? (fun e => decide (e.1 = g)) = none := List.find?_eq_none.mpr fun e mem => by simp [absent e mem]
      have none2 : m.entries.find? (fun e => decide (e.1.val < g.val) && decide (e.1 = g)) = none :=
        List.find?_eq_none.mpr fun e mem => by simp [absent e mem]
      simp [none1, none2, value]
    · have apart : g.val ≠ flow.val := fun eq => h (UScalar.eq_of_val_eq eq)
      have keep : ∀ q : event.FlowId × alloc.vec.Vec Usize → Bool, (∀ e, e.1 = g → q e = true) →
          m.entries.find? (fun e => q e && decide (e.1 = g)) = m.entries.find? fun e => decide (e.1 = g) := fun q all =>
        congrArg (fun p => List.find? p m.entries) (funext fun e => by by_cases eq : e.1 = g <;> simp [eq, all e])
      have drop : ∀ q : event.FlowId × alloc.vec.Vec Usize → Bool, (∀ e, e.1 = g → q e = false) →
          m.entries.find? (fun e => q e && decide (e.1 = g)) = none := fun q off =>
        List.find?_eq_none.mpr fun e _ => by by_cases eq : e.1 = g <;> simp [eq, off e]
      simp only [h, ite_false, List.append_nil, show decide (flow = g) = false by simp [Ne.symm h]]
      refine congrArg (fun o : Option (event.FlowId × alloc.vec.Vec Usize) => (o.map fun e => e.2.val.map (·.val)).getD []) ?_
      rcases Nat.lt_or_gt_of_ne apart with less | more
      · exact (congrArg₂ Option.or (keep _ fun e eq => by simp [eq, less])
          (drop (fun e => decide (flow.val ≤ e.1.val)) fun e eq => by simp [eq, less])).trans (by simp)
      · exact (congrArg₂ Option.or (drop (fun e => decide (e.1.val < flow.val)) fun e eq => by simp [eq, more.le])
          (keep _ fun e eq => by simp [eq, more.le])).trans (by simp)
  · simp only [look, bind_ok, uncurry, alloc.collections.btree.map.entry.Entry.or_default] at run
    obtain ⟨v, push, run⟩ := bound run
    cases same run
    have value := pushed push
    have none1 : ∀ h : g = flow, before.find? (fun e => decide (e.1 = g)) = none := fun h =>
      List.find?_eq_none.mpr fun e mem => by simp [h, first e mem]
    simp only [listed, alloc.collections.btree.map.entry.Entry.close, eq, List.find?_append, List.find?_cons]
    by_cases h : g = flow
    · subst h; simp [none1 rfl, value]
    · simp [h, Ne.symm h]

/-! ## What the stage records say -/

/-- The flows that a stage waits for on one side. -/
def parents (joins : Slice event.FlowId) (p : image.StagePredecessors) : List event.FlowId :=
  match p with
  | .One flow => [flow]
  | p => match (image.StagePredecessors.join_run p joins).match with
    | .ok run => run.val
    | _ => []

/-- **The stages below `count` that wait for `flow`**, in the order of the table, once for each time that the
    stage names the flow. `side` is the local or the inbound part of the dependencies. -/
def awaiting (joins : Slice event.FlowId) (side : image.StageDependencies → image.StagePredecessors) (stages : List (Option image.CollectiveStage))
    (count : Nat) (flow : event.FlowId) : List Nat :=
  (List.range count).flatMap fun p =>
    List.replicate (((stages[p]?.join).elim [] fun s => parents joins (side s.dependencies)).count flow) p

/-- The set holds the stages below `count` that can start, in ascending order. -/
def FreshSet (stages : List (Option image.CollectiveStage)) (count : Nat) (set : stage_index.ReleasableStages) : Prop :=
  (members set).Pairwise (· < ·) ∧ ∀ p, p ∈ members set ↔ p < count ∧ startable stages[p]?.join = true

/-- **The tables and the set of an index agree with the stage records of its host.** `count` is the number of its senders. -/
def Viewed (joins : Slice event.FlowId) (count : Nat) (stages : List (Option image.CollectiveStage)) (views : Option stage_index.StageViews) : Prop :=
  match views with
  | none => ∀ p < count, stages[p]?.join = none
  | some views => (∀ flow, listed views.local_successors flow = awaiting joins (·.local) stages count flow) ∧
      (∀ flow, listed views.inbound_successors flow = awaiting joins (·.inbound) stages count flow) ∧
      FreshSet stages count views.releasable

/-- **The index of a host agrees with its stage records.** -/
abbrev StageIndexed (joins : Slice event.FlowId) (count : Nat) (stages : List (Option image.CollectiveStage)) (index : stage_index.HostStageIndex) : Prop :=
  Viewed joins count stages index.stage_views

theorem named_succ {joins side} {stages : List (Option image.CollectiveStage)} {count : Nat} {flow : event.FlowId} :
    awaiting joins side stages (count + 1) flow = awaiting joins side stages count flow ++
      List.replicate (((stages[count]?.join).elim [] fun s => parents joins (side s.dependencies)).count flow) count := by
  simp [awaiting, List.range_succ, List.flatMap_append]

/-! ## The index that a run starts with -/

/-- **`list_successors` names one more stage for each of its flows.** -/
theorem successors_listed {m m' : Successors} {p : image.StagePredecessors} {joins : Slice event.FlowId} {position : Usize}
    (run : stage_index.list_successors m p joins position = ok m') (g : event.FlowId) :
    listed m' g = listed m g ++ List.replicate ((parents joins p).count g) position.val := by
  have one : ∀ {m m' : Successors} {flow : event.FlowId}, stage_index.list_successor m flow position = ok m' →
      listed m' g = listed m g ++ List.replicate ([flow].count g) position.val := by
    intro m m' flow run
    rw [successor_listed run g]
    by_cases h : g = flow
    · subst h; simp
    · simp [h, Ne.symm h]
  have loop : ∀ (f : Successors → Usize → Slice event.FlowId → Usize → Result Successors),
      (∀ m position s i, f m position s i = if i < Slice.len s then do
          let fi ← Slice.index_usize s i
          let m1 ← stage_index.list_successor m fi position
          let j ← i + 1#usize
          f m1 position s j
        else ok m) →
      ∀ (rest : List event.FlowId) {m m' : Successors} {s : Slice event.FlowId} {i : Usize}, s.val.drop i.val = rest →
      f m position s i = ok m' → listed m' g = listed m g ++ List.replicate (rest.count g) position.val := by
    intro walk step rest
    induction rest with
    | nil =>
      intro m m' s i done run
      rw [step] at run
      have out : ¬i < Slice.len s := by
        have := List.drop_eq_nil_iff.mp done
        simp only [UScalar.lt_equiv, Slice.len_val]; simp only [Slice.length]; omega
      rw [ite_eq_right out] at run
      cases same run; simp
    | cons f rest ih =>
      intro m m' s i more run
      rw [step] at run
      have inside : i.val < s.val.length := by
        by_contra out
        rw [List.drop_eq_nil_of_le (Nat.le_of_not_lt out)] at more; cases more
      have less : i < Slice.len s := by simp only [UScalar.lt_equiv, Slice.len_val]; exact inside
      rw [ite_eq_left less] at run
      obtain ⟨fi, read, run1⟩ := bound run
      obtain ⟨m1, more1, run2⟩ := bound run1
      obtain ⟨j, add, run3⟩ := bound run2
      clear run run1 run2
      have here : f = fi ∧ s.val.drop (i.val + 1) = rest := by
        have := Start.drop_at (Start.slice_at read)
        rw [more] at this
        exact ⟨(List.cons.inj this).1, (List.cons.inj this).2.symm⟩
      obtain ⟨rfl, more⟩ := here
      rw [ih (by rw [Start.next add]; exact more) run3, one more1, List.append_assoc, List.replicate_append_replicate,
        ← List.count_append]; rfl
  cases p with
  | None =>
    obtain ⟨r, slice, run⟩ := bound run
    have := loop stage_index.list_successors_loop0 (fun _ _ _ _ => by rw [stage_index.list_successors_loop0]) _ rfl run
    simpa [parents, slice] using this
  | One flow => exact one run
  | Join first count =>
    obtain ⟨r, slice, run⟩ := bound run
    have := loop stage_index.list_successors_loop1 (fun _ _ _ _ => by rw [stage_index.list_successors_loop1]) _ rfl run
    simpa [parents, slice] using this

/-- What the host reads at a position. -/
theorem stage_of {s : image.HostState} {position : Usize} {o : Option image.CollectiveStage}
    (run : image.HostState.stage s position = ok o) : o = s.stages.val[position.val]?.join := by
  unfold image.HostState.stage at run
  obtain ⟨o1, get, run⟩ := bound run
  have get : s.stages.val[position.val]? = o1 := by
    simpa [core.slice.Slice.get, core.slice.index.SliceIndexUsizeSlice, core.slice.index.Usize.get, alloc.vec.Vec.deref] using get
  subst get
  obtain ⟨o2, copy, run⟩ := bound run
  have copy : o2 = s.stages.val[position.val]? := by
    cases look : s.stages.val[position.val]? <;> rw [look] at copy <;>
      simpa [core.option.OptionShared0T.copied, core.option.Option.Insts.CoreMarkerCopy, eq_comm] using copy
  rw [← same run, copy]

theorem dependencies_of {s : image.HostState} {position : Usize} {o : Option image.StageDependencies}
    (run : image.HostState.stage_dependencies s position = ok o) :
    o = (s.stages.val[position.val]?.join).map (·.dependencies) := by
  unfold image.HostState.stage_dependencies at run
  obtain ⟨o1, read, run⟩ := bound run
  rw [← stage_of read]
  cases o1 <;> simpa [core.option.Option.map, image.HostState.stage_dependencies.closure.Insts.CoreOpsFunctionFnOnceTupleCollectiveStageStageDependencies,
    image.HostState.stage_dependencies.closure.Insts.CoreOpsFunctionFnOnceTupleCollectiveStageStageDependencies.call_once, eq_comm] using run

private theorem views_built {s : image.HostState} {joins : Slice event.FlowId} : ∀ (n : Nat) {views out : stage_index.StageViews}
    {staged flag : Bool} {position : Usize}, s.generators.val.length - position.val = n → position.val ≤ s.generators.val.length →
    stage_index.StageViews.build_loop s joins views staged position = ok (out, flag) →
    (∀ flow, listed views.local_successors flow = awaiting joins (·.local) s.stages.val position.val flow) →
    (∀ flow, listed views.inbound_successors flow = awaiting joins (·.inbound) s.stages.val position.val flow) →
    FreshSet s.stages.val position.val views.releasable →
    (staged = false → ∀ p < position.val, s.stages.val[p]?.join = none) →
    (∀ flow, listed out.local_successors flow = awaiting joins (·.local) s.stages.val s.generators.val.length flow) ∧
    (∀ flow, listed out.inbound_successors flow = awaiting joins (·.inbound) s.stages.val s.generators.val.length flow) ∧
    FreshSet s.stages.val s.generators.val.length out.releasable ∧
    (flag = false → ∀ p < s.generators.val.length, s.stages.val[p]?.join = none) := by
  intro n
  induction n with
  | zero =>
    intro views out staged flag position left within run one two three four
    rw [stage_index.StageViews.build_loop] at run
    have past : ¬position < alloc.vec.Vec.len s.generators := by
      simp only [UScalar.lt_equiv, alloc.vec.Vec.len_val]; simp only [alloc.vec.Vec.length]; omega
    rw [ite_eq_right past] at run
    cases same run
    have eq : position.val = s.generators.val.length := by omega
    rw [eq] at one two three four
    exact ⟨one, two, three, four⟩
  | succ n ih =>
    intro views out staged flag position left within run one two three four
    rw [stage_index.StageViews.build_loop] at run
    have more : position < alloc.vec.Vec.len s.generators := by
      simp only [UScalar.lt_equiv, alloc.vec.Vec.len_val]; simp only [alloc.vec.Vec.length]; omega
    rw [ite_eq_left more] at run
    obtain ⟨o, read, run1⟩ := bound run
    obtain ⟨⟨views1, staged1⟩, step, run2⟩ := bound run1
    simp only [uncurry] at run2
    obtain ⟨j, add, run3⟩ := bound run2
    clear run run1 run2
    have jv := Start.next add
    have here := dependencies_of read
    refine ih (by omega) (by omega) run3 ?_ ?_ ?_ ?_ <;> rw [jv]
    all_goals
      cases stage : s.stages.val[position.val]?.join with
      | none =>
        rw [stage] at here
        subst here
        cases same step
        first
        | (intro flow; rw [named_succ, stage]; first | (rw [one]; simp) | (rw [two]; simp))
        | (refine ⟨three.1, fun p => ?_⟩
           rw [three.2 p]
           by_cases eq : p = position.val
           · subst eq; simp [stage, startable]
           · exact and_congr_left fun _ => by omega)
        | (intro off p less
           by_cases eq : p = position.val
           · subst eq; exact stage
           · exact four off p (by omega))
      | some record =>
        rw [stage] at here
        subst here
        simp only [Option.map_some] at step
        obtain ⟨m1, first', step1⟩ := bound step
        obtain ⟨m2, second, step2⟩ := bound step1
        obtain ⟨o1, again, step3⟩ := bound step2
        obtain ⟨rs, fresh, step4⟩ := bound step3
        cases same step4
        have o1v := stage_of again
        first
        | (intro flow; rw [named_succ, stage, successors_listed first' flow, one]; rfl)
        | (intro flow; rw [named_succ, stage, successors_listed second flow, two]; rfl)
        | (obtain ⟨order, all⟩ := refreshed fresh three.1
           refine ⟨order, fun p => ?_⟩
           rw [all p, o1v]
           by_cases eq : p = position.val
           · subst eq; simp
           · rw [ite_eq_right eq, three.2 p]
             exact and_congr_left fun _ => by omega)
        | (intro off; cases off)

/-- **The index that a run starts with agrees with the stage records of its host.** -/
theorem built_indexed {s : image.HostState} {joins : Slice event.FlowId} {i : stage_index.HostStageSlot}
    (run : stage_index.HostStageSlot.build s joins = ok i) :
    StageIndexed joins s.generators.val.length s.stages.val i.index := by
  unfold stage_index.HostStageSlot.build at run
  obtain ⟨index, build, run1⟩ := bound run
  obtain ⟨_, _, run2⟩ := bound run1
  cases same run2
  unfold stage_index.HostStageIndex.build at build
  obtain ⟨_, _, build1⟩ := bound build
  obtain ⟨_, _, build2⟩ := bound build1
  obtain ⟨_, _, build3⟩ := bound build2
  obtain ⟨b, empty, build4⟩ := bound build3
  obtain ⟨o, views, build5⟩ := bound build4
  obtain ⟨_, _, build6⟩ := bound build5
  cases same build6
  split at views
  · rename_i yes
    cases same views
    have nil : s.stages.val = [] := by
      unfold alloc.vec.Vec.is_empty at empty
      have := same empty
      simp_all
    intro p _
    simp [nil]
  · unfold stage_index.StageViews.build stage_index.StageViews.Insts.CoreDefaultDefault.default
      stage_index.ReleasableStages.Insts.CoreDefaultDefault.default
      alloc.collections.btree.map.BTreeMapKVGlobal.Insts.CoreDefaultDefault.default
      alloc.collections.btree.set.BTreeSetTGlobal.Insts.CoreDefaultDefault.default at views
    simp only [bind_ok] at views
    obtain ⟨⟨v, flag⟩, loop, views1⟩ := bound views
    simp only [uncurry] at views1
    obtain ⟨one, two, three, four⟩ := views_built _ rfl (by simp) loop (fun _ => by simp [listed, awaiting])
      (fun _ => by simp [listed, awaiting]) ⟨by simp [members], by simp [members]⟩ (by simp)
    split at views1
    · cases same views1; exact ⟨one, two, three⟩
    · rename_i no
      cases same views1; exact four (by simpa using no)

end DispatchProof.HostArm
