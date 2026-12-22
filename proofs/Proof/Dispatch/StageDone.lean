import Proof.Dispatch.Releases
import Proof.Dispatch.StageArrival
import Proof.Dispatch.TickOwner

/-! # The end of a stage of a host, on the shipped code

The timer of a compute stage or of a stage message ends its stage. The sender becomes
`Finished`, and the stages of the host that wait for it count one more local completion.
`locally_completed` is the part of `complete_local_successors`. `compute_ticked` and `notify_ticked` are
the two shipped handlers up to the release of the next stages. -/

namespace DispatchProof.HostArm

open Aeneas Aeneas.Std Result RustTime DaysExecutor DispatchSpec EventProof FelProof.Live
open Model Completion SwitchArm Sizes

attribute [local simp] core.result.Result.Insts.CoreOpsTry.branch
  core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual

/-- **One stage after a local completion**: only its count of completions changes. -/
theorem completed_stage {stage : Option image.CollectiveStage} {flow done : event.FlowId}
    {signal : scalar.CompletionSignal} {cause : scalar.PendingCollectiveProgress} {next : image.CollectiveStage}
    (run : scalar.complete_stage stage flow done signal = ok (some (cause, next))) :
    ∃ s count, stage = some s ∧ next = { s with dependencies := { s.dependencies with local_completed := count } } := by
  unfold scalar.complete_stage at run
  cases stage with
  | none => cases same run
  | some s =>
  obtain ⟨⟨o, deps⟩, step, run⟩ := bound run
  cases o with
  | none => cases same run
  | some c =>
  cases same run
  unfold scalar.stage.complete at step
  obtain ⟨b, _, step⟩ := bound step
  split at step
  · cases same step
  obtain ⟨count, _, step⟩ := bound step
  obtain ⟨_, _, step⟩ := bound step
  cases same step
  exact ⟨s, count, rfl, rfl⟩

/-- **The stages that wait for a finished flow count it**, from the success of the call. The
    index only learns which stages can now be released. -/
theorem locally_completed {fixed : image.CollectiveStage → image.CollectiveStage}
    (blind : ∀ (s : image.CollectiveStage) count, fixed { s with dependencies := { s.dependencies with
      local_completed := count } } = fixed s)
    {gens gens' : stage_index.ProbedTable image.FlowGeneratorState}
    {stages stages' : stage_index.ProbedTable (Option image.CollectiveStage)} {index index' : stage_index.HostStageIndex}
    {done : event.FlowId} {signal : scalar.CompletionSignal} {causes causes' : scalar.PendingCauses}
    (run : scalar.complete_local_successors gens stages index done signal causes = ok (gens', stages', index', causes')) :
    gens' = gens ∧ Counts' fixed stages.items.val stages'.items.val ∧
      index'.generators_by_flow = index.generators_by_flow ∧ (Keyed causes → Keyed causes') := by
  have loop : ∀ (gens : Slice image.FlowGeneratorState) (successors : alloc.vec.Vec Usize)
      (back : Slice (Option image.CollectiveStage) → Slice (Option image.CollectiveStage))
      (l : Slice (Option image.CollectiveStage)) (causes : scalar.PendingCauses)
      (releasable : stage_index.ReleasableStages) (i : Usize),
      Holds (scalar.complete_local_successors_loop back gens l done signal causes successors releasable i)
        fun res => (Keyed causes → Keyed res.1) ∧ ((∀ s, back s = s) → Counts' fixed l.val res.2.2.val) := by
    intro gens successors
    refine scalar.complete_local_successors_loop.fixpoint_induct gens done signal successors
      (fun loop => ∀ (back : Slice (Option image.CollectiveStage) → Slice (Option image.CollectiveStage))
        (l : Slice (Option image.CollectiveStage)) causes releasable i, Holds (loop back l causes releasable i)
        fun res => (Keyed causes → Keyed res.1) ∧ ((∀ s, back s = s) → Counts' fixed l.val res.2.2.val)) ?_ ?_
    · repeat' apply Aeneas.DspecInduction.curry_admissible
      repeat' (first | exact Holds.call _ | (apply Lean.Order.admissible_pi; intro))
    · intro loop step back l causes releasable i res run
      beta_reduce at run
      dsimp only at run
      split at run
      · obtain ⟨position, _, run1⟩ := bound run
        obtain ⟨g, _, run2⟩ := bound run1
        obtain ⟨stage, look, run3⟩ := bound run2
        obtain ⟨o, count, run4⟩ := bound run3
        clear run run1 run2 run3
        cases o with
        | none =>
          obtain ⟨_, eq, run5⟩ := bound run4
          cases same eq
          simp only [uncurry] at run5
          obtain ⟨_, _, run6⟩ := bound run5
          exact step _ _ _ _ _ res run6
        | some p =>
        obtain ⟨cause, next⟩ := p
        obtain ⟨⟨s2, causes1, releasable1, back1⟩, write, run5⟩ := bound run4
        clear run4
        simp only [uncurry] at write
        obtain ⟨⟨t, set_back⟩, set, write⟩ := bound write
        obtain ⟨_, push, write⟩ := bound write
        obtain ⟨_, _, write⟩ := bound write
        cases same write
        obtain ⟨items, rfl⟩ := stage_set set
        obtain ⟨s, n, rfl, rfl⟩ := completed_stage count
        have was := stage_read look
        simp only [uncurry] at run5
        obtain ⟨_, _, run6⟩ := bound run5
        obtain ⟨keys, moved⟩ := step _ _ _ _ _ res run6
        refine ⟨fun keyed => keys (keyed.push push), fun keeps => ?_⟩
        have rest := moved (fun s => keeps s)
        rw [items] at rest
        exact (Counts'.set was (blind s n) rfl).trans rest
      · cases same run
        exact ⟨id, fun keeps => by rw [keeps]; exact .refl _⟩
  unfold scalar.complete_local_successors at run
  obtain ⟨⟨o, give⟩, look, run1⟩ := bound run
  clear run
  have table : ∀ o, (give o).generators_by_flow = index.generators_by_flow := by
    unfold stage_index.HostStageIndex.local_successors_of at look
    cases views : index.stage_views with
    | none =>
      rw [views] at look
      obtain ⟨_, _, look⟩ := bound look
      cases same look; exact fun _ => rfl
    | some views' =>
      rw [views] at look
      obtain ⟨o', _, look⟩ := bound look
      cases o' with
      | none => obtain ⟨_, _, look⟩ := bound look; cases same look; exact fun _ => rfl
      | some _ =>
        obtain ⟨_, _, look⟩ := bound look
        obtain ⟨_, _, look⟩ := bound look
        cases same look; exact fun _ => rfl
  cases o with
  | none => cases same run1; exact ⟨rfl, .refl _, table _, id⟩
  | some p =>
  obtain ⟨successors, releasable⟩ := p
  simp only [uncurry] at run1
  obtain ⟨⟨causes1, releasable1, l'⟩, all, run2⟩ := bound run1
  cases same run2
  obtain ⟨keys, moved⟩ := loop gens.items successors _ stages.items causes releasable 0#usize _ all
  exact ⟨rfl, moved (fun _ => rfl), table _, keys⟩

/-- The timer is the one that the sender waits for, and the sender is `Finished` after it. -/
theorem timer_closed {e e' : image.ScheduledEmission} {host : event.NodeId} {flow : event.FlowId} {a : Raw}
    (run : scalar.stage.finish e host flow a = ok (.Ok (), e')) :
    e.status = .Scheduled ∧ e.payload = a.payload ∧ e.departure_time_ns = a.key.time_ns ∧
      e' = { e with status := .Finished } := by
  unfold scalar.stage.finish at run
  obtain ⟨b, one, run⟩ := bound run
  split at run
  · cases same run
  obtain ⟨b1, two, run⟩ := bound run
  split at run
  · cases same run
  split at run
  · cases same run
  cases same run
  rename_i no no' no''
  refine ⟨?_, ?_, ?_, rfl⟩
  · rcases e with ⟨status, _, _⟩
    cases b with
    | true => simp_all
    | false =>
      cases status <;> simp_all [image.GeneratorStatus.read_discriminant, core.cmp.PartialEq.ne.trait_default,
        core.cmp.PartialEq.ne.default,
        image.GeneratorStatus.Insts.CoreCmpPartialEqGeneratorStatus.eq]
  · have value : e.payload.val = a.payload.val := by
      simp only [core.cmp.PartialEq.ne.trait_default, core.cmp.PartialEq.ne.default,
        event.PayloadId.Insts.CoreCmpPartialEqPayloadId.eq] at two
      simp_all
    exact UScalar.eq_of_val_eq value
  · exact UScalar.eq_of_val_eq (by simpa using no)

/-- What a lent table holds after a write. -/
theorem lent_set {T : Type} {l : Slice T} {position : Usize} {v : T} {t : stage_index.ProbedTable T} {back}
    (run : stage_index.ProbedTable.set ⟨l⟩ position v = ok (t, back)) :
    t.items.val = l.val.set position.val v ∧ back = fun t => t := by
  unfold stage_index.ProbedTable.set at run
  obtain ⟨⟨_, put⟩, lend, run⟩ := bound run
  unfold Slice.index_mut_usize at lend
  obtain ⟨_, _, lend⟩ := bound lend
  cases same lend
  obtain ⟨s1, write, run⟩ := bound run
  cases same run
  unfold Slice.update at write
  split at write
  · simp at write
  · cases same write
    exact ⟨by simp, rfl⟩

/-- What a lent table reads at a position. -/
theorem lent_read {T : Type} {l : Slice T} {position : Usize} {v : T}
    (run : stage_index.ProbedTable.Insts.CoreOpsIndexIndexUsizeT.index ⟨l⟩ position = ok v) :
    l.val[position.val]? = some v := by
  unfold stage_index.ProbedTable.Insts.CoreOpsIndexIndexUsizeT.index at run
  rw [Slice.index_usize, Slice.getElem?_Usize_eq] at run
  cases h : l.val[position.val]? <;> simp [h] at run
  rw [run]

/-- **The sender whose stage ended.** The timer is the one it waited for. It is `Finished`,
    and nothing that the run fixes of it changed. -/
structure TimerClosed (g g' : image.FlowGeneratorState) (a : Raw) : Prop where
  waited : g.next_emission.status = .Scheduled
  token : g.next_emission.payload = a.payload
  now : g.next_emission.departure_time_ns = a.key.time_ns
  done : Idle g'
  kind : g'.kind = g.kind
  flow : g'.flow = g.flow

/-- **What the timer does to its sender**, on the shipped steps: the end of a compute interval, or of
    the lead of a `message`, which then travels for `way`. -/
def StageEnds (message : Bool) (host : event.NodeId) (a : Raw) (flow : event.FlowId) (stage : Option image.CollectiveStage)
    (g g' : image.FlowGeneratorState) (signal : scalar.CompletionSignal) (way : U64) : Prop :=
  match message with
  | false => ∃ e, scalar.stage.compute host flow a stage g.next_emission = ok (.Ok signal, e) ∧
      g' = { g with next_emission := e } ∧ way = 0#u64
  | true => scalar.stage.notify host flow a g = ok (.Ok (signal, way), g')

theorem StageEnds.once {message : Bool} {host : event.NodeId} {a : Raw} {flow : event.FlowId} {stage : Option image.CollectiveStage}
    {g g' g'' : image.FlowGeneratorState} {signal signal' : scalar.CompletionSignal} {way way' : U64}
    (one : StageEnds message host a flow stage g g' signal way) (two : StageEnds message host a flow stage g g'' signal' way') :
    g'' = g' ∧ signal' = signal ∧ way' = way := by
  cases message with
  | false =>
    obtain ⟨e, run, rfl, rfl⟩ := one
    obtain ⟨e', run', rfl, rfl⟩ := two
    have eq := same (run'.symm.trans run)
    simp only [Prod.mk.injEq, core.result.Result.Ok.injEq] at eq
    obtain ⟨rfl, rfl⟩ := eq
    exact ⟨rfl, rfl, rfl⟩
  | true =>
    have eq := same (Eq.trans (Eq.symm two) one)
    simp only [Prod.mk.injEq, core.result.Result.Ok.injEq] at eq
    obtain ⟨⟨rfl, rfl⟩, rfl⟩ := eq
    exact ⟨rfl, rfl, rfl⟩

/-- Only a compute stage has a compute interval. -/
theorem StageEnds.computes {host : event.NodeId} {a : Raw} {flow : event.FlowId} {stage : Option image.CollectiveStage}
    {g g' : image.FlowGeneratorState} {signal : scalar.CompletionSignal} {way : U64}
    (ends : StageEnds false host a flow stage g g' signal way) : ∃ r d, stage = some r ∧ r.role = .Compute d := by
  obtain ⟨e, run, _, _⟩ := ends
  unfold scalar.stage.compute at run
  obtain ⟨⟨r, e1⟩, _, run⟩ := bound run
  cases r with
  | Err _ => simp [uncurry] at run
  | Ok _ =>
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, uncurry] at run
  cases stage with
  | none => simp at run
  | some r =>
    cases role : r.role with
    | Collective _ => simp [role] at run
    | Compute d => exact ⟨r, d, rfl, role⟩

/-- **The end of a stage at its host**, before any stage is released: `x1` is `x` with the
    sender finished and with the counters of the stages that wait for its flow. -/
structure StageEnded (message : Bool) (way : U64) (x x1 : Rust) (node : image.NodeDescriptor) (a : Raw) (flow : event.FlowId) (s : image.HostState)
    (i : stage_index.HostStageSlot) (position : Usize) (g g' : image.FlowGeneratorState)
    (stages : stage_index.ProbedTable (Option image.CollectiveStage)) (index : stage_index.HostStageIndex)
    (signal : scalar.CompletionSignal) (causes causes' : scalar.PendingCauses) : Prop where
  host : (states x.hosts)[node.state_slot.val]? = some s
  slot : (indices x.hosts)[node.state_slot.val]? = some i
  first : stage_index.HostStageIndex.first_generator i.index flow = ok (some position, i.index)
  at' : s.generators.val[position.val]? = some g
  closed : TimerClosed g g' a
  ends : StageEnds message node.id a flow (s.stages.val[position.val]?.join) g g' signal way
  counts : scalar.complete_local_successors (lentSenders (s.generators.set position g')) (lentStages s.stages) i.index flow
    signal causes = ok (lentSenders (s.generators.set position g'), stages, index, causes')
  moved : ∀ fixed : image.CollectiveStage → image.CollectiveStage, (∀ (s : image.CollectiveStage) count,
    fixed { s with dependencies := { s.dependencies with local_completed := count } } = fixed s) →
      Counts' fixed s.stages.val stages.items.val
  table : index.generators_by_flow = i.index.generators_by_flow
  keys : Keyed causes → Keyed causes'
  row : ∃ hs, x1 = { x with hosts := hs } ∧ Rewritten x x1 node.state_slot.val
    { s with generators := s.generators.set position g', stages := keptStages stages } { i with index := index }

/-- The common last part of the two steps. -/
private theorem ending {message : Bool} {way : U64} {x : Rust} {node : image.NodeDescriptor} {a : Raw} {flow : event.FlowId} {v : scalar.HostView}
    {index : stage_index.HostStageIndex}
    {back : core.result.Result (scalar.HostView × stage_index.HostStageIndex) scalar.ExecutionError → Rust}
    {position : Usize} {g g' : image.FlowGeneratorState} {signal : scalar.CompletionSignal}
    {causes causes' : scalar.PendingCauses} {pt pt1 : stage_index.ProbedTable image.FlowGeneratorState} {pback}
    {stages : stage_index.ProbedTable (Option image.CollectiveStage)} {index1 index2 : stage_index.HostStageIndex}
    (whole : x.local_node = none) (lend : scalar.TransitionState.host_parts_mut x node = ok (.Ok (v, index), back))
    (first : stage_index.HostStageIndex.first_generator index flow = ok (some position, index1))
    (read : stage_index.ProbedTable.Insts.CoreOpsIndexIndexUsizeT.index v.generators position = ok g)
    (closed : TimerClosed g g' a) (ends : StageEnds message node.id a flow (v.stages.items.val[position.val]?.join) g g' signal way)
    (set : stage_index.ProbedTable.set v.generators position g' = ok (pt, pback))
    (counts : scalar.complete_local_successors pt v.stages index1 flow signal causes = ok (pt1, stages, index2, causes')) :
    ∃ s i, StageEnded message way x (back (.Ok ({ v with generators := pback pt1, stages := stages }, index2))) node a flow s i position g g'
      stages index2 signal causes causes' := by
  obtain ⟨s, i, host, slot, rfl, gens, vstages, _, payload, seq, put⟩ := stages_lent whole lend
  obtain rfl : index1 = i.index := by
    unfold stage_index.HostStageIndex.first_generator at first
    obtain ⟨_, _, first⟩ := bound first
    obtain ⟨_, note, first⟩ := bound first
    cases same note; cases same first; rfl
  rw [gens] at read set
  rw [vstages] at counts ends
  obtain ⟨items, rfl⟩ := lent_set set
  obtain rfl : pt = lentSenders (s.generators.set position g') := by
    obtain ⟨l⟩ := pt
    exact congrArg stage_index.ProbedTable.mk (show l = (s.generators.set position g').slice from
      (Slice.eq_iff _ _).mpr (items.trans (alloc.vec.Vec.set_val_eq _ _ _).symm))
  obtain ⟨rfl, _, table, keys⟩ := locally_completed (fixed := fun s => { s with dependencies := { s.dependencies with
    local_completed := 0#u32 } }) (fun _ _ => rfl) counts
  obtain ⟨hs, eq, own, slots, form⟩ := put (lentSenders (s.generators.set position g')) stages v.next_payload_seq v.next_origin_seq index2
  refine ⟨s, i, host, slot, first, lent_read read, closed, ends, counts,
    fun fixed blind => (locally_completed (fixed := fixed) blind counts).2.1, table, keys, hs, eq, ?_⟩
  rw [show back _ = _ from eq]
  rw [payload, seq] at own
  exact ⟨own, slots, form, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- What a lent table of stages reads, with `none` behind its end. -/
theorem stage_looked {l : Slice (Option image.CollectiveStage)} {position : Usize} {o : Option image.CollectiveStage}
    (run : stage_index.ProbedTable0OptionCollectiveStage.stage ⟨l⟩ position = ok o) : l.val[position.val]?.join = o := by
  unfold stage_index.ProbedTable0OptionCollectiveStage.stage stage_index.stage_at at run
  dsimp only at run
  split at run
  · rw [Slice.index_usize, Slice.getElem?_Usize_eq] at run
    cases h : l.val[position.val]? <;> simp [h] at run; rw [run]; rfl
  · rename_i past
    cases same run
    rw [List.getElem?_eq_none (by simpa using past)]; rfl

/-- **The end of a compute interval.** The signal has the interval that ended. -/
theorem compute_ended {x x1 : Rust} {node : image.NodeDescriptor} {a : Raw} {flow : event.FlowId}
    {causes causes' : scalar.PendingCauses} (whole : x.local_node = none)
    (run : scalar.host.TransitionState.finish_compute x node a flow causes = ok (.Ok (), x1, causes')) :
    ∃ s i position g g' stages index signal, StageEnded false 0#u64 x x1 node a flow s i position g g' stages index signal causes causes' := by
  unfold scalar.host.TransitionState.finish_compute at run
  obtain ⟨⟨r, back⟩, lend, run1⟩ := bound run
  clear run
  cases r with
  | Err e => cases same run1
  | Ok p =>
  obtain ⟨v, index⟩ := p
  simp only [uncurry] at run1
  obtain ⟨⟨o, index1⟩, first, run2⟩ := bound run1
  clear run1
  cases o with
  | none => cases same run2
  | some position =>
  simp only [uncurry] at run2
  obtain ⟨stage, look, run3⟩ := bound run2
  obtain ⟨g, read, run4⟩ := bound run3
  obtain ⟨⟨r1, e⟩, ends, run5⟩ := bound run4
  clear run2 run3 run4
  cases r1 with
  | Err e => simp at run5
  | Ok signal =>
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, uncurry] at run5
  obtain ⟨⟨pt, pback⟩, set, run6⟩ := bound run5
  obtain ⟨⟨pt1, stages, index2, causes1⟩, counts, run7⟩ := bound run6
  clear run5 run6
  cases same run7
  have call : StageEnds false node.id a flow (v.stages.items.val[position.val]?.join) g { g with next_emission := e } signal 0#u64 := by
    rw [stage_looked look]; exact ⟨e, ends, rfl, rfl⟩
  unfold scalar.stage.compute at ends
  obtain ⟨⟨r, e1⟩, close, ends⟩ := bound ends
  cases r with
  | Err _ => simp [uncurry] at ends
  | Ok _ =>
  obtain ⟨waited, token, now, rfl⟩ := timer_closed close
  have eq : e = { g.next_emission with status := .Finished } := by
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, uncurry] at ends
    split at ends
    · cases same ends
    · split at ends
      · cases same ends
      · obtain ⟨_, _, ends⟩ := bound ends
        obtain ⟨r, _, ends⟩ := bound ends
        cases r <;> simp at ends
        exact ends.2.symm
  subst eq
  obtain ⟨s, i, all⟩ := (fun closed => ending (a := a) whole lend first read closed call set counts)
    ⟨waited, token, now, rfl, rfl, rfl⟩
  exact ⟨s, i, position, g, _, stages, index2, signal, all⟩

/-- **The end of the lead of a stage message.** `way` is the time to the target. -/
theorem notify_ended {x x1 : Rust} {node : image.NodeDescriptor} {a : Raw} {flow : event.FlowId} {way : U64}
    {causes causes' : scalar.PendingCauses} (whole : x.local_node = none)
    (run : scalar.host.TransitionState.finish_notify x node a flow causes = ok (.Ok way, x1, causes')) :
    ∃ s i position g g' stages index signal c, StageEnded true way x x1 node a flow s i position g g' stages index signal causes causes' ∧
      g.kind = .Constant c ∧ way = c.first_departure_ns := by
  unfold scalar.host.TransitionState.finish_notify at run
  obtain ⟨⟨r, back⟩, lend, run1⟩ := bound run
  clear run
  cases r with
  | Err e => cases same run1
  | Ok p =>
  obtain ⟨v, index⟩ := p
  simp only [uncurry] at run1
  obtain ⟨⟨o, index1⟩, first, run2⟩ := bound run1
  clear run1
  cases o with
  | none => cases same run2
  | some position =>
  simp only [uncurry] at run2
  obtain ⟨g, read, run4⟩ := bound run2
  obtain ⟨⟨r1, g'⟩, ends, run5⟩ := bound run4
  clear run2 run4
  cases r1 with
  | Err e => simp at run5
  | Ok val =>
  obtain ⟨signal, lane1⟩ := val
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, uncurry] at run5
  obtain ⟨⟨pt, pback⟩, set, run6⟩ := bound run5
  obtain ⟨⟨pt1, stages, index2, causes1⟩, counts, run7⟩ := bound run6
  clear run5 run6
  cases same run7
  have call : StageEnds true node.id a flow (v.stages.items.val[position.val]?.join) g g' signal _ := ends
  unfold scalar.stage.notify at ends
  cases kind : g.kind with
  | Constant c =>
    rw [kind] at ends
    obtain ⟨⟨r, e1⟩, close, ends⟩ := bound ends
    cases r with
    | Err _ => simp [uncurry] at ends
    | Ok _ =>
    obtain ⟨waited, token, now, rfl⟩ := timer_closed close
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, uncurry] at ends
    obtain ⟨_, _, ends⟩ := bound ends
    cases same ends
    obtain ⟨s, i, all⟩ := (fun closed => ending (a := a) whole lend first read closed call set counts)
      ⟨waited, token, now, rfl, kind.symm, rfl⟩
    exact ⟨s, i, position, g, _, stages, index2, _, c, all, kind, rfl⟩
  | _ => rw [kind] at ends; cases same ends

/-- The work of an event after its counters: the stages that it may start. -/
abbrev workFrom (node : image.NodeDescriptor) (a : Raw) (causes : scalar.PendingCauses) (before : Children) :
    scalar.stage.Work := { node := node, parent := a, causes := causes, children := before }

/-- **What is left of an event after its counters**: nothing if no stage counted, and otherwise
    the release of the stages, followed only by rows of the trace. -/
def StageReleases (SPRAY : Bool) (x y : Rust) (node : image.NodeDescriptor) (a : Raw) (causes : scalar.PendingCauses)
    (before out : Children) : Prop :=
  (causes.causes.val = [] ∧ y = x ∧ out = before) ∨
    causes.causes.val ≠ [] ∧ ∃ ordinal z work, scalar.stage.activate SPRAY
      scalar.TransitionState.Insts.Days_executorScalarStageBatch x (workFrom node a causes before) = ok (.Ok ordinal, z, work) ∧
      (z.local_node = none → Traced z y) ∧ out = work.children

theorem stage_releases {SPRAY : Bool} {x y : Rust} {node : image.NodeDescriptor} {a : Raw} {causes : scalar.PendingCauses}
    {before out : Children}
    (run : scalar.host.TransitionState.activate_causes SPRAY x node a causes before = ok (.Ok (), y, out)) :
    StageReleases SPRAY x y node a causes before out := by
  unfold scalar.host.TransitionState.activate_causes at run
  obtain ⟨b, empty, run1⟩ := bound run
  clear run
  unfold scalar.PendingCauses.is_empty alloc.vec.Vec.is_empty at empty
  have test := same empty
  split at run1
  · cases same run1
    exact .inl ⟨by simp_all, rfl, rfl⟩
  · refine .inr ⟨fun nil => by simp_all, ?_⟩
    unfold scalar.host.TransitionState.activate_ready_collectives at run1
    simp only [core.mem.replace, uncurry] at run1
    obtain ⟨⟨r, y1, work1⟩, publish, run2⟩ := bound run1
    clear run1
    cases same run2
    unfold scalar.host.TransitionState.publish_progress at publish
    obtain ⟨⟨r1, z, work2⟩, act, publish1⟩ := bound publish
    clear publish
    cases r1 with
    | Err e => simp at publish1
    | Ok ordinal =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, uncurry, core.mem.replace] at publish1
    obtain ⟨pc, _, publish2⟩ := bound publish1
    obtain ⟨probe, note, publish3⟩ := bound publish2
    clear publish1 publish2
    obtain ⟨traced, rfl⟩ := finish_traced (x := { z with stage_probe := probe }) publish3
    exact ⟨ordinal, z, work2, act, traced, rfl⟩

/-- An event starts with no cause. -/
theorem no_causes {causes : scalar.PendingCauses}
    (run : scalar.PendingCauses.Insts.CoreDefaultDefault.default = ok causes) : causes = noCauses := by
  have made : scalar.PendingCauses.Insts.CoreDefaultDefault.default = ok noCauses := by
    simp [scalar.PendingCauses.Insts.CoreDefaultDefault.default, alloc.vec.Vec.Insts.CoreDefaultDefault.default,
      core.default.DefaultBool.default, noCauses]
  exact (same (made.symm.trans run)).symm

/-- **The tick of a compute stage**: its sender is done, the stages that wait for its flow
    count it, its token ends, and the stages that have all their inputs start. -/
theorem compute_ticked {SPRAY : Bool} {x y : Rust} {node : image.NodeDescriptor} {a : Raw} {flow : event.FlowId}
    {before out : Children} (whole : x.local_node = none) (store : StoreProof.StoreInv StoreProof.payloadOf x.packets)
    (run : scalar.host.TransitionState.host_compute_timer SPRAY x node a flow before = ok (.Ok (), y, out)) :
    ∃ x1 ps s i position g g' stages index signal causes,
      StageEnded false 0#u64 x x1 node a flow s i position g g' stages index signal noCauses causes ∧
      StoreProof.StoreInv StoreProof.payloadOf ps ∧ StoreSpec.drop (packets x) a.payload.val false = .ok (packets { x1 with packets := ps }) ∧
      StageReleases SPRAY { x1 with packets := ps } y node a causes before out := by
  unfold scalar.host.TransitionState.host_compute_timer at run
  obtain ⟨causes0, first, run1⟩ := bound run
  obtain rfl := no_causes first
  obtain ⟨⟨r, x1, causes⟩, finish, run2⟩ := bound run1
  clear run run1
  cases r with
  | Err e => simp [uncurry] at run2
  | Ok _ =>
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, uncurry] at run2
  obtain ⟨⟨r1, x2⟩, mark, run3⟩ := bound run2
  clear run2
  cases r1 with
  | Err e => simp at run3
  | Ok _ =>
  simp only [bind_ok, uncurry] at run3
  obtain ⟨s, i, position, g, g', stages, index, signal, ended⟩ := compute_ended whole finish
  have mark' : scalar.TransitionState.mark_terminal_mode false x1 a.payload = ok (.Ok (), x2) := by
    simp [scalar.TransitionState.mark_terminal_mode, mark, uncurry]
  obtain ⟨hs, rfl, _⟩ := ended.row
  obtain ⟨⟨ps, rfl⟩, store1, ends⟩ := SourceTick.retired (x := { x with hosts := hs }) store mark'
  exact ⟨_, ps, s, i, position, g, g', stages, index, signal, causes, ended, store1, ends, stage_releases run3⟩

/-- **The end of a message's lead**: its stage is done, the message leaves for the target of its
    flow, and the stages of this host that have all their inputs start. -/
theorem notify_ticked {SPRAY : Bool} {x y : Rust} {node : image.NodeDescriptor} {a : Raw} {flow : event.FlowId}
    {before out : Children} (whole : x.local_node = none)
    (run : scalar.host.TransitionState.host_notify_timer SPRAY x node a flow before = ok (.Ok (), y, out)) :
    ∃ x1 x2 mid s i position g g' stages index signal causes c f child,
      StageEnded true c.first_departure_ns x x1 node a flow s i position g g' stages index signal noCauses causes ∧ g.kind = .Constant c ∧
      scalar.TransitionState.flow x1 flow = ok (.Ok f) ∧
      scalar.stage.delivery a f.target c.first_departure_ns = ok (.Ok child) ∧
      scalar.host.TransitionState.emit_from_host x1 node a child before = ok (.Ok (), x2, mid) ∧
      StageReleases SPRAY x2 y node a causes mid out := by
  unfold scalar.host.TransitionState.host_notify_timer at run
  obtain ⟨causes0, first, run1⟩ := bound run
  obtain rfl := no_causes first
  obtain ⟨⟨r, x1, causes⟩, finish, run2⟩ := bound run1
  clear run run1
  cases r with
  | Err e => simp [uncurry] at run2
  | Ok lane =>
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, uncurry] at run2
  obtain ⟨r1, look, run3⟩ := bound run2
  clear run2
  cases r1 with
  | Err e => simp at run3
  | Ok f =>
  simp only [bind_ok] at run3
  obtain ⟨r2, make, run4⟩ := bound run3
  clear run3
  cases r2 with
  | Err e => simp at run4
  | Ok child =>
  simp only [bind_ok] at run4
  obtain ⟨⟨r3, x2, mid⟩, send, run5⟩ := bound run4
  clear run4
  cases r3 with
  | Err e => simp at run5
  | Ok _ =>
  simp only [bind_ok, uncurry] at run5
  obtain ⟨s, i, position, g, g', stages, index, signal, c, ended, kind, rfl⟩ := notify_ended whole finish
  exact ⟨x1, x2, mid, s, i, position, g, g', stages, index, signal, causes, c, f, child, ended, kind, look, make, send,
    stage_releases run5⟩

end DispatchProof.HostArm
