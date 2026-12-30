import Proof.Dispatch.Tokens

/-! # Progress of the stages of a host, on the shipped code

A message, a data packet or an acknowledgment can move the counters of the stages that wait for
its flow. `noted` says what `record_inbound_progress` keeps: the senders, the table that finds
them, and the fixed part of each stage record. `Traced` says that a report of the progress
changes only the trace. -/

namespace DispatchProof.HostArm

open Aeneas Aeneas.Std Result RustTime DaysExecutor DispatchSpec EventProof FelProof.Live
open Model Completion SwitchArm Sizes

attribute [local simp] core.result.Result.Insts.CoreOpsTry.branch
  core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual

abbrev Records := List (Option image.CollectiveStage)

/-- A stage table as the host stores it. -/
def keptStages (stages : stage_index.ProbedTable (Option image.CollectiveStage)) :
    alloc.vec.Vec (Option image.CollectiveStage) := ⟨stages.items⟩

/-- The stage table that the host lends. -/
def lentStages (stages : alloc.vec.Vec (Option image.CollectiveStage)) :
    stage_index.ProbedTable (Option image.CollectiveStage) := ⟨stages.slice⟩

/-- The parts of a host, lent from any shape of the store, for a call that writes the senders,
    the stage records, their index and the two counters. -/
theorem stages_lent {x : Rust} {node : image.NodeDescriptor} {v : scalar.HostView} {index : stage_index.HostStageIndex}
    {back : core.result.Result (scalar.HostView × stage_index.HostStageIndex) scalar.ExecutionError → Rust}
    (whole : x.local_node = none) (run : scalar.TransitionState.host_parts_mut x node = ok (.Ok (v, index), back)) :
    ∃ s i, (states x.hosts)[node.state_slot.val]? = some s ∧ (indices x.hosts)[node.state_slot.val]? = some i ∧
      index = i.index ∧ v.generators = lentSenders s.generators ∧ v.stages = lentStages s.stages ∧
      v.roce_selective = s.roce_selective ∧ v.next_payload_seq = s.next_payload_seq ∧
      v.next_origin_seq = s.next_origin_seq ∧
      ∀ gens stages payload seq index', ∃ hs, back (.Ok ({ v with
          generators := gens, stages := stages, next_payload_seq := payload, next_origin_seq := seq }, index')) =
          { x with hosts := hs } ∧
        states hs = (states x.hosts).set node.state_slot.val { s with
            generators := keptSenders gens, stages := keptStages stages, next_payload_seq := payload, next_origin_seq := seq } ∧
        indices hs = (indices x.hosts).set node.state_slot.val { i with index := index' } ∧ tabled hs = tabled x.hosts := by
  unfold scalar.TransitionState.host_parts_mut at run
  obtain ⟨r0, slot, run⟩ := bound run
  simp only [scalar.TransitionState.local_state_slot, scalar.state_slot, whole, lift, bind_ok] at slot
  obtain rfl := same slot
  try dsimp only at run
  obtain ⟨⟨o, entry⟩, read, run⟩ := bound run
  cases o with
  | none => cases same run
  | some p =>
  obtain ⟨s, i⟩ := p
  have E := entered read
  have at' : (UScalar.cast .Usize node.state_slot).val = node.state_slot.val := by simp
  simp only [stage_index.HostStageSlot.parts_mut, stage_index.ProbedTable.new, lift, bind_ok, uncurry,
    image.TcpReceivers.Insts.CoreOpsDerefDerefMutSliceTcpReceiverState.deref_mut] at run
  obtain ⟨⟨rows, putRows⟩, table, run⟩ := bound run
  have table : putRows rows = s.tcp_receivers := by
    cases form : s.tcp_receivers <;> rw [form] at table <;> cases same table <;> rfl
  cases same run
  exact ⟨s, i, at' ▸ E.state, at' ▸ E.index, rfl, rfl, rfl, rfl, rfl, rfl, fun _ _ _ _ _ =>
    ⟨_, by dsimp only; rw [table]; rfl, at' ▸ E.stored _ _, at' ▸ E.indexed _ _, E.formed _ _⟩⟩

/-! ## The trace -/

/-- `y` is `x` with other trace rows. The hosts are the same, in whatever form they are stored. -/
def Traced (x y : Rust) : Prop :=
  ∃ hs trace, y = { x with hosts := hs, mechanism_transitions := trace } ∧ states hs = states x.hosts ∧
    layout hs = layout x.hosts

theorem Traced.refl (x : Rust) : Traced x x := ⟨_, _, rfl, rfl, rfl⟩

theorem Traced.trans {x y z : Rust} (one : Traced x y) (two : Traced y z) : Traced x z := by
  obtain ⟨hs, t, rfl, s1, i1⟩ := one
  obtain ⟨hs', t', rfl, s2, i2⟩ := two
  exact ⟨hs', t', rfl, s2.trans s1, i2.trans i1⟩

/-- **A row of stage progress** changes only the trace. -/
theorem pushed {x y : Rust} {node : image.NodeDescriptor} {a : Raw} {cause : scalar.PendingCollectiveProgress}
    {ordinal : U64} {activated : Bool} (whole : x.local_node = none)
    (run : scalar.host.TransitionState.push_stage_progress x node a cause ordinal activated = ok (.Ok (), y)) :
    Traced x y := by
  unfold scalar.host.TransitionState.push_stage_progress at run
  obtain ⟨b, _, run1⟩ := bound run
  clear run
  split at run1
  · cases same run1; exact .refl x
  obtain ⟨⟨r, back⟩, lend, run2⟩ := bound run1
  clear run1
  cases r with
  | Err e => cases same run2
  | Ok p =>
  obtain ⟨v, index⟩ := p
  obtain ⟨s, i, host, slot, rfl, gens, stages, _, payload, seq, put⟩ := stages_lent whole lend
  try simp only [uncurry] at run2
  obtain ⟨⟨o, index1⟩, first, run3⟩ := bound run2
  clear run2
  obtain rfl : index1 = i.index := by
    unfold stage_index.HostStageIndex.first_generator at first
    obtain ⟨_, _, first⟩ := bound first
    obtain ⟨_, note, first⟩ := bound first
    cases same note; cases same first; rfl
  cases o with
  | none => cases same run3
  | some position =>
  try dsimp only at run3
  obtain ⟨o1, _, run4⟩ := bound run3
  clear run3
  cases o1 with
  | none => cases same run4
  | some stage =>
  try dsimp only at run4
  obtain ⟨_, _, run5⟩ := bound run4
  obtain ⟨_, _, run6⟩ := bound run5
  obtain ⟨⟨o2, trace⟩, _, run7⟩ := bound run6
  clear run4 run5 run6
  cases o2 with
  | none => cases same run7
  | some _ =>
  obtain ⟨hs, eq, own, slots, form⟩ := put v.generators v.stages v.next_payload_seq v.next_origin_seq i.index
  have back' : back (.Ok (v, i.index)) = { x with hosts := hs } := eq
  cases same run7
  rw [back']
  obtain ⟨inside, value⟩ := List.getElem?_eq_some_iff.mp host
  obtain ⟨inside', value'⟩ := List.getElem?_eq_some_iff.mp slot
  refine ⟨hs, trace, rfl, own.trans ?_, Prod.ext (slots.trans ?_) form⟩
  · rw [gens, stages, payload, seq]
    exact (congrArg _ value.symm).trans (List.set_getElem_self inside)
  · exact (congrArg _ value'.symm).trans (List.set_getElem_self inside')

/-- **The rows of the causes that released no stage** change only the trace. -/
theorem finish_traced {T : Type}
    {next : core.ops.function.FnMut T Unit (Option scalar.PendingCollectiveProgress)} {work work' : scalar.stage.Work} :
    ∀ {x y : Rust} {ordinal : U64} {t : T},
      scalar.stage.finish_progress scalar.TransitionState.Insts.Days_executorScalarStageBatch next x work ordinal t =
        ok (.Ok (), y, work') → (x.local_node = none → Traced x y) ∧ work' = work := by
  have all : ∀ (x : Rust) (work : scalar.stage.Work) (ordinal : U64) (t : T),
      Holds (scalar.stage.finish_progress_loop scalar.TransitionState.Insts.Days_executorScalarStageBatch next x work ordinal t)
        fun res => res.1 = .Ok () → (x.local_node = none → Traced x res.2.1) ∧ res.2.2 = work := by
    refine scalar.stage.finish_progress_loop.fixpoint_induct
      scalar.TransitionState.Insts.Days_executorScalarStageBatch next
      (fun loop => ∀ x work ordinal t, Holds (loop x work ordinal t)
        fun res => res.1 = .Ok () → (x.local_node = none → Traced x res.2.1) ∧ res.2.2 = work) ?_ ?_
    · repeat' apply Aeneas.DspecInduction.curry_admissible
      repeat' (first | exact Holds.call _ | (apply Lean.Order.admissible_pi; intro))
    · intro loop step x work ordinal t res run
      beta_reduce at run
      obtain ⟨⟨o, t1⟩, _, run1⟩ := bound run
      clear run
      cases o with
      | none => cases same run1; exact fun _ => ⟨fun _ => .refl x, rfl⟩
      | some cause =>
      try dsimp only at run1
      obtain ⟨⟨r, x1, work1⟩, record, run2⟩ := bound run1
      clear run1
      cases r with
      | Err e => simp [uncurry] at run2; cases run2; exact fun bad => by cases bad
      | Ok _ =>
      simp only [uncurry, core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at run2
      obtain ⟨o1, _, run3⟩ := bound run2
      obtain ⟨r1, _, run4⟩ := bound run3
      clear run2 run3
      cases r1 with
      | Err e => simp at run4; cases run4; exact fun bad => by cases bad
      | Ok val =>
      simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at run4
      intro good
      change scalar.TransitionState.Insts.Days_executorScalarStageBatch.record x work cause ordinal false = _ at record
      unfold scalar.TransitionState.Insts.Days_executorScalarStageBatch.record at record
      obtain ⟨⟨r2, x2⟩, push, record⟩ := bound record
      cases same record
      obtain ⟨two, eq⟩ := step x1 work val t1 res run4 good
      refine ⟨fun whole => ?_, eq⟩
      have one := pushed whole push
      exact one.trans (two (by obtain ⟨_, _, rfl, _⟩ := one; exact whole))
  intro x y ordinal t run
  exact all x work ordinal t _ run rfl

/-! ## The counters of the stages -/

/-- **What a call that moves counters keeps of the stage records.** `fixed` is the part that the
    run fixes; a record is released after the call only if it was before. -/
structure Counts' (fixed : image.CollectiveStage → image.CollectiveStage) (l l' : Records) : Prop where
  same : l'.map (·.map fixed) = l.map (·.map fixed)
  live : ∀ (i : Nat) (s' : image.CollectiveStage), l'[i]? = some (some s') →
    ∃ s : image.CollectiveStage, l[i]? = some (some s) ∧ s.activated = s'.activated

theorem Counts'.refl {fixed} (l : Records) : Counts' fixed l l := ⟨rfl, fun _ s at' => ⟨s, at', rfl⟩⟩

theorem Counts'.trans {fixed} {l m n : Records} (one : Counts' fixed l m) (two : Counts' fixed m n) : Counts' fixed l n where
  same := two.same.trans one.same
  live i s' at' := by
    obtain ⟨s, was, eq⟩ := two.live i s' at'
    obtain ⟨s0, first, eq0⟩ := one.live i s was
    exact ⟨s0, first, eq0.trans eq⟩

theorem Counts'.set {fixed : image.CollectiveStage → image.CollectiveStage} {l : Records} {i : Nat}
    {s s' : image.CollectiveStage} (at' : l[i]? = some (some s)) (same : fixed s' = fixed s)
    (live : s.activated = s'.activated) : Counts' fixed l (l.set i (some s')) where
  same := by
    obtain ⟨inside, value⟩ := List.getElem?_eq_some_iff.mp at'
    rw [List.map_set, Option.map_some, same]
    refine List.ext_getElem? fun j => ?_
    by_cases eq : i = j
    · subst eq; rw [List.getElem?_set_self (by simpa using inside), List.getElem?_map, at']; rfl
    · rw [List.getElem?_set_ne eq]
  live j t at2 := by
    by_cases eq : i = j
    · subst eq
      obtain ⟨inside, _⟩ := List.getElem?_eq_some_iff.mp at'
      rw [List.getElem?_set_self inside] at at2
      cases at2; exact ⟨s, at', live⟩
    · rw [List.getElem?_set_ne eq] at at2; exact ⟨t, at2, rfl⟩

/-- **One stage after a delivery**: only its count of received bytes changes. -/
theorem received_stage {stage : Option image.CollectiveStage} {flow inbound : event.FlowId}
    {progress : scalar.InboundProgress} {node : event.NodeId} {cause : scalar.PendingCollectiveProgress}
    {next : image.CollectiveStage}
    (run : scalar.receive_stage stage flow inbound progress node = ok (.Ok (some (cause, next)))) :
    ∃ s bytes, stage = some s ∧
      next = { s with dependencies := { s.dependencies with inbound_bytes_received := bytes } } := by
  unfold scalar.receive_stage at run
  cases stage with
  | none => cases same run
  | some s =>
  obtain ⟨⟨r, deps⟩, receive, run⟩ := bound run
  cases r with
  | Err e => cases same run
  | Ok o =>
  cases o with
  | none => cases same run
  | some c =>
  cases same run
  unfold scalar.stage.receive at receive
  obtain ⟨b, _, receive⟩ := bound receive
  split at receive
  · cases same receive
  obtain ⟨sequence, bytes, advance⟩ := progress
  try dsimp only at receive
  obtain ⟨o, _, receive⟩ := bound receive
  obtain ⟨r, _, receive⟩ := bound receive
  cases r with
  | Err e => simp at receive
  | Ok val =>
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at receive
  split at receive
  · cases same receive
  obtain ⟨_, _, receive⟩ := bound receive
  cases same receive
  exact ⟨s, val, rfl, rfl⟩

/-- What a lent table reads at a position. -/
theorem stage_read {l : Slice (Option image.CollectiveStage)} {position : Usize} {s : image.CollectiveStage}
    (run : stage_index.ProbedTable0OptionCollectiveStage.stage ⟨l⟩ position = ok (some s)) :
    l.val[position.val]? = some (some s) := by
  unfold stage_index.ProbedTable0OptionCollectiveStage.stage stage_index.stage_at at run
  dsimp only at run
  split at run
  · rw [Slice.index_usize, Slice.getElem?_Usize_eq] at run
    cases h : l.val[position.val]? <;> simp [h] at run; rw [run]
  · cases same run

/-- What a lent table holds after a write. -/
theorem stage_set {l : Slice (Option image.CollectiveStage)} {position : Usize} {v : Option image.CollectiveStage}
    {t : stage_index.ProbedTable (Option image.CollectiveStage)} {back}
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

/-- **A cause is found under its own flow.** -/
def Keyed (p : scalar.PendingCauses) : Prop :=
  ∀ k ∈ p.by_flow.val, k.2.val < p.causes.val.length ∧ ∀ c, p.causes.val[k.2.val]? = some (some c) → c.flow = k.1

/-- The empty list of causes. -/
def noCauses : scalar.PendingCauses := ⟨alloc.vec.Vec.new _, alloc.vec.Vec.new _, false⟩

theorem keyed_none : Keyed noCauses := fun _ mem => by simp [noCauses] at mem

theorem Keyed.push {p q : scalar.PendingCauses} {cause : scalar.PendingCollectiveProgress} (keyed : Keyed p)
    (run : scalar.PendingCauses.push p cause = ok q) : Keyed q := by
  unfold scalar.PendingCauses.push at run
  dsimp only at run
  obtain ⟨v, one, run⟩ := bound run
  obtain ⟨v1, two, run⟩ := bound run
  cases same run
  have flows := Route.pushed one
  have slots := Route.pushed two
  intro k mem
  dsimp only at mem ⊢
  rw [flows] at mem
  rw [slots]
  rcases List.mem_append.mp mem with old | new
  · obtain ⟨inside, own⟩ := keyed k old
    refine ⟨by simp; omega, fun c at' => own c ?_⟩
    rwa [List.getElem?_append_left inside] at at'
  · obtain rfl := List.mem_singleton.mp new
    refine ⟨by simp, fun c at' => ?_⟩
    simp at at'
    rw [at']

/-- **The stages that wait for a flow count a delivery**, from the success of the call. The
    index only learns which stages can now be released, and each new cause is found under its flow. -/
theorem noted {fixed : image.CollectiveStage → image.CollectiveStage}
    (blind : ∀ (s : image.CollectiveStage) bytes, fixed { s with dependencies := { s.dependencies with
      inbound_bytes_received := bytes } } = fixed s)
    {gens gens' : stage_index.ProbedTable image.FlowGeneratorState}
    {stages stages' : stage_index.ProbedTable (Option image.CollectiveStage)} {index index' : stage_index.HostStageIndex}
    {inbound : event.FlowId} {progress : scalar.InboundProgress} {node : event.NodeId} {causes causes' : scalar.PendingCauses}
    (run : scalar.record_inbound_progress gens stages index inbound progress node causes =
      ok (.Ok (), gens', stages', index', causes')) :
    gens' = gens ∧ Counts' fixed stages.items.val stages'.items.val ∧
      index'.generators_by_flow = index.generators_by_flow ∧ (Keyed causes → Keyed causes') := by
  have loop : ∀ (give : Option (alloc.vec.Vec Usize × stage_index.ReleasableStages) → stage_index.HostStageIndex)
      (gens : Slice image.FlowGeneratorState) (inbound : event.FlowId) (progress : scalar.InboundProgress)
      (node : event.NodeId) (successors : alloc.vec.Vec Usize),
      (∀ o, (give o).generators_by_flow = index.generators_by_flow) →
      ∀ (back : Slice (Option image.CollectiveStage) → Slice (Option image.CollectiveStage))
        (l : Slice (Option image.CollectiveStage)) (causes : scalar.PendingCauses)
        (releasable : stage_index.ReleasableStages) (i : Usize),
      Holds (scalar.record_inbound_progress_loop give back gens l inbound progress node causes successors releasable i)
        fun res => res.1 = .Ok () → (∀ s, back s = s) → Counts' fixed l.val res.2.2.2.val ∧
          res.2.1.generators_by_flow = index.generators_by_flow ∧ (Keyed causes → Keyed res.2.2.1) := by
    intro give gens inbound progress node successors table
    refine scalar.record_inbound_progress_loop.fixpoint_induct give gens inbound progress node successors
      (fun loop => ∀ (back : Slice (Option image.CollectiveStage) → Slice (Option image.CollectiveStage))
        (l : Slice (Option image.CollectiveStage)) causes releasable i, Holds (loop back l causes releasable i)
        fun res => res.1 = .Ok () → (∀ s, back s = s) → Counts' fixed l.val res.2.2.2.val ∧
          res.2.1.generators_by_flow = index.generators_by_flow ∧ (Keyed causes → Keyed res.2.2.1)) ?_ ?_
    · repeat' apply Aeneas.DspecInduction.curry_admissible
      repeat' (first | exact Holds.call _ | (apply Lean.Order.admissible_pi; intro))
    · intro loop step back l causes releasable i res run
      beta_reduce at run
      dsimp only at run
      split at run
      · obtain ⟨position, _, run1⟩ := bound run
        obtain ⟨g, _, run2⟩ := bound run1
        obtain ⟨stage, look, run3⟩ := bound run2
        obtain ⟨r, receive, run4⟩ := bound run3
        clear run run1 run2 run3
        cases r with
        | Err e => cases same run4; exact fun bad => by cases bad
        | Ok o =>
        try dsimp only at run4
        cases o with
        | none =>
          simp only [bind_ok, bind_tc_ok, uncurry] at run4
          obtain ⟨_, _, run5⟩ := bound run4
          exact step _ _ _ _ _ res run5
        | some p =>
        obtain ⟨cause, next⟩ := p
        obtain ⟨⟨s2, causes1, releasable1, back1⟩, write, run5⟩ := bound run4
        clear run4
        try simp only [uncurry] at write
        obtain ⟨⟨t, set_back⟩, set, write⟩ := bound write
        obtain ⟨_, push, write⟩ := bound write
        obtain ⟨_, _, write⟩ := bound write
        cases same write
        obtain ⟨items, rfl⟩ := stage_set set
        obtain ⟨s, bytes, rfl, rfl⟩ := received_stage receive
        have was := stage_read look
        try simp only [uncurry] at run5
        obtain ⟨_, _, run6⟩ := bound run5
        intro good keeps
        obtain ⟨rest, eq, more⟩ := step _ _ _ _ _ res run6 good (fun s => keeps s)
        rw [items] at rest
        exact ⟨(Counts'.set was (blind s bytes) rfl).trans rest, eq, fun keyed => more (keyed.push push)⟩
      · cases same run
        exact fun _ keeps => ⟨by rw [keeps]; exact .refl _, table _, id⟩
  unfold scalar.record_inbound_progress at run
  obtain ⟨⟨o, give⟩, look, run1⟩ := bound run
  clear run
  have table : ∀ o, (give o).generators_by_flow = index.generators_by_flow := by
    unfold stage_index.HostStageIndex.inbound_successors_of at look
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
  try simp only [uncurry] at run1
  obtain ⟨⟨r, index1, causes1, l'⟩, all, run2⟩ := bound run1
  cases same run2
  obtain ⟨counts, eq, keyed⟩ := loop give gens.items inbound progress node successors table _ stages.items causes releasable 0#usize _ all
    rfl (fun _ => rfl)
  exact ⟨rfl, counts, eq, keyed⟩

end DispatchProof.HostArm
