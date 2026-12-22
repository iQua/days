import Proof.Dispatch.StageCauses
import Proof.Dispatch.TcpTimeoutArm
import Proof.Dispatch.DcqcnData
import Proof.Dispatch.SourceStore

/-! # The release of stages, on the shipped code

When a stage has all its inputs, its sender starts. `opened` is what the start does to the
sender: a compute interval or the lead of a message sets a timer, and a queue pair sends its
first pacing tick. `Opens` is one release: the first stage that is ready becomes active and its
sender starts. `Openings` repeats this until no stage is ready. The definitions run the shipped
functions of `scalar::stage` on the tables of one host.

A TCP stage sends its first segments at once. It is not part of these definitions. -/

namespace DispatchProof.HostArm

open Aeneas Aeneas.Std Result RustTime DaysExecutor DispatchSpec EventProof FelProof.Live
open Model Completion SwitchArm Sizes

attribute [local simp] core.result.Result.Insts.CoreOpsTry.branch
  core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual

/-! ## The step of the protocol -/

/-- What the start of a sender makes: the sender, the next number for a packet, and at most one
    event. A timer that carries a packet for later comes with that packet. -/
structure Begun where
  sender : image.FlowGeneratorState
  next : U64
  child : Option (Option image.PacketDescriptor × scalar.ChildEmission)

/-- The packet that waits for its timer. -/
def Begun.packet (m : Begun) : Option image.PacketDescriptor := m.child.bind (·.1)
/-- The event to send. -/
def Begun.op (m : Begun) : Option scalar.ChildEmission := m.child.map (·.2)

/-- The status of a queue pair that has a selective record comes from that record. -/
def reopened (sel : Option roce_selective.HostSelectiveRoceState) (flow : event.FlowId) (g : image.FlowGeneratorState) :
    Option image.FlowGeneratorState := do
  let record ← ControlFrame.result (scalar.selective.find_sender sel flow)
  match record, g.kind with
  | some q, .Roce r =>
    let status ← ControlFrame.result (roce_selective.selective_armed_status r q)
    some { g with next_emission := { g.next_emission with status := status } }
  | _, _ => some g

/-- **The start of a sender at time `now`.** `none` if the call fails, and for a TCP sender. -/
def opened (net : image.SimulationImage) (node : event.NodeId) (flow : event.FlowId) (now : U64)
    (sel : Option roce_selective.HostSelectiveRoceState) (g : image.FlowGeneratorState)
    (stage : Option image.CollectiveStage) (seq : U64) : Option Begun := do
  match ← ControlFrame.result (scalar.stage.opening g.kind stage) with
  | some (.Timer timer) =>
    let count ← ControlFrame.nodes net
    match ← ControlFrame.result (scalar.stage.Timer.start timer node flow now net.stop_time_ns count seq) with
    | (.Ok start, seq') =>
      some ⟨{ g with next_emission := start.next }, seq', start.request.map fun r => (some r.1, r.2)⟩
    | _ => none
  | some .Roce =>
    match ← ControlFrame.result (scalar.stage.start_roce g node now) with
    | (some child, g') => (reopened sel flow g').map fun g'' => ⟨g'', seq, some (none, child)⟩
    | _ => none
  | _ => none

/-- The tables of a host that a release reads and writes, and the causes of the event. -/
structure Board where
  senders : alloc.vec.Vec image.FlowGeneratorState
  stages : alloc.vec.Vec (Option image.CollectiveStage)
  next : U64
  index : stage_index.HostStageIndex
  causes : scalar.PendingCauses

/-- The record of a stage that has started. -/
def started (s : image.CollectiveStage) : image.CollectiveStage := { s with activated := true }

/-- The position of the first stage that is ready. -/
def Ready (b : Board) (o : Option Usize) : Prop :=
  stage_index.HostStageIndex.first_ready b.index (lentSenders b.senders) (lentStages b.stages) = ok (o, b.index)

/-- **One release.** The first stage that is ready becomes active, its cause is taken, and its
    sender starts. -/
structure Opens (net : image.SimulationImage) (node : event.NodeId) (now : U64)
    (sel : Option roce_selective.HostSelectiveRoceState) (b b' : Board) (m : Begun) : Prop where
  found : ∃ (position place : Usize) (stage : image.CollectiveStage) (waiting g : image.FlowGeneratorState)
    (cause : scalar.PendingCollectiveProgress),
    Ready b (some position) ∧ b.stages.val[position.val]? = some (some stage) ∧
    b.senders.val[position.val]? = some waiting ∧
    stage_index.HostStageIndex.refresh_releasable b.index position (some (started stage)) = ok b'.index ∧
    scalar.PendingCauses.take b.causes waiting.flow default = ok (some cause, b'.causes, default) ∧
    stage_index.HostStageIndex.first_generator b'.index cause.flow = ok (some place, b'.index) ∧
    b.senders.val[place.val]? = some g ∧
    b'.stages = b.stages.set position (some (started stage)) ∧
    opened net node cause.flow now sel g (b'.stages.val[place.val]?.join) b.next = some m ∧
    b'.senders = b.senders.set place m.sender ∧ b'.next = m.next

/-- **All releases of one event**, in order: until no stage is ready. -/
inductive Openings (net : image.SimulationImage) (node : event.NodeId) (now : U64)
    (sel : Option roce_selective.HostSelectiveRoceState) : Board → List Begun → Board → Prop
  | done {b} (none' : Ready b none) : Openings net node now sel b [] b
  | more {b b' b'' m ms} (one : Opens net node now sel b b' m) (rest : Openings net node now sel b' ms b'') :
    Openings net node now sel b (m :: ms) b''

/-- The state fixes the release. -/
theorem Opens.once {net : image.SimulationImage} {node : event.NodeId} {now : U64} {sel} {b c c' : Board} {m m' : Begun}
    (one : Opens net node now sel b c m) (two : Opens net node now sel b c' m') : c' = c ∧ m' = m := by
  obtain ⟨p, q, s, w, g, k, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11⟩ := one
  obtain ⟨p', q', s', w', g', k', b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11⟩ := two
  have eq := same (a1.symm.trans b1); simp only [Prod.mk.injEq, Option.some.injEq, and_true] at eq; subst eq
  obtain rfl : s = s' := Option.some.inj (Option.some.inj (a2.symm.trans b2))
  obtain rfl := Option.some.inj (a3.symm.trans b3)
  have index := same (a4.symm.trans b4)
  have eq := same (a5.symm.trans b5)
  simp only [Prod.mk.injEq, Option.some.injEq, and_true] at eq
  obtain ⟨rfl, causes⟩ := eq
  rw [← index] at b6
  have eq := same (a6.symm.trans b6); simp only [Prod.mk.injEq, Option.some.injEq, and_true] at eq; subst eq
  obtain rfl := Option.some.inj (a7.symm.trans b7)
  rw [b8, ← a8] at b9
  obtain rfl := Option.some.inj (a9.symm.trans b9)
  refine ⟨?_, rfl⟩
  cases c; cases c'
  simp only at a8 a10 a11 b8 b10 b11 index causes
  simp only [a8, a10, a11, b8, b10, b11, index, causes]

/-- **The state fixes all releases.** -/
theorem Openings.once {net : image.SimulationImage} {node : event.NodeId} {now : U64} {sel} {b c : Board} {ms : List Begun}
    (one : Openings net node now sel b ms c) : ∀ {c' ms'}, Openings net node now sel b ms' c' → c' = c ∧ ms' = ms := by
  induction one with
  | done none' =>
    intro c' ms' two
    cases two with
    | done _ => exact ⟨rfl, rfl⟩
    | more one _ => obtain ⟨_, _, _, _, _, _, ready, _⟩ := one; cases same (none'.symm.trans ready)
  | more one _ ih =>
    intro c' ms' two
    cases two with
    | done none' => obtain ⟨_, _, _, _, _, _, ready, _⟩ := one; cases same (none'.symm.trans ready)
    | more one' rest =>
      obtain ⟨rfl, rfl⟩ := one.once one'
      obtain ⟨rfl, rfl⟩ := ih rest
      exact ⟨rfl, rfl⟩

/-! ## What the four parts of a round did -/

/-- The search for a stage that can start changes nothing of the index. -/
theorem ready_same {index index1 : stage_index.HostStageIndex} {gens : stage_index.ProbedTable image.FlowGeneratorState}
    {stages : stage_index.ProbedTable (Option image.CollectiveStage)} {o : Option Usize}
    (run : stage_index.HostStageIndex.first_ready index gens stages = ok (o, index1)) : index1 = index := by
  unfold stage_index.HostStageIndex.first_ready stage_index.HostStageIndex.first_ready_in at run
  obtain ⟨⟨views, ready, examined⟩, look, run⟩ := bound run
  have same' : views = index.stage_views := by
    cases h : index.stage_views with
    | none => rw [h] at look; cases same look; rfl
    | some v =>
      rw [h] at look
      obtain ⟨_, _, look⟩ := bound look
      obtain ⟨_, _, look⟩ := bound look
      cases same look; rfl
  try simp only [uncurry] at run
  obtain ⟨_, _, run⟩ := bound run
  obtain ⟨_, _, run⟩ := bound run
  obtain ⟨_, _, run⟩ := bound run
  obtain ⟨b, _, run⟩ := bound run
  cases b with
  | true => cases same run; rw [same']
  | false =>
    obtain ⟨_, _, run⟩ := bound run
    simp at run

/-- The tables of host `s` with index `i`. -/
def boardOf (s : image.HostState) (i : stage_index.HostStageSlot) (causes : scalar.PendingCauses) : Board :=
  ⟨s.generators, s.stages, s.next_payload_seq, i.index, causes⟩

/-- The host with the tables of `b`, and its next event number. -/
def Board.host (b : Board) (s : image.HostState) (cursor : U64) : image.HostState :=
  { s with generators := b.senders, stages := b.stages, next_payload_seq := b.next, next_origin_seq := cursor }

/-- `y` is `x` with one host changed. The store, the trace and the probe may change as well. -/
structure Rewritten (x y : Rust) (slot : Nat) (s' : image.HostState) (i' : stage_index.HostStageSlot) : Prop where
  hosts : states y.hosts = (states x.hosts).set slot s'
  slots : indices y.hosts = (indices x.hosts).set slot i'
  form : tabled y.hosts = tabled x.hosts
  others : ∃ hs ps trace probe, y = { x with hosts := hs, packets := ps, mechanism_transitions := trace, stage_probe := probe }

theorem Rewritten.whole {x y : Rust} {slot : Nat} {s' i'} (R : Rewritten x y slot s' i') (whole : x.local_node = none) :
    y.local_node = none := by obtain ⟨_, _, _, _, rfl⟩ := R.others; exact whole

theorem Rewritten.trans {x y z : Rust} {slot : Nat} {s s' : image.HostState} {i i' : stage_index.HostStageSlot}
    (one : Rewritten x y slot s i) (two : Rewritten y z slot s' i') : Rewritten x z slot s' i' where
  hosts := by rw [two.hosts, one.hosts, List.set_set]
  slots := by rw [two.slots, one.slots, List.set_set]
  form := two.form.trans one.form
  others := by
    obtain ⟨_, _, _, _, rfl⟩ := one.others
    obtain ⟨_, _, _, _, rfl⟩ := two.others
    exact ⟨_, _, _, _, rfl⟩

theorem Rewritten.refl {x : Rust} {slot : Nat} {s : image.HostState} {i : stage_index.HostStageSlot}
    (host : (states x.hosts)[slot]? = some s) (index : (indices x.hosts)[slot]? = some i) : Rewritten x x slot s i where
  hosts := by obtain ⟨inside, eq⟩ := List.getElem?_eq_some_iff.mp host; rw [← eq, List.set_getElem_self]
  slots := by obtain ⟨inside, eq⟩ := List.getElem?_eq_some_iff.mp index; rw [← eq, List.set_getElem_self]
  form := rfl
  others := ⟨_, _, _, _, rfl⟩

/-- `ready` found a stage, made it active and took its cause. -/
theorem ready_took {x x1 : Rust} {work work1 : scalar.stage.Work} {cause : scalar.PendingCollectiveProgress}
    (whole : x.local_node = none)
    (run : scalar.TransitionState.Insts.Days_executorScalarStageBatch.ready x work = ok (.Ok (some cause), x1, work1)) :
    ∃ s i position stage waiting index1 causes1, (states x.hosts)[work.node.state_slot.val]? = some s ∧
      (indices x.hosts)[work.node.state_slot.val]? = some i ∧ Ready (boardOf s i work.causes) (some position) ∧
      s.stages.val[position.val]? = some (some stage) ∧ s.generators.val[position.val]? = some waiting ∧
      stage_index.HostStageIndex.refresh_releasable i.index position (some (started stage)) = ok index1 ∧
      scalar.PendingCauses.take work.causes waiting.flow default = ok (some cause, causes1, default) ∧
      work1 = { work with causes := causes1 } ∧ x1.packets = x.packets ∧
      Rewritten x x1 work.node.state_slot.val { s with stages := s.stages.set position (some (started stage)) }
        { i with index := index1 } := by
  unfold scalar.TransitionState.Insts.Days_executorScalarStageBatch.ready at run
  obtain ⟨⟨r1, back⟩, lend, run1⟩ := bound run
  clear run
  cases r1 with
  | Err e => cases same run1
  | Ok p =>
  obtain ⟨v, index0⟩ := p
  obtain ⟨s, i, host, slot, rfl, gens, vstages, _, payload, seq, put⟩ := stages_lent whole lend
  try simp only [uncurry] at run1
  obtain ⟨⟨o, index1⟩, ready, run2⟩ := bound run1
  clear run1
  obtain rfl := ready_same ready
  rw [gens, vstages] at ready
  cases o with
  | none => cases same run2
  | some position =>
  try simp only [uncurry] at run2
  obtain ⟨⟨o1, pt, activate_back⟩, active, run3⟩ := bound run2
  clear run2
  try simp only [uncurry] at run3
  obtain ⟨stage1, expect, run4⟩ := bound run3
  clear run3
  obtain ⟨index2, refresh, run5⟩ := bound run4
  clear run4
  obtain ⟨waiting, look, run6⟩ := bound run5
  clear run5
  obtain ⟨⟨o2, causes1, probe1⟩, take, run7⟩ := bound run6
  clear run6
  obtain ⟨stage, at', rfl, table⟩ : ∃ stage, s.stages.val[position.val]? = some (some stage) ∧ stage1 = started stage ∧
      keptStages (activate_back pt) = s.stages.set position (some (started stage)) := by
    unfold stage_index.ProbedTable0OptionCollectiveStage.activate at active
    obtain ⟨⟨o', t'⟩, mark, active⟩ := bound active
    cases same active
    unfold stage_index.mark_active at mark
    rw [vstages] at mark
    unfold Slice.index_mut_usize at mark
    obtain ⟨⟨o'', put'⟩, lend', mark⟩ := bound mark
    obtain ⟨o3, get, lend'⟩ := bound lend'
    cases same lend'
    have get := Route.slice_at get
    cases o'' with
    | none =>
      cases same mark
      simp [core.option.Option.expect] at expect
    | some stage =>
      cases same mark
      refine ⟨stage, get, ?_, rfl⟩
      have := same expect
      exact this.symm
  cases o2 with
  | none => cases same run7
  | some cause' =>
  cases same run7
  obtain ⟨hs, eq, own, slots, form⟩ := put v.generators (activate_back pt) v.next_payload_seq v.next_origin_seq index2
  have eq' : back (.Ok ({ v with stages := activate_back pt }, index2)) = { x with hosts := hs } := eq
  rw [eq']
  refine ⟨s, i, position, stage, waiting, index2, causes1, host, slot, ready, at', ?_, refresh, take_blind default take, rfl, ?_,
    ?_, slots, form, _, _, _, _, rfl⟩
  · rw [gens] at look; exact Route.slice_at look
  · rfl
  · refine own.trans ?_
    rw [table, gens, payload, seq]; rfl

/-- `ready` found no stage. Its borrow writes nothing. -/
theorem ready_none {x x1 : Rust} {work work1 : scalar.stage.Work} {s : image.HostState} {i : stage_index.HostStageSlot}
    (whole : x.local_node = none) (host : (states x.hosts)[work.node.state_slot.val]? = some s)
    (slot : (indices x.hosts)[work.node.state_slot.val]? = some i)
    (run : scalar.TransitionState.Insts.Days_executorScalarStageBatch.ready x work = ok (.Ok none, x1, work1)) :
    Ready (boardOf s i work.causes) none ∧ Traced x x1 ∧ work1 = work := by
  unfold scalar.TransitionState.Insts.Days_executorScalarStageBatch.ready at run
  obtain ⟨⟨r1, back⟩, lend, run1⟩ := bound run
  clear run
  cases r1 with
  | Err e => cases same run1
  | Ok p =>
  obtain ⟨v, index0⟩ := p
  obtain ⟨s', i', host', slot', rfl, gens, vstages, _, payload, seq, put⟩ := stages_lent whole lend
  obtain rfl : s' = s := Option.some.inj (host'.symm.trans host)
  obtain rfl : i' = i := Option.some.inj (slot'.symm.trans slot)
  try simp only [uncurry] at run1
  obtain ⟨⟨o, index1⟩, ready, run2⟩ := bound run1
  clear run1
  obtain rfl := ready_same ready
  rw [gens, vstages] at ready
  cases o with
  | some position =>
    obtain ⟨⟨o1, pt, back1⟩, _, run2⟩ := bound run2
    try simp only [uncurry] at run2
    obtain ⟨_, _, run2⟩ := bound run2
    obtain ⟨_, _, run2⟩ := bound run2
    obtain ⟨_, _, run2⟩ := bound run2
    obtain ⟨⟨o2, _, _⟩, _, run2⟩ := bound run2
    cases o2 <;> cases same run2
  | none =>
  cases same run2
  obtain ⟨hs, eq, own, slots, form⟩ := put v.generators v.stages v.next_payload_seq v.next_origin_seq i'.index
  have eq' : back (.Ok (v, i'.index)) = { x with hosts := hs } := eq
  rw [eq']
  obtain ⟨inside, value⟩ := List.getElem?_eq_some_iff.mp host
  obtain ⟨inside', value'⟩ := List.getElem?_eq_some_iff.mp slot
  refine ⟨ready, ⟨hs, x.mechanism_transitions, rfl, own.trans ?_, Prod.ext (slots.trans ?_) form⟩, rfl⟩
  · rw [gens, vstages, payload, seq]
    exact (congrArg _ value.symm).trans (List.set_getElem_self inside)
  · exact (congrArg _ value'.symm).trans (List.set_getElem_self inside')

/-- What a lent table reads at a position, in or after its end. -/
theorem stage_at {l : Slice (Option image.CollectiveStage)} {position : Usize} {o : Option image.CollectiveStage}
    (run : stage_index.ProbedTable0OptionCollectiveStage.stage ⟨l⟩ position = ok o) : l.val[position.val]?.join = o := by
  unfold stage_index.ProbedTable0OptionCollectiveStage.stage stage_index.stage_at at run
  dsimp only at run
  split at run
  · rw [Route.slice_at run]; rfl
  · rename_i out
    cases same run
    rw [List.getElem?_eq_none (by simpa [UScalar.lt_equiv] using out)]; rfl

/-- The search for a sender changes nothing of the index. -/
theorem first_same {index index1 : stage_index.HostStageIndex} {flow : event.FlowId} {o : Option Usize}
    (run : stage_index.HostStageIndex.first_generator index flow = ok (o, index1)) : index1 = index := by
  unfold stage_index.HostStageIndex.first_generator at run
  obtain ⟨_, _, run⟩ := bound run
  obtain ⟨_, note, run⟩ := bound run
  cases same note
  cases same run; rfl

/-- A write-back of a lent sender with a new packet number. -/
theorem relent {x : Rust} {slot : Nat} {flow : event.FlowId} {position : Usize} {s : image.HostState}
    {i : stage_index.HostStageSlot} {g g' : image.FlowGeneratorState} {seq : U64}
    {back : core.result.Result (Option (Usize × scalar.SourceView)) scalar.ExecutionError → Rust}
    (L : Lent x slot flow position s i g back) :
    (back (.Ok (some (position, { SourceTick.view s g x.packets with generator := g', next_payload_seq := seq })))).packets = x.packets ∧
    Rewritten x (back (.Ok (some (position, { SourceTick.view s g x.packets with generator := g', next_payload_seq := seq }))))
      slot { s with generators := s.generators.set position g', next_payload_seq := seq } i := by
  obtain ⟨hs, eq, kept, own⟩ := L.back { SourceTick.view s g x.packets with generator := g', next_payload_seq := seq }
  rw [eq]
  refine ⟨rfl, own.trans rfl, ?_, congrArg Prod.snd kept, _, _, _, _, rfl⟩
  obtain ⟨inside, value⟩ := List.getElem?_eq_some_iff.mp L.index
  exact (congrArg Prod.fst kept).trans ((congrArg _ value.symm).trans (List.set_getElem_self inside)).symm

/-- **`prepare` started the sender** of a stage that is no TCP stage. The packet of its timer
    and its event come later. -/
theorem prepare_took {x x1 : Rust} {work work1 : scalar.stage.Work} {flow : event.FlowId} {plan : scalar.stage.Publication}
    (whole : x.local_node = none)
    (plain : ∀ {s i place g t}, (states x.hosts)[work.node.state_slot.val]? = some s →
      (indices x.hosts)[work.node.state_slot.val]? = some i →
      stage_index.HostStageIndex.first_generator i.index flow = ok (some place, i.index) →
      s.generators.val[place.val]? = some g → g.kind ≠ .Tcp t)
    (run : scalar.TransitionState.Insts.Days_executorScalarStageBatch.prepare x work flow = ok (.Ok plan, x1, work1)) :
    ∃ s i place g m, (states x.hosts)[work.node.state_slot.val]? = some s ∧
      (indices x.hosts)[work.node.state_slot.val]? = some i ∧
      stage_index.HostStageIndex.first_generator i.index flow = ok (some place, i.index) ∧
      s.generators.val[place.val]? = some g ∧
      opened x.image work.node.id flow work.parent.key.time_ns s.roce_selective g (s.stages.val[place.val]?.join)
        s.next_payload_seq = some m ∧
      ((∃ o, plan = .Timer o ∧ m.child = o.map fun r => (some r.1, r.2)) ∨ ∃ c, plan = .Pace c ∧ m.child = some (none, c)) ∧
      work1 = work ∧ x1.packets = x.packets ∧
      Rewritten x x1 work.node.state_slot.val { s with generators := s.generators.set place m.sender, next_payload_seq := m.next }
        i := by
  unfold scalar.TransitionState.Insts.Days_executorScalarStageBatch.prepare at run
  obtain ⟨⟨r, x2⟩, act, run1⟩ := bound run
  clear run
  cases same run1
  unfold scalar.host.TransitionState.activate_wrapped_stage at act
  obtain ⟨⟨r1, back⟩, lend, act1⟩ := bound act
  clear act
  cases r1 with
  | Err e => cases same act1
  | Ok p =>
  obtain ⟨v, index0⟩ := p
  obtain ⟨s, i, host, slot, rfl, gens, vstages, _, payload, seq, put⟩ := stages_lent whole lend
  try simp only [uncurry] at act1
  obtain ⟨⟨o, index1⟩, first, act2⟩ := bound act1
  clear act1
  obtain rfl := first_same first
  cases o with
  | none => cases same act2
  | some place =>
  try simp only [uncurry] at act2
  obtain ⟨g, look, act3⟩ := bound act2
  clear act2
  obtain ⟨stage, record, act4⟩ := bound act3
  clear act3
  obtain ⟨opening, opens, act5⟩ := bound act4
  clear act4
  rw [gens] at look
  rw [vstages] at record
  have sender : s.generators.val[place.val]? = some g := Route.slice_at look
  have stage' : s.stages.val[place.val]?.join = stage := stage_at record
  -- The first borrow writes nothing.
  obtain ⟨hs, eq, own, slots, form⟩ := put v.generators v.stages v.next_payload_seq v.next_origin_seq i.index
  have eq' : back (.Ok (v, i.index)) = { x with hosts := hs } := eq
  rw [eq'] at act5
  have own' : states hs = states x.hosts := by
    refine own.trans ?_
    obtain ⟨inside, value⟩ := List.getElem?_eq_some_iff.mp host
    rw [gens, vstages, payload, seq]
    exact (congrArg _ value.symm).trans (List.set_getElem_self inside)
  have slots' : indices hs = indices x.hosts := by
    refine slots.trans ?_
    obtain ⟨inside, value⟩ := List.getElem?_eq_some_iff.mp slot
    exact (congrArg _ value.symm).trans (List.set_getElem_self inside)
  have back0 : ∀ {z : Rust} {s' i'}, Rewritten { x with hosts := hs } z work.node.state_slot.val s' i' →
      Rewritten x z work.node.state_slot.val s' i' := fun R =>
    ⟨R.hosts.trans (by rw [own']), R.slots.trans (by rw [slots']), R.form.trans form, by
      obtain ⟨_, _, _, _, rfl⟩ := R.others; exact ⟨_, _, _, _, rfl⟩⟩
  -- The borrow of the sender finds the same place.
  have found : ∀ {position v1 back1}, scalar.TransitionState.flow_source_mut { x with hosts := hs } work.node flow =
      ok (.Ok (some (position, v1)), back1) → position = place ∧ v1 = SourceTick.view s g x.packets ∧
        Lent { x with hosts := hs } work.node.state_slot.val flow place s i g back1 := by
    intro position v1 back1 borrow
    obtain ⟨s1, i1, g1, L, rfl⟩ := lent (x := { x with hosts := hs }) whole borrow
    obtain rfl : s1 = s := Option.some.inj ((L.state.symm.trans (by change (states hs)[_]? = _; rw [own'])).trans host)
    obtain rfl : i1 = i := Option.some.inj ((L.index.symm.trans (by change (indices hs)[_]? = _; rw [slots'])).trans slot)
    have eq := same (L.first.symm.trans first)
    simp only [Prod.mk.injEq, Option.some.injEq, and_true] at eq
    subst eq
    obtain rfl : g1 = g := Option.some.inj (L.generator.symm.trans sender)
    exact ⟨rfl, rfl, L⟩
  have opening' : ControlFrame.result (scalar.stage.opening g.kind (s.stages.val[place.val]?.join)) = some opening := by
    rw [stage', opens]; rfl
  cases opening with
  | none => cases same act5
  | some o2 =>
  cases o2 with
  | Tcp =>
    try dsimp only at act5
    refine absurd opens ?_
    unfold scalar.stage.opening
    cases kind : g.kind with
    | Tcp t => exact absurd kind (plain host slot first sender)
    | Constant c => cases stage with
      | none => simp
      | some st => simp only []; split <;> simp
    | _ => simp
  | Timer timer =>
    try dsimp only at act5
    unfold scalar.host.TransitionState.start_compute_stage at act5
    dsimp only at act5
    obtain ⟨r2, convert, act6⟩ := bound act5
    obtain ⟨count, unwrap, act7⟩ := bound act6
    obtain ⟨⟨r3, back1⟩, borrow, act8⟩ := bound act7
    clear act5 act6 act7
    cases r3 with
    | Err e => cases same act8
    | Ok o =>
    cases o with
    | none => cases same act8
    | some p =>
    obtain ⟨position, v1⟩ := p
    obtain ⟨rfl, rfl, L⟩ := found borrow
    try simp only [uncurry] at act8
    obtain ⟨⟨r4, seq'⟩, start, act9⟩ := bound act8
    clear act8
    cases r4 with
    | Err e => simp at act9
    | Ok st =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, uncurry] at act9
    cases same act9
    have R := relent (g' := { g with next_emission := st.next }) (seq := seq') L
    refine ⟨s, i, position, g, ⟨{ g with next_emission := st.next }, seq', st.request.map fun r => (some r.1, r.2)⟩,
      host, slot, first, sender, ?_, .inl ⟨_, rfl, rfl⟩, rfl, R.1, back0 R.2⟩
    have count' : ControlFrame.nodes x.image = some count := by
      unfold ControlFrame.nodes
      rw [show U64.Insts.CoreConvertTryFromUsizeTryFromIntError.try_from (alloc.vec.Vec.len x.image.nodes) = ok r2 from convert,
        bind_ok, show lift (core.result.Result.unwrap_or r2 core.num.U64.MAX) = ok count from unwrap]
      rfl
    have start' : scalar.stage.Timer.start timer work.node.id flow work.parent.key.time_ns x.image.stop_time_ns count
        s.next_payload_seq = ok (.Ok st, seq') := start
    simp only [opened, opening', count', start', Option.bind_some, Option.bind_eq_bind, ControlFrame.result_ok]
  | Roce =>
    try dsimp only at act5
    unfold scalar.host.TransitionState.start_roce_stage at act5
    obtain ⟨⟨r3, back1⟩, borrow, act8⟩ := bound act5
    clear act5
    cases r3 with
    | Err e => cases same act8
    | Ok o =>
    cases o with
    | none => cases same act8
    | some p =>
    obtain ⟨position, v1⟩ := p
    obtain ⟨rfl, rfl, L⟩ := found borrow
    try simp only [uncurry] at act8
    obtain ⟨⟨o1, g1⟩, start, act9⟩ := bound act8
    clear act8
    have start' : scalar.stage.start_roce g work.node.id work.parent.key.time_ns = ok (o1, g1) := start
    cases o1 with
    | none => cases same act9
    | some child =>
    try simp only [uncurry] at act9
    obtain ⟨record', find, act10⟩ := bound act9
    clear act9
    have find' : scalar.selective.find_sender s.roce_selective flow = ok record' := find
    suffices ∃ g2, reopened s.roce_selective flow g1 = some g2 ∧ plan = .Pace child ∧
        x1 = back1 (.Ok (some (position, { SourceTick.view s g x.packets with generator := g2 }))) by
      obtain ⟨g2, arm, rfl, rfl⟩ := this
      have R := relent (g' := g2) (seq := s.next_payload_seq) L
      refine ⟨s, i, position, g, ⟨g2, s.next_payload_seq, some (none, child)⟩, host, slot, first, sender, ?_,
        .inr ⟨child, rfl, rfl⟩, rfl, R.1, back0 R.2⟩
      simp only [opened, opening', start', arm, Option.bind_some, Option.bind_eq_bind, ControlFrame.result_ok, Option.map_some]
    cases record' with
    | none => cases same act10; exact ⟨g1, by simp [reopened, find'], rfl, rfl⟩
    | some q =>
      try dsimp only at act10
      cases kind : g1.kind with
      | Roce r =>
        rw [kind] at act10
        obtain ⟨status, read, act11⟩ := bound act10
        cases same act11
        exact ⟨_, by simp only [reopened, find', kind, read, ControlFrame.result_ok, Option.bind_eq_bind, Option.bind_some], rfl, rfl⟩
      | _ => rw [kind] at act10; cases same act10; exact ⟨g1, by simp [reopened, find', kind], rfl, rfl⟩

/-- `y` holds the packets of `made` in addition to those of `x`. -/
structure Holds' (x y : Rust) (a : Raw) (made : List image.PacketDescriptor) : Prop where
  store : StoreProof.StoreInv StoreProof.payloadOf y.packets
  fresh : ∀ p ∈ made, packets x p.id.val = none ∧ packets y p.id.val = some ⟨p, some a.key.time_ns.val, ⟨0, false⟩⟩
  kept : ∀ id, (∀ p ∈ made, p.id.val ≠ id) → packets y id = packets x id
  distinct : (made.map (·.id.val)).Nodup

/-- The parts of an event that its proposal fixes. -/
def proposed (r : Recorded) : event.NodeId × event.EventKind × event.PayloadId × U64 × Bool :=
  (r.event.target, r.event.kind, r.event.payload, r.event.key.time_ns, r.marked)

/-- **The events `ops`, in order**, written after `before`. -/
def Writes (a : Raw) (seq last : U64) (before out : Children) (ops : List scalar.ChildEmission) : Prop :=
  ∃ rows, Batch a seq before rows last out ∧ rows.map Recorded.wire = emits a seq.val ops ∧
    rows.map proposed = ops.map fun o => (o.target, o.kind, o.payload, o.time_ns, false)

/-- `emit_from_host` writes one event with the number of its host. -/
theorem emit_took {x y : Rust} {node : image.NodeDescriptor} {a : Raw} {op : scalar.ChildEmission} {before out : Children}
    (whole : x.local_node = none) (owner : node.id = a.target)
    (run : scalar.host.TransitionState.emit_from_host x node a op before = ok (.Ok (), y, out)) :
    ∃ s last, (states x.hosts)[node.state_slot.val]? = some s ∧ y.packets = x.packets ∧
      (∀ i, (indices x.hosts)[node.state_slot.val]? = some i →
        Rewritten x y node.state_slot.val { s with next_origin_seq := last } i) ∧
      Writes a s.next_origin_seq last before out [op] := by
  unfold scalar.host.TransitionState.emit_from_host at run
  obtain ⟨⟨r, back⟩, lend, run1⟩ := bound run
  clear run
  cases r with
  | Err e => cases same run1
  | Ok s =>
  obtain ⟨host, put⟩ := state_lent whole lend
  try simp only [uncurry] at run1
  obtain ⟨⟨r1, last, out1⟩, emit, run2⟩ := bound run1
  clear run1
  cases same run2
  obtain ⟨hs, eq, kept, own⟩ := put { s with next_origin_seq := last }
  rw [eq]
  obtain ⟨phase, named, one⟩ := emitted_one owner emit
  refine ⟨s, last, host, rfl, fun i index => ⟨own, ?_, congrArg Prod.snd kept, _, _, _, _, rfl⟩, ?_⟩
  · obtain ⟨inside, value⟩ := List.getElem?_eq_some_iff.mp index
    exact (congrArg Prod.fst kept).trans ((congrArg _ value.symm).trans (List.set_getElem_self inside)).symm
  · refine ⟨[⟨_, none, false⟩], .cons one (.nil _ _), ?_, rfl⟩
    simp [emits, Recorded.wire, EventProof.wire, EventProof.key, named, List.mapIdx_cons]

/-- **`publish` stored the packet and wrote the event** of a sender that starts. -/
theorem publish_took {SPRAY : Bool} {x y : Rust} {work work1 : scalar.stage.Work} {plan : scalar.stage.Publication} {m : Begun}
    (whole : x.local_node = none) (store : StoreProof.StoreInv StoreProof.payloadOf x.packets)
    (owner : work.node.id = work.parent.target)
    (is : (∃ o, plan = .Timer o ∧ m.child = o.map fun r => (some r.1, r.2)) ∨ ∃ c, plan = .Pace c ∧ m.child = some (none, c))
    {s : image.HostState} {i : stage_index.HostStageSlot} (host : (states x.hosts)[work.node.state_slot.val]? = some s)
    (index : (indices x.hosts)[work.node.state_slot.val]? = some i)
    (run : scalar.TransitionState.Insts.Days_executorScalarStageBatch.publish SPRAY x work plan = ok (.Ok (), y, work1)) :
    ∃ last out, work1 = { work with children := out } ∧
      Rewritten x y work.node.state_slot.val { s with next_origin_seq := last } i ∧
      Holds' x y work.parent m.packet.toList ∧
      Writes work.parent s.next_origin_seq last work.children out m.op.toList := by
  unfold scalar.TransitionState.Insts.Days_executorScalarStageBatch.publish at run
  rcases is with ⟨o, rfl, child⟩ | ⟨c, rfl, child⟩
  · cases o with
    | none =>
      cases same run
      have packet : m.packet = none := by simp [Begun.packet, child]
      have op : m.op = none := by simp [Begun.op, child]
      rw [packet, op]
      exact ⟨s.next_origin_seq, work.children, rfl, .refl host index, ⟨store, by simp, fun _ _ => rfl, by simp⟩,
        [], .nil _ _, by simp [emits], rfl⟩
    | some p =>
      obtain ⟨p, c⟩ := p
      have packet : m.packet = some p := by simp [Begun.packet, child]
      have op : m.op = some c := by simp [Begun.op, child]
      try simp only [uncurry] at run
      obtain ⟨⟨r, x1⟩, insert, run1⟩ := bound run
      clear run
      cases r with
      | Err e => simp at run1
      | Ok _ =>
      simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, uncurry] at run1
      obtain ⟨⟨r1, x2, out⟩, emit, run2⟩ := bound run1
      clear run1
      cases same run2
      obtain ⟨absent, ⟨ps, rfl⟩, store1, put⟩ := SourceTick.entered store insert
      obtain ⟨s', last, host', same', R, W⟩ := emit_took (x := { x with packets := ps }) whole owner emit
      obtain rfl : s' = s := Option.some.inj (host'.symm.trans host)
      have R := R i index
      have table : packets y = (packets x).put p.id.val ⟨p, some work.parent.key.time_ns.val, ⟨0, false⟩⟩ := by
        rw [packets, same']; exact put
      rw [packet, op]
      refine ⟨last, out, rfl, ⟨R.hosts, R.slots, R.form, ?_⟩, ⟨by rw [same']; exact store1, ?_, ?_, by simp⟩, W⟩
      · obtain ⟨_, _, _, _, rfl⟩ := R.others; exact ⟨_, _, _, _, rfl⟩
      · intro p' mem
        obtain rfl := List.mem_singleton.mp mem
        exact ⟨absent, by rw [table]; simp [StoreSpec.Map.put]⟩
      · intro id other
        rw [table]
        simp [StoreSpec.Map.put, Ne.symm (other p (by simp))]
  · have packet : m.packet = none := by simp [Begun.packet, child]
    have op : m.op = some c := by simp [Begun.op, child]
    obtain ⟨⟨r1, x2, out⟩, emit, run2⟩ := bound run
    clear run
    cases same run2
    obtain ⟨s', last, host', same', R, W⟩ := emit_took whole owner emit
    obtain rfl : s' = s := Option.some.inj (host'.symm.trans host)
    rw [packet, op]
    refine ⟨last, out, rfl, R i index, ⟨by rw [same']; exact store, by simp, fun _ _ => ?_, by simp⟩, W⟩
    rw [packets, same']

end DispatchProof.HostArm
