import Proof.Dispatch.StageDone
import Proof.Dispatch.StageLanding
import Proof.Dispatch.SourceTurn
import Proof.Dispatch.StageFits

/-! # The tick of a stage, as a turn

`StageTicks` is the plan. The timer ends the stage of its flow, the stages of the host that
wait for this flow count it, and those that have all their inputs start. The packet of a
compute interval ends with it. A stage message leaves for its target first. `stage_turn`
shows that the two shipped handlers are a `Turn` with this plan. -/

namespace DispatchProof.HostArm

open Aeneas Aeneas.Std Result RustTime DaysExecutor DispatchSpec EventProof FelProof.Live
open Model Completion SwitchArm
open SourceTick hiding Children

attribute [local simp] core.result.Result.Insts.CoreOpsTry.branch
  core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual

variable {sentBits : SentBits}

/-! ## The plan -/

/-- The event that takes a `message` to the target of its flow, at the end of its way. -/
def MessageLeaves (message : Bool) (net : image.SimulationImage) (a : Raw) (flow : event.FlowId) (way : U64)
    (op : Option scalar.ChildEmission) : Prop :=
  match message with
  | false => op = none
  | true => ∃ f child, flowOf net flow = some f ∧ scalar.stage.delivery a f.target way = ok (.Ok child) ∧ op = some child

theorem MessageLeaves.once {message : Bool} {net : image.SimulationImage} {a : Raw} {flow : event.FlowId} {way : U64}
    {op op' : Option scalar.ChildEmission} (one : MessageLeaves message net a flow way op) (two : MessageLeaves message net a flow way op') :
    op' = op := by
  cases message with
  | false => exact Eq.trans two (Eq.symm one)
  | true =>
    obtain ⟨f, child, look, run, rfl⟩ := one
    obtain ⟨f', child', look', run', rfl⟩ := two
    obtain rfl := Option.some.inj (look.symm.trans look')
    have eq := same (run.symm.trans run')
    simp only [core.result.Result.Ok.injEq] at eq
    rw [eq]

/-- What the delivery of a message says of its event. -/
theorem message_leaves {a : Raw} {target : event.NodeId} {way : U64} {child : scalar.ChildEmission}
    (run : scalar.stage.delivery a target way = ok (.Ok child)) :
    child.target = target ∧ child.kind = .RemoteArrival ∧ child.payload = a.payload ∧
      child.time_ns.val = a.key.time_ns.val + way.val := by
  unfold scalar.stage.delivery at run
  obtain ⟨o, sum, run⟩ := bound run
  have sum := same sum
  cases o with
  | none => simp [core.option.Option.ok_or] at run
  | some t =>
    simp only [core.option.Option.ok_or, core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at run
    cases same run
    have := U64.checked_add_bv_spec a.key.time_ns way
    rw [sum] at this
    exact ⟨rfl, rfl, rfl, by simpa using this.2.1⟩

/-- **What the tick of a stage does to its host.** `slot`, `position` and `g` are the index, the place and
    the sender that the flow has here. `port` is the sending side of the host, `c` the host after the starts, and
    `ms` are the starts. -/
def StageTicks (message : Bool) (flow : event.FlowId) (k : Kept) (port : TcpBurst.Port) (a : Raw) (b : Born)
    (mark : Option stage_index.HostStageSlot) : Prop :=
  ∃ slot position g g' signal way stages index causes op c ms,
    k.index = some slot ∧ stage_index.HostStageIndex.first_generator slot.index flow = ok (some position, slot.index) ∧
    k.state.generators.val[position.val]? = some g ∧
    StageEnds message a.target a flow (k.state.stages.val[position.val]?.join) g g' signal way ∧
    scalar.complete_local_successors (lentSenders (k.state.generators.set position g')) (lentStages k.state.stages) slot.index
      flow signal noCauses = ok (lentSenders (k.state.generators.set position g'), stages, index, causes) ∧
    MessageLeaves message k.net a flow way op ∧
    Ensues k.net a.target a.key.time_ns k.state.roce_selective
      ⟨k.state.generators.set position g', keptStages stages, k.state.next_payload_seq, index, causes, port⟩ ms c ∧
    b = ⟨{ k.state with generators := c.senders, stages := c.stages, next_payload_seq := c.next }, k.segments, [],
      (ms.filterMap Begun.packet).map (·.id.val), op.toList ++ ms.filterMap Begun.op⟩ ∧
    mark = some { slot with index := c.index }

theorem StageTicks.once {message : Bool} {flow : event.FlowId} {k : Kept} {port : TcpBurst.Port} {a : Raw} {b b' : Born}
    {mark mark' : Option stage_index.HostStageSlot} (one : StageTicks message flow k port a b mark)
    (two : StageTicks message flow k port a b' mark') : b = b' ∧ mark = mark' := by
  obtain ⟨slot, position, g, g1, signal, way, stages, index, causes, op, c, ms, index1, first1, at1, ends1, counts1, leaves1,
    follows1, rfl, rfl⟩ := one
  obtain ⟨slot', position', g', g1', signal', way', stages', index', causes', op', c', ms', index2, first2, at2, ends2, counts2,
    leaves2, follows2, rfl, rfl⟩ := two
  obtain rfl := Option.some.inj (index1.symm.trans index2)
  obtain rfl := Option.some.inj (Prod.mk.inj (same (first1.symm.trans first2))).1
  obtain rfl := Option.some.inj (at1.symm.trans at2)
  obtain ⟨rfl, rfl, rfl⟩ := ends1.once ends2
  have eq := same (counts1.symm.trans counts2)
  simp only [Prod.mk.injEq, true_and] at eq
  obtain ⟨rfl, rfl, rfl⟩ := eq
  obtain rfl := leaves1.once leaves2
  obtain ⟨rfl, rfl⟩ := follows1.once follows2
  exact ⟨rfl, rfl⟩

/-! ## The shipped handlers -/

/-- The end of a stage keeps what the run says of its host. Its sender only sends the packet of its timer. -/
theorem StageEnded.keeps {message : Bool} {way : U64} {x x1 : Rust} {node : image.NodeDescriptor} {a : Raw} {flow : event.FlowId}
    {s : image.HostState} {i : stage_index.HostStageSlot} {position : Usize} {g g' : image.FlowGeneratorState}
    {stages : stage_index.ProbedTable (Option image.CollectiveStage)} {index : stage_index.HostStageIndex}
    {signal : scalar.CompletionSignal} {causes causes' : scalar.PendingCauses}
    (E : StageEnded message way x x1 node a flow s i position g g' stages index signal causes causes')
    (constant : ∃ c, g.kind = .Constant c) (port : TcpBurst.Port) :
    Keeps' s.roce_selective (boardOf x s i causes)
      ⟨s.generators.set position g', keptStages stages, s.next_payload_seq, index, causes', port⟩ := by
  obtain ⟨c, is⟩ := constant
  have is' : g'.kind = .Constant c := E.closed.kind.trans is
  obtain ⟨inside, value⟩ := List.getElem?_eq_some_iff.mp E.at'
  have list : (s.generators.set position g').val = s.generators.val.set position.val g' := by simp
  have C := E.moved plannedOf fun _ _ => rfl
  refine ⟨fun j h there idle => ?_, fun all h mem => ?_, ?_, C.same, fun old j h r t there stage off tcp => ?_, E.table, fun joins old =>
    (completed_indexed E.counts (by
      have count : (lentSenders (s.generators.set position g')).items.val.length = s.generators.val.length := by
        change (s.generators.set position g').val.length = _; rw [list, List.length_set]
      rw [count]; exact old)).1,
    completed_heard E.counts⟩
  · dsimp only [boardOf] at there ⊢
    rw [list]
    by_cases eq : position.val = j
    · subst eq
      obtain rfl := Option.some.inj (there.symm.trans E.at')
      rw [Idle, E.closed.waited] at idle; cases idle
    · exact ⟨h, by rw [List.getElem?_set_ne eq]; exact there, rfl, idle⟩
  · dsimp only at mem
    rw [list] at mem
    rcases List.mem_or_eq_of_mem_set mem with old | rfl
    · exact all h old
    · simp [Counted, is']
  · dsimp only [boardOf]
    rw [list, List.map_set, show fixedOf g' = fixedOf g by simp only [fixedOf, is, is', E.closed.flow]]
    refine List.ext_getElem? fun j => ?_
    by_cases eq : position.val = j
    · subst eq; simp [inside, value]
    · rw [List.getElem?_set_ne eq]
  · dsimp only at there stage
    rw [list] at there
    obtain ⟨r0, was, live⟩ := C.live j r stage
    by_cases eq : position.val = j
    · subst eq
      rw [List.getElem?_set_self inside] at there
      cases there
      rw [is'] at tcp; cases tcp
    · rw [List.getElem?_set_ne eq] at there
      exact old j h r0 t there was (live.trans off) tcp

/-- The host with the tables of `c`, if no TCP sender started. -/
def Board.tables (c : Board) (s : image.HostState) (last : U64) : image.HostState :=
  { s with generators := c.senders, stages := c.stages, next_payload_seq := c.next, next_origin_seq := last }

/-- **The rest of an event that has written its counters**, from any state and after any events: the stages that are
    ready start. No TCP sender of the host has a stage. -/
theorem stage_followed {SPRAY : Bool} {x y : Rust} {node : image.NodeDescriptor} {a : Raw} {causes : scalar.PendingCauses}
    {before out : Children} {s : image.HostState} {i : stage_index.HostStageSlot} (supplied : Supplied x node.id s i causes)
    (owner : node.id = a.target)
    (host : (states x.hosts)[node.state_slot.val]? = some s) (index : (indices x.hosts)[node.state_slot.val]? = some i)
    (plain : (boardOf x s i causes).Plain) (rest : StageReleases SPRAY x y node a causes before out) :
    ∃ c ms last, Ensues x.image node.id a.key.time_ns s.roce_selective (boardOf x s i causes) ms c ∧
      Keeps' s.roce_selective (boardOf x s i causes) c ∧
      AllBegin x.image node.id a.key.time_ns s.generators.val s.next_payload_seq ms c.next ∧
      Rewritten x y node.state_slot.val (c.tables s last) { i with index := c.index } ∧
      y.tcp_sent_segments = x.tcp_sent_segments ∧
      Holds' x y a (ms.filterMap Begun.packet) ∧ Writes a s.next_origin_seq last before out (ms.filterMap Begun.op) := by
  rcases rest with ⟨none', rfl, rfl⟩ | ⟨some', ordinal, z, work, act, traced, rfl⟩
  · exact ⟨boardOf _ s i causes, [], s.next_origin_seq, .inl ⟨none', rfl, rfl⟩, .refl _, .nil, .refl host index, rfl,
      ⟨supplied.store, by simp, fun _ _ => rfl, by simp⟩, [], .nil _ _, by simp [emits], rfl⟩
  · obtain ⟨c, ms, q, last, opens, _, R, _, H, W, _, quiet⟩ :=
      launched (work := workFrom node a causes before) supplied owner host index (.inr plain) act
    obtain ⟨K, _, begins, _⟩ := opens.kept supplied.sound supplied.low supplied.counted supplied.unreleased
    obtain ⟨port, _, _, ops, made⟩ := opens.bare plain supplied.sound supplied.low supplied.counted supplied.unreleased
    obtain ⟨rfl, ledger⟩ := quiet plain
    rw [ops] at W
    rw [made] at H
    have same2 : c.host s s.queue last = c.tables s last := by unfold Board.host; rw [port]; rfl
    rw [same2] at R
    obtain ⟨host2, slot2⟩ := R.here host index
    obtain ⟨R', same'⟩ := (traced (R.whole supplied.whole)).rewritten host2 slot2
    have eq : packets y = packets z := by rw [packets, packets, same'.1]
    exact ⟨c, ms, last, .inr ⟨some', opens⟩, K, begins, R.trans R', same'.2.trans ledger, ⟨by rw [same'.1]; exact H.store,
      fun p mem => by rw [eq]; exact H.fresh p mem, fun id other => by rw [eq]; exact H.kept id other, H.distinct⟩, W⟩

/-- The packets of the starts, as those of stages of an earlier state `b0` of the host's tables. -/
private theorem Ensues.begets_from {net : image.SimulationImage} {node : event.NodeId} {now : U64} {sel} {b0 b c : Board}
    {ms : List Begun} (all : Ensues net node now sel b ms c) (sound : Sound b) (low : node.val < net.nodes.val.length)
    (counted : ∀ g ∈ b.senders.val, Counted sel g) (unreleased : Unreleased b.senders.val b.stages.val) (K : Keeps' sel b0 b) :
    ∀ p ∈ ms.filterMap Begun.packet, Begets b0.senders.val b0.stages.val p.kind p.flow :=
  fun p inside => (all.begets sound low counted unreleased p inside).earlier K.rests K.fixed K.planned

/-- **What a successful tick of a stage did.** `z` is the store after the end of the timer's packet. -/
structure StageTicked (message : Bool) (x y z : Rust) (node : image.NodeDescriptor) (a : Raw) (flow : event.FlowId)
    (s : image.HostState) (i : stage_index.HostStageSlot) (op : Option scalar.ChildEmission) (c : Board) (ms : List Begun)
    (last : U64) (before out : Children) : Prop where
  host : (states x.hosts)[node.state_slot.val]? = some s
  slot : (indices x.hosts)[node.state_slot.val]? = some i
  does : ∀ {k : Kept}, k.index = some i → k.net = x.image → k.state.generators = s.generators → k.state.stages = s.stages →
    k.state.next_payload_seq = s.next_payload_seq → k.state.roce_selective = s.roce_selective →
    StageTicks message flow k (TcpBurst.portOf (TcpTimeout.sends s) x s) a ⟨{ k.state with generators := c.senders, stages := c.stages, next_payload_seq := c.next },
      k.segments, [], (ms.filterMap Begun.packet).map (·.id.val), op.toList ++ ms.filterMap Begun.op⟩ (some { i with index := c.index })
  leaves : ∃ way g, MessageLeaves message x.image a flow way op ∧ g ∈ s.generators.val ∧ g.flow = flow ∧
    (message = true → ∃ c, g.kind = .Constant c ∧ way = c.first_departure_ns)
  keeps : Keeps' s.roce_selective (boardOf x s i noCauses) c
  begins : AllBegin x.image node.id a.key.time_ns s.generators.val s.next_payload_seq ms c.next
  ledger : y.tcp_sent_segments = x.tcp_sent_segments
  row : Rewritten x y node.state_slot.val (c.tables s last) { i with index := c.index }
  packet : if message then packets z = packets x else StoreSpec.drop (packets x) a.payload.val false = .ok (packets z)
  stored : Holds' z y a (ms.filterMap Begun.packet)
  /-- Each new packet is of a stage of the host whose sender is not done. -/
  begets : ∀ p ∈ ms.filterMap Begun.packet, Begets s.generators.val s.stages.val p.kind p.flow
  writes : Writes a s.next_origin_seq last before out (op.toList ++ ms.filterMap Begun.op)

/-- The two handlers of a stage's timer. -/
def StageHandler (SPRAY : Bool) (message : Bool) (x : Rust) (node : image.NodeDescriptor) (a : Raw) (flow : event.FlowId)
    (before : Children) (y : Rust) (out : Children) : Prop :=
  match message with
  | false => scalar.host.TransitionState.host_compute_timer SPRAY x node a flow before = ok (.Ok (), y, out)
  | true => scalar.host.TransitionState.host_notify_timer SPRAY x node a flow before = ok (.Ok (), y, out)

/-- **The shipped handlers of a stage's timer**, from their success. `constant` says that a compute stage has a
    constant sender. A stage message is checked by the code. -/
theorem stage_ticked {SPRAY message : Bool} {x y : Rust} {node : image.NodeDescriptor} {a : Raw} {flow : event.FlowId}
    {before out : Children} {s : image.HostState} {i : stage_index.HostStageSlot} (supplied : Supplied x node.id s i noCauses)
    (owner : node.id = a.target) (apart : a.payload ∉ s.queue.contents)
    (host : (states x.hosts)[node.state_slot.val]? = some s) (slot : (indices x.hosts)[node.state_slot.val]? = some i)
    (plain : NoTcpStage s)
    (constant : ∀ {p : Nat} {g : image.FlowGeneratorState} {r d}, s.generators.val[p]? = some g →
      s.stages.val[p]? = some (some r) → r.role = .Compute d → ∃ c, g.kind = .Constant c)
    (run : StageHandler SPRAY message x node a flow before y out) :
    ∃ z op c ms last, StageTicked message x y z node a flow s i op c ms last before out := by
  have whole := supplied.whole
  have store := supplied.store
  have sound := supplied.sound
  have plain : (boardOf x s i noCauses).Plain := fun _ _ _ _ one two => plain one two
  have own : ∀ {position : Usize} {g : image.FlowGeneratorState},
      stage_index.HostStageIndex.first_generator i.index flow = ok (some position, i.index) →
      s.generators.val[position.val]? = some g → g.flow = flow := fun first at' => sound.finds rfl (first_position_of first) at'
  cases message with
  | false =>
    obtain ⟨x1, ps, s', i', position, g, g', stages, index, signal, causes, E, store1, ends, rest⟩ := compute_ticked whole store run
    obtain rfl := Option.some.inj (host.symm.trans E.host)
    obtain rfl := Option.some.inj (slot.symm.trans E.slot)
    obtain ⟨r, d, computes, role⟩ := E.ends.computes
    have K := E.keeps (constant E.at' (Option.join_eq_some_iff.mp computes) role)
    obtain ⟨hs, rfl, R⟩ := E.row
    let s1 : image.HostState := { s with generators := s.generators.set position g', stages := keptStages stages }
    let z : Rust := { x with hosts := hs, packets := ps }
    have R1 : Rewritten x z node.state_slot.val s1 { i with index := index } := ⟨R.hosts, R.slots, R.form, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    obtain ⟨host1, slot1⟩ := R1.here host slot
    have K := K (TcpBurst.portOf (TcpTimeout.sends s1) z s1)
    have supplied1 : Supplied z node.id s1 { i with index := index } causes :=
      supplied.moved R1.moved store1 rfl K (E.keys keyed_none) supplied.sorted supplied.older
    -- The packets that wait look the same without the packet of the timer.
    have port1 : TcpBurst.portOf (TcpTimeout.sends s1) z s1 = TcpBurst.portOf (TcpTimeout.sends s) x s := by
      have look : (s.queue.contents.map (·.val)).map (seesIn (packets z)) = (s.queue.contents.map (·.val)).map (seesIn (packets x)) := by
        refine List.map_congr_left fun o mem => ?_
        obtain ⟨o, waits, rfl⟩ := List.mem_map.mp mem
        obtain ⟨_, _, kept, _⟩ := drop_leaves ends
        unfold seesIn
        rw [kept _ fun eq => apart (UScalar.eq_of_val_eq eq ▸ waits)]
      have flows : TcpTimeout.sends s1 = TcpTimeout.sends s := sends_same K.fixed
      rw [flows]
      unfold TcpBurst.portOf
      change (⟨(_, (s.queue.contents.map (·.val)).map (seesIn (packets z))), _, _, _, _⟩ : TcpBurst.Port) = _
      rw [look]
    obtain ⟨c, ms, last, follows, K2, begins, R2, ledger, H, W⟩ := stage_followed (x := z) (s := s1) (i := { i with index := index })
      supplied1 owner host1 slot1 (Board.Plain.kept plain K) rest
    have feeds := follows.begets_from supplied1.sound supplied1.low supplied1.counted supplied1.unreleased K
    unfold boardOf at follows
    rw [port1] at follows
    refine ⟨z, none, c, ms, last, ⟨host, slot, ?_, ⟨0#u64, g, rfl, List.mem_of_getElem? E.at', own E.first E.at', nofun⟩, K.trans K2,
      begins.earlier K, ledger, R1.trans R2, ends, H, feeds, W⟩⟩
    intro k one net gens stages' seq sel
    refine ⟨i, position, g, g', signal, 0#u64, stages, index, causes, none, c, ms, one, E.first, by rw [gens]; exact E.at',
      by rw [stages', ← owner]; exact E.ends, by rw [gens, stages']; exact E.counts, rfl, ?_, rfl, rfl⟩
    rw [net, sel, gens, seq, ← owner]; exact follows
  | true =>
    obtain ⟨x1, x2, mid, s', i', position, g, g', stages, index, signal, causes, d, f, child, E, kind, look, deliver, send, rest⟩ :=
      notify_ticked whole run
    obtain rfl := Option.some.inj (host.symm.trans E.host)
    obtain rfl := Option.some.inj (slot.symm.trans E.slot)
    have K := E.keeps ⟨d, kind⟩
    obtain ⟨hs, rfl, R⟩ := E.row
    obtain ⟨host1, slot1⟩ := R.here host slot
    obtain ⟨s2, next, host2, same', R2, W1⟩ := emit_took (R.whole whole) owner send
    obtain rfl := Option.some.inj (host1.symm.trans host2)
    have R2 := R2 _ slot1
    obtain ⟨host3, slot3⟩ := R2.here host1 slot1
    have K := K (TcpBurst.portOf (TcpTimeout.sends s) x s)
    have flows : ({ s with generators := s.generators.set position g', stages := keptStages stages } : image.HostState).generators.val.map fixedOf =
        s.generators.val.map fixedOf := K.fixed
    have port1 : TcpBurst.portOf (TcpTimeout.sends { s with generators := s.generators.set position g', stages := keptStages stages, next_origin_seq := next }) x2
        { s with generators := s.generators.set position g', stages := keptStages stages, next_origin_seq := next } =
          TcpBurst.portOf (TcpTimeout.sends s) x s := by
      rw [show TcpTimeout.sends { s with generators := s.generators.set position g', stages := keptStages stages, next_origin_seq := next } =
        TcpTimeout.sends s from sends_same flows]
      exact same'.port rfl rfl rfl rfl
    have K1 := K
    rw [← port1] at K1
    have supplied1 := supplied.moved (R.trans R2).moved (by rw [same'.1]; exact store) rfl K1 (E.keys keyed_none)
      (by rw [same'.2]; exact supplied.sorted) supplied.older
    obtain ⟨c, ms, last, follows, K2, begins, R3, ledger, H, W2⟩ := stage_followed (i := { i with index := index })
      supplied1 owner host3 slot3 (Board.Plain.kept plain K1) rest
    have feeds := follows.begets_from supplied1.sound supplied1.low supplied1.counted supplied1.unreleased K1
    unfold boardOf at follows
    rw [port1] at follows
    have net2 : x2.image = x.image := R2.image
    rw [net2] at follows begins
    refine ⟨x2, some child, c, ms, last, ⟨host, slot, ?_,
      ⟨d.first_departure_ns, g, ⟨f, child, flow_found look, deliver, rfl⟩, List.mem_of_getElem? E.at',
        own E.first E.at', fun _ => ⟨d, kind, rfl⟩⟩, K1.trans K2,
      begins.earlier K1, ledger.trans same'.2, (R.trans R2).trans R3, ?_, H, feeds, W1.trans W2⟩⟩
    · intro k one net gens stages' seq sel
      refine ⟨i, position, g, g', signal, d.first_departure_ns, stages, index, causes, some child, c, ms, one, E.first,
        by rw [gens]; exact E.at', by rw [stages', ← owner]; exact E.ends, by rw [gens, stages']; exact E.counts,
        ⟨f, child, by rw [net]; exact flow_found look, deliver, rfl⟩, ?_, rfl, rfl⟩
      rw [net, sel, gens, seq, ← owner]; exact follows
    · simp only [ite_true, packets, same'.1]

/-! ## The turn -/

section
variable {SPRAY message : Bool} {x y z : Rust} {node : image.NodeDescriptor} {a : Raw} {flow : event.FlowId}
  {s : image.HostState} {i : stage_index.HostStageSlot} {op : Option scalar.ChildEmission} {c : Board} {ms : List Begun}
  {last : U64} {before out : Children}

/-- The number of each new packet, and what its flow and its kind are. -/
theorem StageTicked.numbered (T : StageTicked message x y z node a flow s i op c ms last before out) (owner : node.id = a.target)
    (low : a.target.val < x.image.nodes.val.length) : ∀ p ∈ ms.filterMap Begun.packet,
      p.id.val % x.image.nodes.val.length = a.target.val ∧ s.next_payload_seq.val ≤ p.id.val / x.image.nodes.val.length ∧
      p.id.val / x.image.nodes.val.length < c.next.val ∧ (p.kind = .Data ∨ p.kind = .StageNotify) ∧ p.ecn_marked = false ∧
      SendsIn s.generators.val p.flow := by
  intro p inside
  obtain ⟨count, number, counts, id, above, below, rest⟩ := T.begins.minted.2 p inside
  obtain ⟨l, r⟩ := cursor_refines _ _ _ _ id (by rw [nodes_total counts, owner]; exact low)
  rw [nodes_total counts] at l r
  exact ⟨l.trans (congrArg _ owner), r ▸ above, r ▸ below, rest⟩

/-- What the model reads of an event is in its proposal. -/
private def bringsLater (later : List Nat) (q : event.NodeId × event.EventKind × event.PayloadId × U64 × Bool) : Option Nat :=
  match q.2.1 with
  | .PacketArrival => some q.2.2.1.val
  | .PacingTimer => if q.2.2.1.val ∈ later then some q.2.2.1.val else none
  | _ => none

/-- **The shipped tick of a stage is a turn.** `booked` and `apart` say that the timer's packet was made before and waits
    nowhere. `tokens` says that the packet of a queue pair's timer is no new packet. `leaves` says where a message goes. -/
theorem stage_turn (T : StageTicked message x y z node a flow s i op c ms last before out)
    (owner : node.id = a.target) (low : a.target.val < x.image.nodes.val.length)
    (older : Older x a s) (apart : a.payload ∉ s.queue.contents)
    (booked : a.payload.val % x.image.nodes.val.length = a.target.val →
      a.payload.val / x.image.nodes.val.length < s.next_payload_seq.val)
    {e : StoreSpec.Entry image.PacketDescriptor} (stored : packets x a.payload.val = some e)
    (deferred : Deferred (kindOf e.descriptor.kind)) {token : Nat → Prop} {goes : List Recorded → Recorded → Prop}
    (tokens : ∀ t, TokenIn s.generators.val t → token t.val ∧ t.val ≠ a.payload.val ∧
      t.val ∉ (ms.filterMap Begun.packet).map (·.id.val))
    (leaves : ∀ child rows r, op = some child → r ∈ rows → r.event.kind = .RemoteArrival → r.marked = false →
      r.event.target = child.target → r.event.payload = a.payload → r.event.key.time_ns = child.time_ns →
      (∀ o ∈ rows, o.event.kind = .RemoteArrival ∨ o.event.kind = .PacingTimer → o.event.payload.val = a.payload.val → o = r) →
      goes rows r) :
    Turn SPRAY x y node.state_slot.val a s (c.tables s last) none
      ⟨erase (c.tables s last), (rowOf sentBits x node.state_slot.val s).rest.segments, [],
        (ms.filterMap Begun.packet).map (·.id.val), op.toList ++ ms.filterMap Begun.op⟩ before out
      (some { i with index := c.index }) token goes := by
  have numbered := T.numbered owner low
  have foreign : ∀ p ∈ ms.filterMap Begun.packet, p.id.val ≠ a.payload.val := by
    intro p inside eq
    obtain ⟨home, above, _⟩ := numbered p inside
    rw [eq] at home above
    exact absurd (booked home) (Nat.not_lt.mpr above)
  -- What the end of the timer's packet left.
  have others : ∀ p, p ≠ a.payload.val → packets z p = packets x p := by
    have := T.packet
    cases message with
    | true => intro p _; rw [show packets z = packets x from this]
    | false => obtain ⟨_, _, kept, _⟩ := drop_leaves this; exact kept
  have kept : ∀ p, p ∉ (ms.filterMap Begun.packet).map (·.id.val) → p ≠ a.payload.val → packets y p = packets x p := by
    intro p old other
    rw [T.stored.kept p fun q inside eq => old (List.mem_map.mpr ⟨q, inside, eq⟩)]
    exact others p other
  have fresh : ∀ p ∈ ms.filterMap Begun.packet, packets x p.id.val = none := fun p inside =>
    (others _ (foreign p inside)).symm.trans (T.stored.fresh p inside).1
  -- The events.
  obtain ⟨way, _, departs, _⟩ := T.leaves
  obtain ⟨rows, batch, wires, parts⟩ := T.writes
  have count : last.val = s.next_origin_seq.val + (op.toList ++ ms.filterMap Begun.op).length := by
    have one := (EventProof.batch_result batch).2.1
    have two := congrArg List.length parts
    simp only [List.length_map] at two
    omega
  obtain ⟨brings, each⟩ := T.begins.events (fun t => t.val ∈ (ms.filterMap Begun.packet).map (·.id.val))
    (fun p inside => List.mem_map.mpr ⟨p, inside, rfl⟩) fun t own => (tokens t own).2.2
  have starts : ∀ o ∈ ms.filterMap Begun.op, o.target = a.target ∧ o.kind = .PacingTimer ∧ o.payload.val ≠ a.payload.val ∧
      (o.payload.val ∈ (ms.filterMap Begun.packet).map (·.id.val) ∨ token o.payload.val) := by
    intro o inside
    obtain ⟨target, kind', which⟩ := each o inside
    refine ⟨target.trans owner, kind', ?_⟩
    rcases which with ⟨p, isNew, eq⟩ | own
    · exact ⟨by rw [← eq]; exact foreign p isNew, .inl (List.mem_map.mpr ⟨p, isNew, congrArg _ eq⟩)⟩
    · obtain ⟨is, other, _⟩ := tokens _ own
      exact ⟨other, .inr is⟩
  have goer : ∀ o ∈ op, o.kind = .RemoteArrival ∧ o.payload = a.payload ∧ message = true := by
    intro o is
    cases message with
    | false => cases (show op = none from departs).symm.trans is
    | true =>
      obtain ⟨f, child, _, run, eq⟩ := departs
      obtain rfl := Option.some.inj (eq.symm.trans is)
      obtain ⟨_, kind', payload, _⟩ := message_leaves run
      exact ⟨kind', payload, rfl⟩
  -- The first row takes the message, the others start stages.
  obtain ⟨heads, rest, rfl, headParts, restParts⟩ := List.map_eq_append_iff.mp (parts.trans List.map_append)
  have ofRest : ∀ r ∈ rest, ∃ o ∈ ms.filterMap Begun.op, r.event.target = o.target ∧ r.event.kind = o.kind ∧
      r.event.payload = o.payload ∧ r.marked = false := by
    intro r mem
    obtain ⟨o, inside, eq⟩ := List.mem_map.mp (restParts ▸ List.mem_map_of_mem (f := proposed) mem)
    simp only [proposed, Prod.mk.injEq] at eq
    exact ⟨o, inside, eq.1.symm, eq.2.1.symm, eq.2.2.1.symm, eq.2.2.2.2.symm⟩
  have ofHeads : ∀ r ∈ heads, ∃ o, op = some o ∧ heads = [r] ∧ r.event.target = o.target ∧ r.event.kind = o.kind ∧
      r.event.payload = o.payload ∧ r.event.key.time_ns = o.time_ns ∧ r.marked = false := by
    intro r mem
    cases op with
    | none => rw [List.map_eq_nil_iff.mp headParts] at mem; cases mem
    | some o =>
      obtain ⟨r', eq, is⟩ := List.map_eq_singleton_iff.mp headParts
      subst eq
      obtain rfl := List.mem_singleton.mp mem
      simp only [proposed, Prod.mk.injEq] at is
      exact ⟨o, rfl, rfl, is.1, is.2.1, is.2.2.1, is.2.2.2.1, is.2.2.2.2⟩
  have carrier : ∀ r ∈ heads ++ rest, r.event.payload.val = a.payload.val → r ∈ heads := by
    intro r mem same'
    rcases List.mem_append.mp mem with mem | mem
    · exact mem
    · obtain ⟨o, inside, _, _, payload, _⟩ := ofRest r mem
      exact absurd (by rw [← payload]; exact same') (starts o inside).2.2.1
  have alone : ∀ r ∈ heads ++ rest, ∀ r' ∈ heads ++ rest, r.event.payload.val = a.payload.val →
      r'.event.payload.val = a.payload.val → r = r' := by
    intro r mem r' mem' one two
    obtain ⟨_, _, eq, _⟩ := ofHeads r (carrier r mem one)
    have := carrier r' mem' two
    rw [eq] at this
    exact (List.mem_singleton.mp this).symm
  obtain ⟨o1, o2, o3, o4, o5, o6, o7, o8⟩ := T.row.others
  have flows : c.senders.val.map (·.flow) = s.generators.val.map (·.flow) := by
    have each : ∀ l : List image.FlowGeneratorState, l.map (·.flow) = (l.map fixedOf).map Prod.fst := fun l => by
      rw [List.map_map]; rfl
    rw [each, each, show c.senders.val.map fixedOf = s.generators.val.map fixedOf from T.keeps.fixed]
  have waits : ∀ p ∈ s.queue.contents, packets y p.val = packets x p.val := by
    intro p mem
    refine kept _ (fun isNew => ?_) fun eq => apart (UScalar.eq_of_val_eq eq ▸ mem)
    obtain ⟨q, inside, eq⟩ := List.mem_map.mp isNew
    obtain ⟨home, above, _⟩ := numbered q inside
    rw [eq] at home above
    exact absurd (older p mem home) (Nat.not_lt.mpr above)
  exact
    { old := T.host, states := T.row.hosts, index := Prod.ext T.row.slots T.row.form
      other := ⟨o1, o2, o3, o6⟩, tables := ⟨o4, o5⟩
      calm := ⟨o8, T.ledger, T.row.form⟩
      erased := rfl, flows := flows
      line := by
        change (s.queue.contents.map (·.val), (s.queue.contents.map (·.val)).map (seesIn (packets y))) =
          (s.queue.contents.map (·.val), (s.queue.contents.map (·.val)).map (seesIn (packets x)))
        rw [List.map_map, List.map_map]
        refine congrArg _ (List.map_congr_left fun p mem => ?_)
        simp only [Function.comp, seesIn, waits p mem]
      wake := by simp [joining, Board.tables]
      busy := rfl, departed := rfl, records := rfl
      sends := by
        refine ⟨heads ++ rest, last, batch, wires, count, fun j later => ?_, fun r mem => ?_, fun r mem r' mem' _ _ => alone r mem r' mem', ?_⟩
        · have one : ∀ l : List Recorded, l.filterMap j.brings = (l.map proposed).filterMap (bringsLater ((ms.filterMap Begun.packet).map (·.id.val))) := by
            intro l; rw [List.filterMap_map]
            refine List.filterMap_congr fun r _ => ?_
            simp only [Join.brings, Function.comp, bringsLater, proposed, later]
            cases r.event.kind <;> rfl
          rw [List.filterMap_append, one, one, headParts, restParts, List.filterMap_map, List.filterMap_map]
          have none' : op.toList.filterMap (bringsLater ((ms.filterMap Begun.packet).map (·.id.val)) ∘
              fun o => (o.target, o.kind, o.payload, o.time_ns, false)) = [] := by
            rw [List.filterMap_eq_nil_iff]
            intro o mem
            simp [bringsLater, (goer o (by simpa using mem)).1]
          rw [none', List.nil_append]
          refine (List.filterMap_congr fun o inside => ?_).trans brings
          simp only [Function.comp, bringsLater, (starts o inside).2.1, bringsOp]
        · rcases List.mem_append.mp mem with mem' | mem'
          · obtain ⟨o, is, _, target, kind', payload, time, plain⟩ := ofHeads r mem'
            obtain ⟨remote, carries, _⟩ := goer o is
            have same' : r.event.payload = a.payload := payload.trans carries
            exact .inr ⟨kind'.trans remote, plain, rfl, congrArg _ same', ⟨e, stored, deferred⟩,
              leaves o _ r is mem (kind'.trans remote) plain target same' time fun o' there _ is' =>
                alone o' there r mem is' (congrArg _ same')⟩
          · obtain ⟨o, inside, target, kind', payload, plain⟩ := ofRest r mem'
            obtain ⟨here, timer, _, which⟩ := starts o inside
            refine .inl ⟨target.trans here, plain, .inr (.inr ⟨kind'.trans timer, ?_⟩)⟩
            rw [payload]
            exact which.imp_right .inr
        · have here : packets y a.payload.val = packets z a.payload.val :=
            T.stored.kept _ foreign
          have := T.packet
          cases message with
          | true => exact .same (here.trans (congrFun (show packets z = packets x from this) _))
          | false =>
            obtain ⟨e', at', _, own⟩ := drop_leaves this
            obtain rfl := Option.some.inj (at'.symm.trans stored)
            refine .ended stored deferred (fun e' now => own e' (here ▸ now)) ?_
            rintro ⟨r, mem, _, same'⟩
            obtain ⟨o, is, _⟩ := ofHeads r (carrier r mem same')
            cases (goer o is).2.2
      mine := nofun, inv := T.stored.store, distinct := T.stored.distinct
      absent := fun p mem => by
        obtain ⟨q, inside, rfl⟩ := List.mem_map.mp mem
        exact ⟨fresh q inside, foreign q inside⟩
      enters := fun p mem => by
        obtain ⟨q, inside, rfl⟩ := List.mem_map.mp mem
        obtain ⟨_, _, _, which, plain, g, sender, eq⟩ := numbered q inside
        refine ⟨q, _, (T.stored.fresh q inside).2, List.any_eq_true.mpr ⟨g, sender, by simp [eq]⟩, ?_, nofun, fun _ => which, plain⟩
        rcases which with k | k <;> rw [k]
        · exact .inl rfl
        · exact .inr rfl
      kept := fun p old other => kept p old other
      grows := T.begins.minted.1
      numbered := fun p mem => by
        obtain ⟨q, inside, rfl⟩ := List.mem_map.mp mem
        obtain ⟨one, two, three, _⟩ := numbered q inside
        exact ⟨one, two, three⟩
      paths := .of o2 o7
      chosen := nofun }

/-- The turn keeps what the run says of the senders and the stages. -/
theorem StageTicked.renewed (T : StageTicked message x y z node a flow s i op c ms last before out) {b : Born}
    (state : b.state = erase (c.tables s last)) :
    Renewed (rowOf sentBits x node.state_slot.val s).rest
      (takes (hostOf sentBits x node.state_slot.val s) a none b (some { i with index := c.index })).rest := by
  have index : (rowOf sentBits x node.state_slot.val s).rest.index = some i := T.slot
  refine
    { rests := ?_, counted := ?_, fixed := ?_, records := ?_, planned := ?_, unreleased := ?_, table := ?table, indexed := ?indexed, received := ?_, replies := ?_ }
  case table =>
    change (reindex (rowOf sentBits x node.state_slot.val s).rest.index (some { i with index := c.index })).map
      (fun i => i.index.generators_by_flow) = (rowOf sentBits x node.state_slot.val s).rest.index.map
      (fun i => i.index.generators_by_flow)
    rw [index]
    exact congrArg some T.keeps.table
  case indexed =>
    refine ⟨?_, ?heard⟩
    case heard =>
      change (reindex (rowOf sentBits x node.state_slot.val s).rest.index (some { i with index := c.index })).map
        (fun i => i.index.receivers_by_flow) = (rowOf sentBits x node.state_slot.val s).rest.index.map
        (fun i => i.index.receivers_by_flow)
      rw [index]
      exact congrArg some T.keeps.heard
    intro _ joins old v is
    change (reindex (rowOf sentBits x node.state_slot.val s).rest.index (some { i with index := c.index })).map
      (fun i => i.index.stage_views) = some v at is
    rw [index] at is
    obtain rfl := Option.some.inj is
    have now := T.keeps.indexed joins (old _ (by unfold othersOf; rw [index]; rfl))
    simp only [takes, state]
    exact now
  all_goals simp only [takes, state]
  · exact T.keeps.rests
  · exact T.keeps.counted
  · exact T.keeps.fixed
  · rfl
  · exact T.keeps.planned
  · exact T.keeps.unreleased
  · exact id
  · rfl

end

end DispatchProof.HostArm
