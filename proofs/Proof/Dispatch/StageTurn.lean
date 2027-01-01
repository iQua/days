import Proof.Dispatch.StageDone
import Proof.Dispatch.StageStarts

/-! # The tick of a stage, as a turn

`StageTicks` is the plan. The timer ends the stage of its flow, the stages of the host that
wait for this flow count it, and those that have all their inputs start. The packet of a
compute interval ends with it. A stage message leaves for its target first. The first window of a TCP
sender joins the queue at once. `stage_turn`
shows that the two shipped handlers are a `Turn` with this plan. -/

namespace DispatchProof.HostArm

open Aeneas Aeneas.Std Result RustTime DaysExecutor DispatchSpec EventProof FelProof.Live
open Model Completion SwitchArm
open SourceTick hiding Children

attribute [local simp] core.result.Result.Insts.CoreOpsTry.branch
  core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual

variable {sentBits : SentBits}

/-- What a drop leaves of the packet itself. -/
theorem drop_leaves {m m' : StoreSpec.Map (StoreSpec.Entry image.PacketDescriptor)} {p : Nat} {wait : Bool}
    (run : StoreSpec.drop m p wait = .ok m') : ∃ e, m p = some e ∧ (∀ q, q ≠ p → m' q = m q) ∧
      ∀ e', m' p = some e' → e'.descriptor = e.descriptor ∧ e'.resident.transmitters = e.resident.transmitters ∧
        0 < e'.resident.transmitters ∧ e'.resident.terminal = true := by
  unfold StoreSpec.drop at run
  split at run
  · cases run
  · rename_i e found
    have eq := Except.ok.inj run
    subst eq
    refine ⟨e, found, fun q other => ?_, fun e' now => ?_⟩
    · unfold StoreSpec.settle
      split <;> simp [StoreSpec.Map.erase, StoreSpec.Map.put, other]
    · unfold StoreSpec.settle at now
      split at now
      · simp [StoreSpec.Map.erase] at now
      · rename_i kept
        simp only [StoreSpec.Map.put, ite_true, Option.some.injEq] at now
        subst now
        refine ⟨rfl, rfl, Nat.pos_of_ne_zero fun free => kept ?_, rfl⟩
        have free : e.resident.transmitters = 0 := free
        simp [QueueSpec.Resident.released, QueueSpec.Resident.drop, free]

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
    Ensues k.net a.target a.key.time_ns
      ⟨k.state.generators.set position g', keptStages stages, k.state.next_payload_seq, index, causes, port, k.state.roce_selective⟩ ms c ∧
    b = ⟨(k.after slot c).state, c.port.sent.entries, ms.flatMap Begun.burst,
      (ms.filterMap Begun.packet).map (·.id.val), op.toList ++ ms.flatMap Begun.ops⟩ ∧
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
    (constant : ∃ c, g.kind = .Constant c) (port : TcpBurst.Port) (boards : tickersOf port.boards = tickersOf (scores s.tcp_receivers) := by rfl) :
    Keeps' s.roce_selective (boardOf x s i causes)
      ⟨s.generators.set position g', keptStages stages, s.next_payload_seq, index, causes', port, s.roce_selective⟩ := by
  obtain ⟨c, is⟩ := constant
  have is' : g'.kind = .Constant c := E.closed.kind.trans is
  obtain ⟨inside, value⟩ := List.getElem?_eq_some_iff.mp E.at'
  have list : (s.generators.set position g').val = s.generators.val.set position.val g' := by simp
  have C := E.moved plannedOf fun _ _ => rfl
  refine ⟨fun j h there idle => ?_, fun all h mem => ?_, ?_, C.same, boards, fun old => Unreleased.tickers (fun j h r t there stage off tcp => ?_) boards, E.table, fun joins old =>
    (completed_indexed E.counts (by
      have count : (lentSenders (s.generators.set position g')).items.val.length = s.generators.val.length := by
        change (s.generators.set position g').val.length = _; rw [list, List.length_set]
      rw [count]; exact old)).1,
    completed_heard E.counts, ?_⟩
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
  · dsimp only [boardOf]
    rw [list, List.map_set, standing_plain (show fixedOf g' = fixedOf g by simp only [fixedOf, is, is', E.closed.flow]) (by rw [grid, is])]
    refine List.ext_getElem? fun j => ?_
    by_cases eq : position.val = j
    · subst eq; simp [inside, value]
    · rw [List.getElem?_set_ne eq]

/-- The sender of the ended stage is no TCP sender. -/
theorem StageEnded.ids {message : Bool} {way : U64} {x x1 : Rust} {node : image.NodeDescriptor} {a : Raw} {flow : event.FlowId}
    {s : image.HostState} {i : stage_index.HostStageSlot} {position : Usize} {g g' : image.FlowGeneratorState}
    {stages : stage_index.ProbedTable (Option image.CollectiveStage)} {index : stage_index.HostStageIndex}
    {signal : scalar.CompletionSignal} {causes causes' : scalar.PendingCauses}
    (E : StageEnded message way x x1 node a flow s i position g g' stages index signal causes causes')
    (constant : ∃ c, g.kind = .Constant c) {nodes : Nat} (old : (boardOf x s i causes).Ids nodes) :
    ∀ g ∈ (s.generators.set position g').val, IdsIssued nodes s.next_payload_seq.val g := by
  intro k mem
  rw [alloc.vec.Vec.set_val_eq] at mem
  rcases List.mem_or_eq_of_mem_set mem with there | rfl
  · exact old k there
  · intro t is
    obtain ⟨c, kind⟩ := constant
    exact nomatch (E.closed.kind.trans kind).symm.trans is

/-- So the scoreboards of the TCP senders stay right. -/
theorem StageEnded.agreed {message : Bool} {way : U64} {x x1 : Rust} {node : image.NodeDescriptor} {a : Raw} {flow : event.FlowId}
    {s : image.HostState} {i : stage_index.HostStageSlot} {position : Usize} {g g' : image.FlowGeneratorState}
    {stages : stage_index.ProbedTable (Option image.CollectiveStage)} {index : stage_index.HostStageIndex}
    {signal : scalar.CompletionSignal} {causes causes' : scalar.PendingCauses}
    (E : StageEnded message way x x1 node a flow s i position g g' stages index signal causes causes')
    (constant : ∃ c, g.kind = .Constant c) {o : Scores} (old : Boarded s.generators.val o) :
    Boarded (s.generators.set position g').val o := by
  obtain ⟨c, was⟩ := constant
  rw [alloc.vec.Vec.set_val_eq]
  exact old.write E.at' (by simp only [fixedOf, E.closed.kind, E.closed.flow]) fun t is => nomatch was.symm.trans is

/-- **The transmitter wakes in the starts** only by the event `TxReady` of a first window. -/
theorem Openings.woke {net : image.SimulationImage} {node : event.NodeId} {now : U64} {b c : Board} {ms : List Begun}
    (all : Openings net node now b ms c) : c.port.wake = (b.port.wake || (ms.flatMap Begun.rings).any waking) := by
  induction all with
  | done _ => simp
  | @more b b' b'' m ms one _ ih =>
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, start, _⟩ := one
    have here : b'.port.wake = (b.port.wake || m.rings.any waking) := by
      cases start with
      | plain run stays => rw [stays, (opened_bare run).2.1]; simp
      | @window _ timer ready tick _ B made =>
        rw [B.wake, made]
        cases timer <;> cases ready <;> rfl
    rw [ih, here, List.flatMap_cons, List.any_append, Bool.or_assoc]

theorem Ensues.woke {net : image.SimulationImage} {node node' : event.NodeId} {now : U64} {b c : Board} {ms : List Begun}
    {l : List image.FlowGeneratorState} {seq last : U64} {T : List (event.FlowId × event.PayloadId)} (one : Ensues net node now b ms c) (begins : AllBegin T net node' now l seq ms last) :
    c.port.wake = (b.port.wake || (ms.flatMap Begun.ops).any waking) := by
  have rings : (ms.flatMap Begun.ops).any waking = (ms.flatMap Begun.rings).any waking := by
    have each : ∀ m ∈ ms, m.op.toList.any waking = false := by
      intro m inside
      cases is : m.op with
      | none => rfl
      | some o => simp [waking, begins.paces o (List.mem_filterMap.mpr ⟨m, inside, is⟩)]
    clear one begins
    induction ms with
    | nil => rfl
    | cons m ms ih =>
      rw [List.flatMap_cons, List.flatMap_cons, List.any_append, List.any_append, ih fun m inside => each m (List.mem_cons_of_mem _ inside),
        Begun.ops, List.any_append, each m (List.mem_cons_self ..), Bool.or_false]
  rw [rings]
  rcases one with ⟨_, rfl, rfl⟩ | ⟨_, opens⟩
  · simp
  · exact opens.woke

/-- The packets of the starts, as those of stages of an earlier state `b0` of the host's tables. -/
private theorem Ensues.begets_from {net : image.SimulationImage} {node : event.NodeId} {now : U64} {sel} {b0 b c : Board}
    {ms : List Begun} (all : Ensues net node now b ms c) (sound : Sound b) (low : node.val < net.nodes.val.length)
    (counted : ∀ g ∈ b.senders.val, Counted sel g) (unreleased : Unreleased b.port.boards b.senders.val b.stages.val)
    (agrees : b.Agrees) (K : Keeps' sel b0 b) :
    ∀ p ∈ ms.filterMap Begun.packet, Begets b0.senders.val b0.stages.val p.kind p.flow :=
  fun p inside => (all.begets sound low counted unreleased agrees p inside).earlier K.rests K.fixed K.planned

/-- **What a successful tick of a stage did.** `z` is the store after the end of the timer's packet. -/
structure StageTicked (SPRAY message : Bool) (x y z : Rust) (node : image.NodeDescriptor) (a : Raw) (flow : event.FlowId)
    (s : image.HostState) (i : stage_index.HostStageSlot) (op : Option scalar.ChildEmission) (c : Board) (ms : List Begun)
    (q : alloc.collections.vec_deque.VecDeque event.PayloadId alloc.alloc.Global) (last : U64) (before out : Children) : Prop where
  host : (states x.hosts)[node.state_slot.val]? = some s
  slot : (indices x.hosts)[node.state_slot.val]? = some i
  does : ∀ {k : Kept}, k.index = some i → k.net = x.image → k.state.generators = s.generators → k.state.stages = s.stages →
    k.state.next_payload_seq = s.next_payload_seq → k.state.roce_selective = s.roce_selective →
    StageTicks message flow k (TcpBurst.portOf (TcpTimeout.sends s) x s) a ⟨(k.after i c).state, c.port.sent.entries, ms.flatMap Begun.burst,
      (ms.filterMap Begun.packet).map (·.id.val), op.toList ++ ms.flatMap Begun.ops⟩ (some { i with index := c.index })
  leaves : ∃ way g, MessageLeaves message x.image a flow way op ∧ g ∈ s.generators.val ∧ g.flow = flow ∧
    (message = true → ∃ c, g.kind = .Constant c ∧ way = c.first_departure_ns)
  keeps : Keeps' s.roce_selective (boardOf x s i noCauses) c
  recovery : SameRecovery s.roce_selective c.pairs
  begins : AllBegin (tickersOf (scores s.tcp_receivers)) x.image node.id a.key.time_ns s.generators.val s.next_payload_seq ms c.next
  notes : TcpBurst.Notes s.generators.val x.tcp_sent_segments y.tcp_sent_segments (ms.flatMap Begun.burst)
  /-- With spraying each segment gets its path. -/
  row : Rewritten x y node.state_slot.val (c.host s q last) { i with index := c.index } (drawing SPRAY (ms.flatMap Begun.burst))
    (ms.flatMap Begun.burst)
  /-- The sending side after the call, and what joined it. -/
  port : c.port = TcpBurst.portOf (TcpTimeout.sends s) y (c.host s q last)
  queued : c.port.queue = line a.key.time_ns (TcpBurst.portOf (TcpTimeout.sends s) x s).queue (ms.flatMap Begun.burst)
  woke : c.port.wake = (s.tx_ready_pending || (ms.flatMap Begun.ops).any waking)
  issued : (boardOf x s i noCauses).Ids x.image.nodes.val.length → c.Ids x.image.nodes.val.length
  /-- The senders still agree with their scoreboards. -/
  agreed : Boarded c.senders.val (scores (c.host s q last).tcp_receivers)
  packet : if message then packets z = packets x else StoreSpec.drop (packets x) a.payload.val false = .ok (packets z)
  stored : Holds' z y a (ms.flatMap Begun.made)
  /-- The end of the timer's packet saves no length. -/
  lengths : ∀ p, packets z p ≠ none → saved z.packets p = saved x.packets p
  /-- Each wake is for a packet of the queue. -/
  woken : ∀ o ∈ ms.flatMap Begun.ops, o.kind = .TxReady → o.payload.val ∈ c.port.queue.1
  /-- Each new packet is of a stage of the host whose sender is not done. -/
  begets : ∀ p ∈ ms.filterMap Begun.packet, Begets s.generators.val s.stages.val p.kind p.flow
  writes : Writes a s.next_origin_seq last before out (op.toList ++ ms.flatMap Begun.ops)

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
    (constant : ∀ {p : Nat} {g : image.FlowGeneratorState} {r d}, s.generators.val[p]? = some g →
      s.stages.val[p]? = some (some r) → r.role = .Compute d → ∃ c, g.kind = .Constant c)
    (run : StageHandler SPRAY message x node a flow before y out) :
    ∃ z op c ms q last, StageTicked SPRAY message x y z node a flow s i op c ms q last before out := by
  have whole := supplied.whole
  have store := supplied.store
  have sound := supplied.sound
  have own : ∀ {position : Usize} {g : image.FlowGeneratorState},
      stage_index.HostStageIndex.first_generator i.index flow = ok (some position, i.index) →
      s.generators.val[position.val]? = some g → g.flow = flow := fun first at' => sound.finds rfl (first_position_of first) at'
  cases message with
  | false =>
    obtain ⟨x1, ps, s', i', position, g, g', stages, index, signal, causes, E, store1, ends, lengths, rest⟩ := compute_ticked whole store run
    obtain rfl := Option.some.inj (host.symm.trans E.host)
    obtain rfl := Option.some.inj (slot.symm.trans E.slot)
    obtain ⟨r, d, computes, role⟩ := E.ends.computes
    have K := fun port boards => E.keeps (constant E.at' (Option.join_eq_some_iff.mp computes) role) port boards
    obtain ⟨hs, rfl, R⟩ := E.row
    let s1 : image.HostState := { s with generators := s.generators.set position g', stages := keptStages stages }
    let z : Rust := { x with hosts := hs, packets := ps }
    have R1 : Rewritten x z node.state_slot.val s1 { i with index := index } := ⟨R.hosts, R.slots, R.form, ⟨rfl, rfl⟩, .silent rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    obtain ⟨host1, slot1⟩ := R1.here host slot
    have K := K (TcpBurst.portOf (TcpTimeout.sends s1) z s1) rfl
    have supplied1 : Supplied z node.id s1 { i with index := index } causes :=
      supplied.moved R1.moved store1 rfl K
        (E.agreed (constant E.at' (Option.join_eq_some_iff.mp computes) role) supplied.agrees) (E.keys keyed_none) supplied.sorted supplied.older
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
      change (⟨(_, (s.queue.contents.map (·.val)).map (seesIn (packets z))), _, _, _, _, _⟩ : TcpBurst.Port) = _
      rw [look]
    obtain ⟨c, ms, q, last, S⟩ := stages_started (x := z) (s := s1) (i := { i with index := index })
      supplied1 owner host1 slot1 rest
    have follows := S.follows
    have feeds := follows.begets_from supplied1.sound supplied1.low supplied1.counted supplied1.unreleased supplied1.agrees K
    unfold boardOf at follows
    rw [port1] at follows
    refine ⟨z, none, c, ms, q, last, ⟨host, slot, ?_, ⟨0#u64, g, rfl, List.mem_of_getElem? E.at', own E.first E.at', nofun⟩, K.trans S.keeps, S.follows.recovery,
      S.begins.earlier K, S.notes.fixed K.fixed, R1.trans S.row, S.port.trans (by rw [show TcpTimeout.sends s1 = TcpTimeout.sends s from sends_same K.fixed]; rfl),
      follows.queued.1, follows.woke S.begins,
      fun old => S.issued (E.ids (constant E.at' (Option.join_eq_some_iff.mp computes) role) old), S.agreed, ends, S.holds, lengths, S.follows.woken (by simp [boardOf, TcpBurst.portOf]) S.begins, feeds, S.writes⟩⟩
    intro k one net gens stages' seq sel
    refine ⟨i, position, g, g', signal, 0#u64, stages, index, causes, none, c, ms, one, E.first, by rw [gens]; exact E.at',
      by rw [stages', ← owner]; exact E.ends, by rw [gens, stages']; exact E.counts, rfl, ?_, rfl, rfl⟩
    rw [net, gens, seq, sel, ← owner]; exact follows
  | true =>
    obtain ⟨x1, x2, mid, s', i', position, g, g', stages, index, signal, causes, d, f, child, E, kind, look, deliver, send, rest⟩ :=
      notify_ticked whole run
    obtain rfl := Option.some.inj (host.symm.trans E.host)
    obtain rfl := Option.some.inj (slot.symm.trans E.slot)
    have K := fun port boards => E.keeps ⟨d, kind⟩ port boards
    obtain ⟨hs, rfl, R⟩ := E.row
    obtain ⟨host1, slot1⟩ := R.here host slot
    obtain ⟨s2, next, host2, same', R2, W1⟩ := emit_took (R.whole whole) owner send
    obtain rfl := Option.some.inj (host1.symm.trans host2)
    have R2 := R2 _ slot1
    obtain ⟨host3, slot3⟩ := R2.here host1 slot1
    have K := K (TcpBurst.portOf (TcpTimeout.sends s) x s) rfl
    have flows : ({ s with generators := s.generators.set position g', stages := keptStages stages } : image.HostState).generators.val.map fixedOf =
        s.generators.val.map fixedOf := K.fixed
    have port1 : TcpBurst.portOf (TcpTimeout.sends { s with generators := s.generators.set position g', stages := keptStages stages, next_origin_seq := next }) x2
        { s with generators := s.generators.set position g', stages := keptStages stages, next_origin_seq := next } =
          TcpBurst.portOf (TcpTimeout.sends s) x s := by
      rw [show TcpTimeout.sends { s with generators := s.generators.set position g', stages := keptStages stages, next_origin_seq := next } =
        TcpTimeout.sends s from sends_same flows]
      exact same'.port rfl rfl rfl rfl rfl
    have K1 := K
    rw [← port1] at K1
    have supplied1 := supplied.moved (R.trans R2).moved (by rw [same'.1]; exact store) rfl K1 (E.agreed ⟨d, kind⟩ supplied.agrees) (E.keys keyed_none)
      (by rw [same'.2]; exact supplied.sorted) supplied.older
    obtain ⟨c, ms, q, last, S⟩ := stages_started (i := { i with index := index })
      supplied1 owner host3 slot3 rest
    have follows := S.follows
    have begins := S.begins
    have feeds := follows.begets_from supplied1.sound supplied1.low supplied1.counted supplied1.unreleased supplied1.agrees K1
    unfold boardOf at follows
    rw [port1] at follows
    have net2 : x2.image = x.image := R2.image
    rw [net2] at follows begins
    refine ⟨x2, some child, c, ms, q, last, ⟨host, slot, ?_,
      ⟨d.first_departure_ns, g, ⟨f, child, flow_found look, deliver, rfl⟩, List.mem_of_getElem? E.at',
        own E.first E.at', fun _ => ⟨d, kind, rfl⟩⟩, K1.trans S.keeps, S.follows.recovery,
      begins.earlier K1, same'.2 ▸ S.notes.fixed K1.fixed, (R.trans R2).trans S.row,
      S.port.trans (by
        rw [show TcpTimeout.sends { s with generators := s.generators.set position g', stages := keptStages stages, next_origin_seq := next } =
          TcpTimeout.sends s from sends_same flows]
        rfl), follows.queued.1, follows.woke begins,
      fun old => by have := S.issued; rw [net2] at this; exact this (E.ids ⟨d, kind⟩ old), S.agreed, ?_, S.holds, fun p _ => by rw [same'.1], S.follows.woken (by simp [boardOf, TcpBurst.portOf]) S.begins, feeds, W1.trans S.writes⟩⟩
    · intro k one net gens stages' seq sel
      refine ⟨i, position, g, g', signal, d.first_departure_ns, stages, index, causes, some child, c, ms, one, E.first,
        by rw [gens]; exact E.at', by rw [stages', ← owner]; exact E.ends, by rw [gens, stages']; exact E.counts,
        ⟨f, child, by rw [net]; exact flow_found look, deliver, rfl⟩, ?_, rfl, rfl⟩
      rw [net, gens, seq, sel, ← owner]; exact follows
    · simp only [ite_true, packets, same'.1]

/-! ## The turn -/

section
variable {SPRAY message : Bool} {x y z : Rust} {node : image.NodeDescriptor} {a : Raw} {flow : event.FlowId}
  {s : image.HostState} {i : stage_index.HostStageSlot} {op : Option scalar.ChildEmission} {c : Board} {ms : List Begun}
  {q : alloc.collections.vec_deque.VecDeque event.PayloadId alloc.alloc.Global} {last : U64} {before out : Children}

/-- The number of each new packet, and what its flow and its kind are. -/
theorem StageTicked.numbered (T : StageTicked SPRAY message x y z node a flow s i op c ms q last before out) (owner : node.id = a.target)
    (low : a.target.val < x.image.nodes.val.length) : ∀ p ∈ ms.filterMap Begun.packet,
      p.id.val % x.image.nodes.val.length = a.target.val ∧ s.next_payload_seq.val ≤ p.id.val / x.image.nodes.val.length ∧
      p.id.val / x.image.nodes.val.length < c.next.val ∧ (p.kind = .Data ∨ p.kind = .StageNotify) ∧ p.ecn_marked = false ∧
      SendsIn s.generators.val p.flow := by
  intro p inside
  obtain ⟨count, number, counts, id, above, below, rest⟩ := T.begins.minted.2 p inside
  obtain ⟨l, r⟩ := cursor_refines _ _ _ _ id (by rw [nodes_total counts, owner]; exact low)
  rw [nodes_total counts] at l r
  exact ⟨l.trans (congrArg _ owner), r ▸ above, r ▸ below, rest⟩

/-- **The new packets**: the first windows, then the packets that come later. -/
theorem StageTicked.fresh (T : StageTicked SPRAY message x y z node a flow s i op c ms q last before out) (owner : node.id = a.target)
    (low : a.target.val < x.image.nodes.val.length) : ∀ p ∈ ms.flatMap Begun.burst ++ ms.filterMap Begun.packet,
      (p.id.val % x.image.nodes.val.length = a.target.val ∧ s.next_payload_seq.val ≤ p.id.val / x.image.nodes.val.length ∧
        p.id.val / x.image.nodes.val.length < c.next.val) ∧ Deferred (kindOf p.kind) ∧ p.ecn_marked = false ∧ SendsIn s.generators.val p.flow := by
  intro p inside
  rcases List.mem_append.mp inside with inside | inside
  · obtain ⟨⟨home, count⟩, unmarked, g, sender, _, _, _, flow, _, header, kind', _⟩ := T.begins.windows p inside
    exact ⟨⟨home.trans (congrArg _ owner), count⟩, .inl (by rw [kind']; rfl), unmarked, g, sender, flow.symm⟩
  · obtain ⟨one, two, three, which, unmarked, sender⟩ := T.numbered owner low p inside
    refine ⟨⟨one, two, three⟩, ?_, unmarked, sender⟩
    rcases which with k | k <;> rw [k]
    · exact .inl rfl
    · exact .inr rfl

/-- What the model reads of an event is in its proposal. -/
private def bringsLater (later : List Nat) (q : event.NodeId × event.EventKind × event.PayloadId × U64 × Bool) : Option Nat :=
  match q.2.1 with
  | .PacketArrival => some q.2.2.1.val
  | .PacingTimer => if q.2.2.1.val ∈ later then some q.2.2.1.val else none
  | _ => none

/-- **The shipped tick of a stage is a turn.** `booked` and `apart` say that the timer's packet was made before and waits
    nowhere. `tokens` says that the packet of a queue pair's timer is no new packet. `leaves` says where a message goes. -/
theorem stage_turn (T : StageTicked SPRAY message x y z node a flow s i op c ms q last before out)
    (owner : node.id = a.target) (low : a.target.val < x.image.nodes.val.length)
    (older : Older x a s) (apart : a.payload ∉ s.queue.contents)
    (booked : a.payload.val % x.image.nodes.val.length = a.target.val →
      a.payload.val / x.image.nodes.val.length < s.next_payload_seq.val)
    {e : StoreSpec.Entry image.PacketDescriptor} (stored : packets x a.payload.val = some e)
    (deferred : Deferred (kindOf e.descriptor.kind)) {token : Nat → Prop} {goes : List Recorded → Recorded → Prop}
    (tokens : ∀ t, TimerToken s.generators.val (tickersOf (scores s.tcp_receivers)) t → token t.val ∧ t.val ≠ a.payload.val ∧
      t.val ∉ (ms.filterMap Begun.packet).map (·.id.val))
    (drawn : DrawnAll SPRAY x y (ms.flatMap Begun.burst))
    (leaves : ∀ child rows r, op = some child → r ∈ rows → r.event.kind = .RemoteArrival → r.marked = false →
      r.event.target = child.target → r.event.payload = a.payload → r.event.key.time_ns = child.time_ns →
      (∀ o ∈ rows, o.event.kind = .RemoteArrival ∨ o.event.kind = .PacingTimer → o.event.payload.val = a.payload.val → o = r) →
      goes rows r) :
    Turn SPRAY x y node.state_slot.val a s (c.host s q last) none
      ⟨((rowOf sentBits x node.state_slot.val s).rest.after i c).state, c.port.sent.entries, ms.flatMap Begun.burst,
        (ms.filterMap Begun.packet).map (·.id.val), op.toList ++ ms.flatMap Begun.ops⟩ before out
      (some { i with index := c.index }) token goes := by
  let new := ms.flatMap Begun.burst ++ ms.filterMap Begun.packet
  have ids : new.map (·.id.val) = (ms.flatMap Begun.burst).map (·.id.val) ++ (ms.filterMap Begun.packet).map (·.id.val) := List.map_append
  have entered := T.stored.entered.perm (made_perm ms)
  have born : ∀ p, p ∈ (ms.flatMap Begun.burst).map (·.id.val) ++ (ms.filterMap Begun.packet).map (·.id.val) → p ∈ new.map (·.id.val) :=
    fun p inside => ids ▸ inside
  have numbered := T.fresh owner low
  have foreign : ∀ p ∈ new, p.id.val ≠ a.payload.val := by
    intro p inside eq
    obtain ⟨⟨home, above, _⟩, _⟩ := numbered p inside
    rw [eq] at home above
    exact absurd (booked home) (Nat.not_lt.mpr above)
  -- What the end of the timer's packet left.
  have others : ∀ p, p ≠ a.payload.val → packets z p = packets x p := by
    have := T.packet
    cases message with
    | true => intro p _; rw [show packets z = packets x from this]
    | false => obtain ⟨_, _, kept, _⟩ := drop_leaves this; exact kept
  have kept : ∀ p, p ∉ new.map (·.id.val) → p ≠ a.payload.val → packets y p = packets x p := by
    intro p old other
    rw [entered.kept p fun q inside eq => old (List.mem_map.mpr ⟨q, inside, eq⟩)]
    exact others p other
  have fresh : ∀ p ∈ new, packets x p.id.val = none := fun p inside =>
    (others _ (foreign p inside)).symm.trans (entered.fresh p inside).1
  -- The events.
  obtain ⟨way, _, departs, _⟩ := T.leaves
  obtain ⟨rows, batch, wires, parts⟩ := T.writes
  have count : last.val = s.next_origin_seq.val + (op.toList ++ ms.flatMap Begun.ops).length := by
    have one := (EventProof.batch_result batch).2.1
    have two := congrArg List.length parts
    simp only [List.length_map] at two
    omega
  obtain ⟨brings, each⟩ := T.begins.events (fun t => t.val ∈ (ms.filterMap Begun.packet).map (·.id.val))
    (fun p inside => List.mem_map.mpr ⟨p, inside, rfl⟩) fun t own => (tokens t own).2.2
  obtain ⟨wakes, same'⟩ := T.begins.wakes
  have starts : ∀ o ∈ ms.flatMap Begun.ops, o.target = a.target ∧ ((o.kind = .TxReady ∨ o.kind = .RetransmissionTimeout) ∨
      o.kind = .PacingTimer ∧ o.payload.val ≠ a.payload.val ∧
        (o.payload.val ∈ (ms.filterMap Begun.packet).map (·.id.val) ∨ token o.payload.val)) := by
    intro o inside
    rcases wakes o inside with inside | ⟨target, which⟩
    case inr => exact ⟨target.trans owner, .inl which⟩
    obtain ⟨target, kind', which⟩ := each o inside
    refine ⟨target.trans owner, .inr ⟨kind', ?_⟩⟩
    rcases which with ⟨p, isNew, eq⟩ | own
    · exact ⟨by rw [← eq]; exact foreign p (List.mem_append_right _ isNew), .inl (List.mem_map.mpr ⟨p, isNew, congrArg _ eq⟩)⟩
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
  have ofRest : ∀ r ∈ rest, ∃ o ∈ ms.flatMap Begun.ops, r.event.target = o.target ∧ r.event.kind = o.kind ∧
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
  have carrier : ∀ r ∈ heads ++ rest, r.event.kind = .RemoteArrival ∨ r.event.kind = .PacingTimer → r.event.payload.val = a.payload.val → r ∈ heads := by
    intro r mem sort same'
    rcases List.mem_append.mp mem with mem | mem
    · exact mem
    · obtain ⟨o, inside, _, kind', payload, _⟩ := ofRest r mem
      rcases (starts o inside).2 with (k | k) | ⟨_, other, _⟩
      · rw [kind', k] at sort; simp at sort
      · rw [kind', k] at sort; simp at sort
      · exact absurd (by rw [← payload]; exact same') other
  have alone : ∀ r ∈ heads ++ rest, ∀ r' ∈ heads ++ rest, r.event.kind = .RemoteArrival ∨ r.event.kind = .PacingTimer →
      r'.event.kind = .RemoteArrival ∨ r'.event.kind = .PacingTimer → r.event.payload.val = a.payload.val →
      r'.event.payload.val = a.payload.val → r = r' := by
    intro r mem r' mem' sort sort' one two
    obtain ⟨_, _, eq, _⟩ := ofHeads r (carrier r mem sort one)
    have := carrier r' mem' sort' two
    rw [eq] at this
    exact (List.mem_singleton.mp this).symm
  obtain ⟨o1, o2, o3, o4, o5, o6, o8⟩ := T.row.others
  have flows : c.senders.val.map (·.flow) = s.generators.val.map (·.flow) := by
    have each : ∀ l : List image.FlowGeneratorState, l.map (·.flow) = (l.map fixedOf).map Prod.fst := fun l => by
      rw [List.map_map]; rfl
    rw [each, each, show c.senders.val.map fixedOf = s.generators.val.map fixedOf from T.keeps.fixed]
  have waits : ∀ p ∈ s.queue.contents, packets y p.val = packets x p.val := by
    intro p mem
    refine kept _ (fun isNew => ?_) fun eq => apart (UScalar.eq_of_val_eq eq ▸ mem)
    obtain ⟨q, inside, eq⟩ := List.mem_map.mp isNew
    obtain ⟨⟨home, above, _⟩, _⟩ := numbered q inside
    rw [eq] at home above
    exact absurd (older p mem home) (Nat.not_lt.mpr above)
  refine
    { old := T.host, states := T.row.hosts, index := Prod.ext T.row.slots T.row.form
      other := ⟨o1, o2, o3, o6⟩, tables := ⟨o4, o5⟩
      calm := ⟨o8, T.row.form, T.notes, by rw [T.port]; rfl⟩
      erased := congrArg (fun t => { erase (c.host s q last) with tcp_receivers := t }) (withoutOptions_rescored c.port.boards s.tcp_receivers), flows := flows
      line := by
        have queue := T.queued
        rw [T.port] at queue
        exact queue
      wake := by
        refine T.woke.trans ?_
        have none' : op.toList.any waking = false := by
          cases is : op with
          | none => rfl
          | some o => simp [waking, (goer o is).1]
        dsimp only
        rw [List.any_append, none', Bool.false_or]
      busy := rfl, departed := rfl, records := rfl, options := optionsOf_rescored _ _, bitmaps := rfl
      sends := by
        refine ⟨heads ++ rest, last, batch, wires, count, fun j later => ?_, fun r mem => ?_, fun r mem r' mem' k k' => alone r mem r' mem' (.inr k) (.inr k'), ?_⟩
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
          refine (same' _ fun o k => by rcases k with k | k <;> simp [bringsLater, k]).trans ?_
          refine (List.filterMap_congr fun o inside => ?_).trans brings
          simp only [Function.comp, bringsLater, (each o inside).2.1, bringsOp]
        · rcases List.mem_append.mp mem with mem' | mem'
          · obtain ⟨o, is, _, target, kind', payload, time, plain⟩ := ofHeads r mem'
            obtain ⟨remote, carries, _⟩ := goer o is
            have same' : r.event.payload = a.payload := payload.trans carries
            exact .inr ⟨kind'.trans remote, plain, rfl, congrArg _ same', ⟨e, stored, deferred⟩,
              leaves o _ r is mem (kind'.trans remote) plain target same' time fun o' there _ is' =>
                alone o' there r mem ‹_› (.inl (kind'.trans remote)) is' (congrArg _ same')⟩
          · obtain ⟨o, inside, target, kind', payload, plain⟩ := ofRest r mem'
            obtain ⟨here, wake | ⟨timer, _, which⟩⟩ := starts o inside
            · exact .inl ⟨target.trans here, plain, wake.imp kind'.trans fun k => .inl (kind'.trans k)⟩
            refine .inl ⟨target.trans here, plain, .inr (.inr ⟨kind'.trans timer, ?_⟩)⟩
            rw [payload]
            exact which.imp_right .inr
        · have here : packets y a.payload.val = packets z a.payload.val :=
            entered.kept _ foreign
          have := T.packet
          cases message with
          | true =>
            refine .same (here.trans (congrFun (show packets z = packets x from this) _)) fun _ _ _ => ?_
            obtain ⟨f, _, _, run, eq⟩ := departs
            obtain ⟨_, kind', payload, _⟩ := message_leaves run
            obtain ⟨r, eq', is⟩ := List.map_eq_singleton_iff.mp (headParts.trans (by rw [eq]; rfl))
            simp only [proposed, Prod.mk.injEq] at is
            exact ⟨r, List.mem_append_left _ (eq' ▸ List.mem_singleton_self r), .inl (is.2.1.trans kind'), congrArg _ (is.2.2.1.trans payload)⟩
          | false =>
            obtain ⟨e', at', _, own⟩ := drop_leaves this
            obtain rfl := Option.some.inj (at'.symm.trans stored)
            refine .ended stored deferred (fun e' now => own e' (here ▸ now)) ?_
            rintro ⟨r, mem, sort, same'⟩
            obtain ⟨o, is, _⟩ := ofHeads r (carrier r mem sort same')
            cases (goer o is).2.2
      due := fun o mem is => (List.mem_append.mp mem).elim (fun mem => by
        rw [(goer o (Option.mem_toList.mp mem)).1] at is; cases is) fun mem => T.begins.due o mem is
      names := fun o mem is => (List.mem_append.mp mem).elim (fun mem => by
        rw [(goer o (Option.mem_toList.mp mem)).1] at is; cases is) fun mem => by
        have := T.woken o mem is
        rw [T.port] at this; exact this
      lengths := fun p at' => by
        rw [T.stored.lengths]
        by_cases was : packets z p = none
        · have isNew : p ∈ new.map (·.id.val) := by
            by_contra old
            exact at' ((entered.kept p fun q inside eq => old (List.mem_map.mpr ⟨q, inside, eq⟩)).trans was)
          obtain ⟨q, inside, rfl⟩ := List.mem_map.mp isNew
          rw [saved_absent was, saved_absent (fresh q inside)]
        · exact T.lengths p was
      mine := nofun, inv := T.stored.store, distinct := by unfold Born.ids; rw [← ids]; exact entered.distinct
      absent := fun p mem => by
        obtain ⟨q, inside, rfl⟩ := List.mem_map.mp (born p mem)
        exact ⟨fresh q inside, foreign q inside⟩
      enters := fun p mem => by
        obtain ⟨q, inside, rfl⟩ := List.mem_map.mp (born p mem)
        obtain ⟨_, deferred, plain, g, sender, eq⟩ := numbered q inside
        have sole : ∀ q' ∈ new, q'.id.val = q.id.val → q' = q := fun q' inside' same' => by
          have := (entered.fresh q' inside').2
          rw [same', (entered.fresh q inside).2] at this
          simp only [Option.some.injEq, StoreSpec.Entry.mk.injEq] at this
          exact this.1.symm
        refine ⟨q, _, (entered.fresh q inside).2, List.any_eq_true.mpr ⟨g, sender, by simp [eq]⟩, deferred, fun joins => ?_, fun later => ?_, plain⟩
        · obtain ⟨q', inside', same'⟩ := List.mem_map.mp joins
          obtain rfl := sole q' (List.mem_append_left _ inside') same'
          obtain ⟨_, _, _, _, _, _, _, _, _, header, kind', _⟩ := T.begins.windows q' inside'
          rw [kind']; rfl
        · obtain ⟨q', inside', same'⟩ := List.mem_map.mp later
          obtain rfl := sole q' (List.mem_append_right _ inside') same'
          exact (T.numbered owner low q' inside').2.2.2.1
      kept := fun p old other => kept p (fun inside => old (by unfold Born.ids; rw [← ids]; exact inside)) other
      grows := T.begins.minted.1
      numbered := fun p mem => by
        obtain ⟨q, inside, rfl⟩ := List.mem_map.mp (born p mem)
        exact (numbered q inside).1
      paths := drawn.preserves T.stored.store fun p mem => by
        obtain ⟨q, is, rfl⟩ := List.mem_map.mp mem
        exact .inl (fresh q (List.mem_append_left _ is))
      noted := drawn.noted
      chosen := fun p mem => ?chosen
      booked := T.row.books
      drives := drawn.drives (List.nodup_append.mp (ids ▸ entered.distinct)).1 (fun q is => .inr (by
        obtain ⟨_, _, _, _, _, _, _, _, _, header, kind', _⟩ := T.begins.windows q is
        rw [kind']; rfl)) nofun
      fresh := fun d is => ⟨_, (entered.fresh d (List.mem_append_left _ is)).2⟩ }
  case chosen =>
    obtain ⟨q, inside, rfl⟩ := List.mem_map.mp mem
    exact drawn.chosen o2 inside (entered.fresh q (List.mem_append_left _ inside)).2

/-- The turn keeps what the run says of the senders and the stages. -/
theorem StageTicked.renewed (T : StageTicked SPRAY message x y z node a flow s i op c ms q last before out) {b : Born}
    (state : b.state = ((rowOf sentBits x node.state_slot.val s).rest.after i c).state) :
    Renewed (rowOf sentBits x node.state_slot.val s).rest
      (tickPlan (hostOf sentBits x node.state_slot.val s) a none b (some { i with index := c.index })).rest := by
  have index : (rowOf sentBits x node.state_slot.val s).rest.index = some i := T.slot
  have boards : scores (rescored c.port.boards (withoutOptions s.tcp_receivers)) = c.port.boards := by
    rw [← withoutOptions_rescored, scores_withoutOptions]; exact (congrArg (·.boards) T.port).symm
  refine
    { rests := ?_, counted := ?_, fixed := ?_, records := ?_, planned := ?_, unreleased := ?_, table := ?table, indexed := ?indexed, received := ?_, replies := ?_, issued := fun _ => ?_, attended := ?card
      boarded := fun old => by
        change Boarded s.generators.val (scores (withoutOptions s.tcp_receivers)) at old
        rw [scores_withoutOptions] at old
        simp only [tickPlan, state, Kept.after]
        change Boarded c.senders.val (scores (rescored c.port.boards (withoutOptions s.tcp_receivers)))
        rw [← withoutOptions_rescored, scores_withoutOptions]
        exact T.agreed
      sacks := by
        simp only [tickPlan, state, Kept.after]
        exact scores_rescored_isSome c.port.boards (withoutOptions s.tcp_receivers)
      tickers := by
        simp only [tickPlan, state, Kept.after]
        change tickersOf (scores (rescored c.port.boards (withoutOptions s.tcp_receivers))) = tickersOf (scores (withoutOptions s.tcp_receivers))
        rw [boards, scores_withoutOptions]
        exact T.keeps.tickers }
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
    simp only [tickPlan, state]
    exact now
  case card => exact .still (by simp only [tickPlan, state]; exact T.keeps.stands) (by simp only [tickPlan, state]; rfl) (by simp only [tickPlan, state]; exact fun _ => id)
  all_goals simp only [tickPlan, state]
  · exact T.keeps.rests
  · exact fun all g mem => (T.keeps.counted all g mem).of_record (T.recovery.record _)
  · exact T.keeps.fixed
  · exact T.recovery.records
  · exact T.keeps.planned
  · intro old
    change Unreleased (scores (withoutOptions s.tcp_receivers)) _ _ at old
    rw [scores_withoutOptions] at old
    change Unreleased (scores (rescored c.port.boards (withoutOptions s.tcp_receivers))) _ _
    rw [boards]; exact T.keeps.unreleased old
  · exact id
  · simp only [Kept.after, receiversOf, tcpRows_rescored]
  · exact T.issued

end

end DispatchProof.HostArm
