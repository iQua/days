import Proof.Dispatch.StageLanding
import Proof.Dispatch.StageFits

/-! # The stages that an event starts

Every event that counts something for a stage ends with the shipped `activate_causes`. `stages_started`
says what this call does, from any state and after any earlier events, and `Ensues` is the step of the
protocol. The arrivals and the ticks that complete a stage use both. -/

namespace DispatchProof.HostArm

open Aeneas Aeneas.Std Result RustTime DaysExecutor DispatchSpec EventProof FelProof.Live
open Model Completion SwitchArm
open TcpTimeout (sends)

attribute [local simp] core.result.Result.Insts.CoreOpsTry.branch
  core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual

variable {sentBits : SentBits}

/-- **The releases after the counters.** Without a cause no stage has moved, and none starts. -/
def Ensues (net : image.SimulationImage) (node : event.NodeId) (now : U64)
    (b : Board) (ms : List Begun) (c : Board) : Prop :=
  b.causes.causes.val = [] ∧ ms = [] ∧ c = b ∨ b.causes.causes.val ≠ [] ∧ Openings net node now b ms c

theorem Ensues.once {net : image.SimulationImage} {node : event.NodeId} {now : U64} {b c c' : Board}
    {ms ms' : List Begun} (one : Ensues net node now b ms c) (two : Ensues net node now b ms' c') :
    c' = c ∧ ms' = ms := by
  rcases one with ⟨_, rfl, rfl⟩ | ⟨some', one⟩ <;> rcases two with ⟨none', rfl, rfl⟩ | ⟨some2, two⟩
  · exact ⟨rfl, rfl⟩
  · exact absurd ‹_› some2
  · exact absurd none' some'
  · exact one.once two

theorem Ensues.recovery {net : image.SimulationImage} {node : event.NodeId} {now : U64} {b c : Board} {ms : List Begun}
    (one : Ensues net node now b ms c) : SameRecovery b.pairs c.pairs := by
  rcases one with ⟨_, _, rfl⟩ | ⟨_, opens⟩
  · exact .refl _
  · exact opens.recovery

theorem SameRecovery.armed {sel sel'} (h : SameRecovery sel sel') (gs : List image.FlowGeneratorState) :
    armedIn sel' gs = armedIn sel gs := by
  unfold armedIn
  have same : ∀ g, armedOf sel' g = armedOf sel g := by
    intro g
    unfold armedOf; rw [h.record]
  simp only [same]

theorem Ensues.queued {net : image.SimulationImage} {node : event.NodeId} {now : U64} {b c : Board} {ms : List Begun}
    (one : Ensues net node now b ms c) : c.port.queue = line now b.port.queue (ms.flatMap Begun.burst) ∧ c.port.busy = b.port.busy := by
  rcases one with ⟨_, rfl, rfl⟩ | ⟨_, opens⟩
  · exact ⟨rfl, rfl⟩
  · exact opens.queued

/-- Each wake of the starts is for a packet of the queue. -/
theorem Ensues.woken {net : image.SimulationImage} {node : event.NodeId} {now : U64} {b c : Board} {ms : List Begun}
    (one : Ensues net node now b ms c) (even : b.port.queue.1.length = b.port.queue.2.length) {l : List image.FlowGeneratorState}
    {seq last : U64} {T : List (event.FlowId × event.PayloadId)} (begins : AllBegin T net node now l seq ms last) :
    ∀ o ∈ ms.flatMap Begun.ops, o.kind = .TxReady → o.payload.val ∈ c.port.queue.1 := by
  rcases one with ⟨_, rfl, rfl⟩ | ⟨_, opens⟩
  · intro o mem; cases mem
  · exact opens.woken even begins

/-- **The stages that start in one event**, for the packets that they make. -/
theorem Ensues.begets {net : image.SimulationImage} {node : event.NodeId} {now : U64} {sel} {b c : Board} {ms : List Begun}
    (all : Ensues net node now b ms c) (sound : Sound b) (low : node.val < net.nodes.val.length)
    (counted : ∀ g ∈ b.senders.val, Counted sel g) (unreleased : Unreleased b.port.boards b.senders.val b.stages.val)
    (agrees : b.Agrees) :
    ∀ p ∈ ms.filterMap Begun.packet, Begets b.senders.val b.stages.val p.kind p.flow := by
  rcases all with ⟨_, rfl, _⟩ | ⟨_, all⟩
  · simp
  · exact all.begets sound low counted unreleased agrees

/-- A sender that has begun does not start again. For a sender with BBR the tables do not say this. -/
theorem Openings.stays {net : image.SimulationImage} {node : event.NodeId} {now : U64} {sel} {b c : Board} {ms : List Begun}
    (all : Openings net node now b ms c) (sound : Sound b) (low : node.val < net.nodes.val.length)
    (counted : ∀ g ∈ b.senders.val, Counted sel g) (unreleased : Unreleased b.port.boards b.senders.val b.stages.val) (agrees : b.Agrees) {i : Nat}
    {g : image.FlowGeneratorState} {t : image.TcpGenerator} (at' : b.senders.val[i]? = some g) (kind : g.kind = .Tcp t)
    (begun : t.next_sequence.val ≠ 0) (free : ¬ WithBbr b.port.boards g.flow) : c.senders.val[i]? = some g := by
  induction all with
  | done _ => exact at'
  | @more b b' b'' m ms one _ ih =>
    obtain ⟨K, sound1, _⟩ := one.kept sound low counted unreleased agrees
    refine ih sound1 (K.counted counted) (K.unreleased unreleased) (one.agreed sound counted unreleased agrees) ?_ (by unfold WithBbr; rw [K.tickers]; exact free)
    obtain ⟨position, place, stage, waiting, g1, cause, ready, there, wait, refresh, take, first, at2, stages, start, senders, _⟩ := one
    have flow : g1.flow = cause.flow := by
      have := first_position_of first
      rw [refresh_table refresh] at this
      exact sound.finds rfl this at2
    have here : place.val = position.val := sound.sole at2 wait (flow.trans ((cause_taken sound.keyed take).1 _ rfl))
    have off : stage.activated = false := by
      obtain ⟨_, o, eq, full⟩ := ready_full ready
      rw [there] at eq
      obtain rfl : some stage = o := eq
      exact (releasable full).1
    rw [senders, alloc.vec.Vec.set_val_eq, List.getElem?_set_ne, at']
    intro eq
    rw [eq] at at2
    obtain rfl := Option.some.inj (at2.symm.trans at')
    exact begun (((unreleased _ _ _ _ (here ▸ eq ▸ at') there off kind).1 free).2 t kind)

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

/-- **What the starts at the end of an event did**, from the state `x` with the host `s`, and after the events
    `before`. `c` is the host after them, `ms` are the starts, and `q` is the new queue. -/
structure StageStarts (SPRAY : Bool) (x y : Rust) (node : image.NodeDescriptor) (a : Raw) (s : image.HostState) (i : stage_index.HostStageSlot)
    (causes : scalar.PendingCauses) (c : Board) (ms : List Begun)
    (q : alloc.collections.vec_deque.VecDeque event.PayloadId alloc.alloc.Global) (last : U64) (before out : Children) : Prop where
  follows : Ensues x.image node.id a.key.time_ns (boardOf x s i causes) ms c
  keeps : Keeps' s.roce_selective (boardOf x s i causes) c
  begins : AllBegin (tickersOf (scores s.tcp_receivers)) x.image node.id a.key.time_ns s.generators.val s.next_payload_seq ms c.next
  begets : ∀ p ∈ ms.filterMap Begun.packet, Begets s.generators.val s.stages.val p.kind p.flow
  timers : (armedIn s.roce_selective c.senders.val).Perm (armedIn s.roce_selective s.generators.val ++ ms.flatMap Begun.armed)
  stays : ∀ {p : Nat} {g : image.FlowGeneratorState} {t}, s.generators.val[p]? = some g → g.kind = .Tcp t →
    t.next_sequence.val ≠ 0 → ¬ WithBbr (scores s.tcp_receivers) g.flow → c.senders.val[p]? = some g
  /-- With spraying each segment gets its path. -/
  row : Rewritten x y node.state_slot.val (c.host s q last) { i with index := c.index } (drawing SPRAY (ms.flatMap Begun.burst))
    (ms.flatMap Begun.burst)
  port : c.port = TcpBurst.portOf (sends s) y (c.host s q last)
  holds : Holds' x y a (ms.flatMap Begun.made)
  writes : Writes a s.next_origin_seq last before out (ms.flatMap Begun.ops)
  notes : TcpBurst.Notes s.generators.val x.tcp_sent_segments y.tcp_sent_segments (ms.flatMap Begun.burst)
  issued : (boardOf x s i causes).Ids x.image.nodes.val.length → c.Ids x.image.nodes.val.length
  /-- The senders still agree with their scoreboards. -/
  agreed : Boarded c.senders.val (scores (c.host s q last).tcp_receivers)

/-- **The end of an event that has counted for its stages**, on the shipped code. -/
theorem stages_started {SPRAY : Bool} {x y : Rust} {node : image.NodeDescriptor} {a : Raw} {causes : scalar.PendingCauses}
    {before out : Children} {s : image.HostState} {i : stage_index.HostStageSlot} (supplied : Supplied x node.id s i causes)
    (owner : node.id = a.target)
    (host : (states x.hosts)[node.state_slot.val]? = some s) (index : (indices x.hosts)[node.state_slot.val]? = some i)
    (rest : StageReleases SPRAY x y node a causes before out) :
    ∃ c ms q last, StageStarts SPRAY x y node a s i causes c ms q last before out := by
  rcases rest with ⟨none', rfl, rfl⟩ | ⟨some', ordinal, z, work, act, traced, rfl⟩
  · exact ⟨boardOf _ s i causes, [], s.queue, s.next_origin_seq,
      { follows := .inl ⟨none', rfl, rfl⟩, keeps := .refl _, begins := .nil, begets := by simp, timers := by simp [boardOf], stays := fun at' _ _ _ => at'
        row := by rw [List.flatMap_nil, drawing_nil, Board.host_same rfl]; exact .refl host index
        port := by rw [Board.host_same rfl]; rfl, holds := ⟨supplied.store, by simp, fun _ _ => rfl, by simp, rfl⟩
        writes := ⟨[], .nil _ _, by simp [emits], rfl⟩, notes := .refl _ _ _, issued := id
        agreed := by rw [Board.host_same rfl]; exact supplied.agrees }⟩
  · obtain ⟨c, ms, q, last, opens, _, R, port, H, W, N⟩ :=
      launched (work := workFrom node a causes before) supplied owner host index act
    obtain ⟨K, _, begins, timers⟩ := opens.kept supplied.sound supplied.low supplied.counted supplied.unreleased supplied.agrees
    obtain ⟨host2, slot2⟩ := R.here host index
    obtain ⟨R', same'⟩ := (traced (R.whole supplied.whole)).rewritten host2 slot2
    have eq : packets y = packets z := by rw [packets, packets, same'.1]
    refine ⟨c, ms, q, last,
      { follows := .inr ⟨some', opens⟩, keeps := K, begins, timers, begets := opens.begets supplied.sound supplied.low supplied.counted supplied.unreleased supplied.agrees
        row := by have := R.trans R'; rwa [List.append_nil, List.append_nil] at this
        port := port.trans (same'.port rfl rfl rfl rfl rfl).symm
        stays := fun at' kind begun free => opens.stays supplied.sound supplied.low supplied.counted supplied.unreleased supplied.agrees at' kind begun free
        holds := ⟨by rw [same'.1]; exact H.store, fun p mem => by rw [eq]; exact H.fresh p mem,
          fun id other => by rw [eq]; exact H.kept id other, H.distinct, by rw [same'.1]; exact H.lengths⟩
        writes := W, notes := by rw [same'.2]; exact N
        issued := opens.issued supplied.sound supplied.low supplied.counted supplied.unreleased supplied.agrees
        agreed := by
          have shows : c.port.boards = scores (c.host s q last).tcp_receivers := congrArg TcpBurst.Port.boards port
          rw [← shows]; exact opens.agreed supplied.sound supplied.low supplied.counted supplied.unreleased supplied.agrees }⟩

/-! ## Stages after the answer of a sender or a receiver -/

/-- The sending side of the host after the plan `first`. -/
def portAfter (input : RoleState (family (Role Kept)) .host) (first : Plan Kept) : TcpBurst.Port where
  queue := (first.join.queue, first.waiting)
  busy := input.committedService
  wake := first.wake
  sourced := first.rest.state.sourced_packets
  sent := ⟨first.rest.segments⟩
  boards := scores first.rest.state.tcp_receivers

/-- **The tables of the host after the plan `first`**, with the causes `causes`. `slot` is the place of the host. -/
def boardAfter (input : RoleState (family (Role Kept)) .host) (first : Plan Kept) (slot : stage_index.HostStageSlot)
    (causes : scalar.PendingCauses := noCauses) : Board :=
  ⟨first.rest.state.generators, first.rest.state.stages, first.rest.state.next_payload_seq, slot.index, causes, portAfter input first, first.rest.state.roce_selective⟩

/-- **The plan `first` with the starts `ms` after it**, which lead to the host `c`. The first windows of the TCP senders
    join the queue at once. The other new packets come later, with their timers. -/
def withStarts (first : Plan Kept) (slot : stage_index.HostStageSlot) (c : Board) (ms : List Begun) : Plan Kept :=
  { rest := first.rest.after slot c, wake := c.port.wake, waiting := c.port.queue.2
    join := { first.join with
      fresh := first.join.fresh ++ (ms.flatMap Begun.burst).map (·.id.val)
      later := (ms.filterMap Begun.packet).map (·.id.val), queue := c.port.queue.1 }
    ops := first.ops ++ ms.flatMap Begun.ops, ends := first.ends }

/-! ## What the run says of the host after both -/

/-- **A call that writes one sender** keeps what the run says of the host. -/
theorem Keeps'.sender {sel} {b : Board} {position : Usize} {g g' : image.FlowGeneratorState}
    (at' : b.senders.val[position.val]? = some g) (fixed : fixedOf g' = fixedOf g) (idle : Idle g → Idle g')
    (counted : Counted sel g → Counted sel g') (waits : ∀ t, g.kind = .Tcp t → AtRest b.port.boards g → AtRest b.port.boards g')
    (stands : standing g' = standing g) :
    Keeps' sel b { b with senders := b.senders.set position g' } := by
  obtain ⟨inside, here⟩ := List.getElem?_eq_some_iff.mp at'
  have list : (b.senders.set position g').val = b.senders.val.set position.val g' := by simp
  have same' : (b.senders.set position g').val.map fixedOf = b.senders.val.map fixedOf := by
    rw [list, List.map_set, fixed, ← here]
    have := List.set_getElem_self («as» := b.senders.val.map fixedOf) (i := position.val) (by simpa using inside)
    simpa using this
  refine ⟨fun i g0 there done => ?_, fun all g0 mem => ?_, same', rfl, rfl, fun old => ?_, rfl, fun joins old => ?_, rfl,
    by rw [list]; exact set_view at' _ stands⟩
  · dsimp only
    rw [list]
    by_cases eq : position.val = i
    · subst eq
      obtain rfl := Option.some.inj (at'.symm.trans there)
      exact ⟨g', List.getElem?_set_self inside, congrArg Prod.fst fixed, idle done⟩
    · exact ⟨g0, by rw [List.getElem?_set_ne eq]; exact there, rfl, done⟩
  · dsimp only at mem
    rw [list] at mem
    rcases List.mem_or_eq_of_mem_set mem with old | rfl
    · exact all g0 old
    · exact counted (all g (List.mem_of_getElem? at'))
  · refine old.waits same' fun i g0 g1 there now tcp unsent => ?_
    rw [list] at now
    by_cases eq : position.val = i
    · subst eq
      obtain rfl := Option.some.inj (at'.symm.trans there)
      rw [List.getElem?_set_self inside] at now
      obtain rfl := Option.some.inj now
      obtain ⟨t, is⟩ := tcp
      exact waits t is unsent
    · rw [List.getElem?_set_ne eq] at now
      obtain rfl := Option.some.inj (there.symm.trans now)
      exact unsent
  · have : (b.senders.set position g').val.length = b.senders.val.length := by rw [list, List.length_set]
    dsimp only
    rw [this]; exact old

/-- **Bytes that the stages of the host count** keep what the run says of the host. -/
theorem inbound_keeps {sel} {b : Board} {stages : stage_index.ProbedTable (Option image.CollectiveStage)} {index : stage_index.HostStageIndex}
    {causes : scalar.PendingCauses} {flow : event.FlowId} {progress : scalar.InboundProgress} {node : event.NodeId} {gens}
    (run : scalar.record_inbound_progress (lentSenders b.senders) (lentStages b.stages) b.index flow progress node b.causes =
      ok (.Ok (), gens, stages, index, causes)) :
    gens = lentSenders b.senders ∧ (Keyed b.causes → Keyed causes) ∧
      Keeps' sel b { b with stages := keptStages stages, index := index, causes := causes } := by
  obtain ⟨rfl, moved, table, keys⟩ := noted (fixed := plannedOf) (fun _ _ => rfl) run
  exact ⟨rfl, keys,
    { rests := fun _ g at' idle => ⟨g, at', rfl, idle⟩
      counted := id
      fixed := rfl
      planned := moved.same
      tickers := rfl
      unreleased := fun old j g t k at' stage off is => by
        obtain ⟨t0, was, eq⟩ := moved.live j t stage
        exact old j g t0 k at' was (eq.trans off) is
      table := table
      indexed := fun _ => counted_indexed run
      heard := counted_heard run
      stands := rfl }⟩

/-- **The facts of the run, from those of the tables.** The call writes no receiver. -/
theorem Keeps'.renewed {x : Rust} {ledger ledger' : Ledger} {slot : Nat} {s s' : image.HostState} {i : stage_index.HostStageSlot} {c : Board}
    {marks : List stage_index.HostStageSlot}
    (K : Keeps' s.roce_selective (boardOf x s i noCauses) c) (boards : tickersOf c.port.boards = tickersOf (scores s'.tcp_receivers))
    (index : (indices x.hosts)[slot]? = some i) (mark : marks[slot]? = some { i with index := c.index })
    (senders : s'.generators = c.senders) (stages : s'.stages = c.stages) (sel : SameRecovery s.roce_selective s'.roce_selective)
    (receivers : receiversOf s' = receiversOf s)
    (sacks : (scores s'.tcp_receivers).isSome = (scores s.tcp_receivers).isSome)
    (port : waitingOf s'.pfc = waitingOf s.pfc ∧ ∀ n, turnsOf n s'.pfc = turnsOf n s.pfc := by exact ⟨rfl, fun _ => rfl⟩)
    (ids : (boardOf x s i noCauses).Ids x.image.nodes.val.length → ∀ g ∈ s'.generators.val, IdsIssued x.image.nodes.val.length s'.next_payload_seq.val g)
    (agreed : Boarded s.generators.val (scores s.tcp_receivers) → Boarded s'.generators.val (scores s'.tcp_receivers)) :
    Renewed (row sentBits (indices x.hosts) ledger x.image slot s).rest (row sentBits marks ledger' x.image slot s').rest where
  rests := by
    intro j g there idle
    obtain ⟨g', at', facts⟩ := K.rests j g there idle
    exact ⟨g', (congrArg (·.val[j]?) senders).trans at', facts⟩
  counted all := by
    change ∀ g ∈ s'.generators.val, Counted s'.roce_selective g
    rw [senders]; exact fun g mem => (K.counted all g mem).of_record (sel.record _)
  fixed := (congrArg (·.val.map fixedOf) senders).trans K.fixed
  records := sel.records
  planned := (congrArg (HostArm.planned ·.val) stages).trans K.planned
  unreleased old := by
    simp only [row, erase, scores_withoutOptions] at old ⊢
    change Unreleased (scores s'.tcp_receivers) s'.generators.val s'.stages.val
    rw [senders, stages]; exact (K.unreleased old).tickers boards.symm
  sacks := by simpa only [row, erase, scores_withoutOptions] using sacks
  tickers := by
    simp only [row, erase, scores_withoutOptions]
    exact boards.symm.trans K.tickers
  table := by
    simp only [othersOf, row, mark, index, Option.map_some]
    exact congrArg some K.table
  indexed := by
    refine ⟨fun _ joins old v is => ?_, by
      simp only [othersOf, row, mark, index, Option.map_some]
      exact congrArg some K.heard⟩
    have now : some c.index.stage_views = some v := by rw [← is]; simp only [othersOf, row, mark, Option.map_some]
    obtain rfl := Option.some.inj now
    have := K.indexed joins (old i.index.stage_views (by simp only [othersOf, row, index, Option.map_some]))
    change Viewed joins s'.generators.val.length s'.stages.val _
    rw [senders, stages]; exact this
  received := fun all => by
    change ∀ r ∈ (receiversOf (erase s')).roce, _
    rw [receivers_erased, receivers, ← receivers_erased s]; exact all
  replies := by
    change (receiversOf (erase s')).fixed = (receiversOf (erase s)).fixed
    rw [receivers_erased, receivers_erased, receivers]
  issued _ := ids
  boarded := by simpa only [row, erase, scores_withoutOptions] using agreed
  attended := .still ((congrArg (·.val.map standing) senders).trans K.stands)
    ((waiting_unrecorded _).trans (port.1.trans (waiting_unrecorded _).symm))
    fun n round => (turns_unrecorded n _).trans ((port.2 n).trans ((turns_unrecorded n _).symm.trans round))

/-- The starts keep the table of segments within the flows of the run. -/
theorem _root_.DispatchProof.TcpLedger.Logs.notes {s : image.HostState} {l l' : TcpLedger.Table} {ps : List image.PacketDescriptor}
    (logs : TcpLedger.Logs s l l' ps) (sorted : TcpLedger.Ordered l.entries) (within : ∀ (i : Nat) (g : image.FlowGeneratorState) (t : image.TcpGenerator),
      s.generators.val[i]? = some g → g.kind = .Tcp t → TcpLedger.Within g.flow t.total_bytes l)
    (sole : ∀ {i j : Nat} {g g'}, s.generators.val[i]? = some g → s.generators.val[j]? = some g' → g.flow = g'.flow → i = j)
    (adds : TcpLedger.Adds l l' ps) :
    TcpBurst.Notes s.generators.val l l' ps := by
  rcases logs within with ⟨rfl, _⟩ | ⟨i, g, t, here, kind, aside, order, inside, _⟩
  · exact .refl _ _ _
  · refine ⟨fun _ => order, fun old g1 mem t1 kind1 => ?_, fun keep off => aside keep (off g (List.mem_of_getElem? here) t kind), adds⟩
    obtain ⟨j, there⟩ := List.mem_iff_getElem?.mp mem
    by_cases same' : g1.flow = g.flow
    · obtain rfl := sole there here same'
      obtain rfl := Option.some.inj (there.symm.trans here)
      cases kind.symm.trans kind1
      exact inside
    · intro e mem' eq q is
      have was : e ∈ l.entries.filter fun e => decide (e.1 ≠ g.flow) := by
        rw [← aside (fun f => decide (f ≠ g.flow)) (by simp)]
        exact List.mem_filter.mpr ⟨mem', by simpa [eq] using same'⟩
      exact old g1 mem t1 kind1 e (List.mem_filter.mp was).1 eq q is

end DispatchProof.HostArm
