import Proof.Dispatch.StageAnswer
import Proof.Dispatch.StageDone
import Proof.Dispatch.Reaction

/-! # The end of a queue pair, for the stages that wait for it

The feedback that acknowledges the last byte of a pair ends the stage of its flow. The stages
of the same host that wait for this flow count it, and those that have all their inputs start.
`PairEnds` is this step on the tables of the host. `pair_ended` proves that the shipped
`complete_pair` takes it, and `stages_started` what `activate_causes` does then. The step is the same for each transport. -/

namespace DispatchProof.HostArm

open Aeneas Aeneas.Std Result RustTime DaysExecutor DispatchSpec EventProof FelProof.Live
open Model Completion SwitchArm Sizes

attribute [local simp] core.result.Result.Insts.CoreOpsTry.branch
  core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual

/-- **What the end of a pair does to the tables.** `ack` is the last feedback, `number` its
    acknowledgment, `origin` the time at which the acknowledged packet was sent, and `bytes` its size.
    A flow without a stage changes nothing. -/
def PairEnds (net : image.SimulationImage) (ack : image.PacketDescriptor) (number origin bytes : U64) (b c : Board) : Prop :=
  ∃ position, stage_index.HostStageIndex.first_generator b.index ack.flow = ok (position, b.index) ∧
    match position.bind fun p => b.stages.val[p.val]?.join with
    | none => c = b
    | some _ => ∃ delay stages index causes, scalar.unloaded_round_trip_ns net ack.flow bytes ack.size_bytes = ok (.Ok delay) ∧
        scalar.complete_local_successors (lentSenders b.senders) (lentStages b.stages) b.index ack.flow
          ⟨number, origin, delay⟩ b.causes = ok (lentSenders b.senders, stages, index, causes) ∧
        c = { b with stages := keptStages stages, index := index, causes := causes }

theorem PairEnds.once {net : image.SimulationImage} {ack : image.PacketDescriptor} {number origin bytes : U64} {b c c' : Board}
    (one : PairEnds net ack number origin bytes b c) (two : PairEnds net ack number origin bytes b c') : c' = c := by
  obtain ⟨p, first, one⟩ := one
  obtain ⟨p', first', two⟩ := two
  obtain rfl := (Prod.mk.inj (same (first.symm.trans first'))).1
  split at one <;> rename_i eq <;> rw [eq] at two <;> dsimp only at two
  · rw [one, two]
  · obtain ⟨delay, stages, index, causes, way, counts, rfl⟩ := one
    obtain ⟨delay', stages', index', causes', way', counts', rfl⟩ := two
    have eq := same (way.symm.trans way')
    cases eq
    have eq := same (counts.symm.trans counts')
    cases eq
    rfl

/-- The step does not read the sending side of the host. -/
theorem PairEnds.port {net : image.SimulationImage} {ack : image.PacketDescriptor} {number origin bytes : U64} {b c : Board}
    (one : PairEnds net ack number origin bytes b c) (p : TcpBurst.Port) :
    PairEnds net ack number origin bytes { b with port := p } { c with port := p } := by
  obtain ⟨position, first, one⟩ := one
  refine ⟨position, first, ?_⟩
  split at one <;> rename_i eq <;> dsimp only <;> rw [eq]
  · rw [one]
  · obtain ⟨delay, stages, index, causes, way, counts, rfl⟩ := one
    exact ⟨delay, stages, index, causes, way, counts, rfl⟩

/-- The step writes no sender and makes no packet. -/
theorem PairEnds.senders {net : image.SimulationImage} {ack : image.PacketDescriptor} {number origin bytes : U64} {b c : Board}
    (one : PairEnds net ack number origin bytes b c) : c.senders = b.senders ∧ c.next = b.next := by
  obtain ⟨position, first, one⟩ := one
  split at one
  · rw [one]; exact ⟨rfl, rfl⟩
  · obtain ⟨delay, stages, index, causes, way, counts, rfl⟩ := one
    exact ⟨rfl, rfl⟩

/-- **The step after the reaction of a pair**: if the pair has `ended`, the stages that wait for
    it count it, and those that are ready start. -/
def PairFollows (net : image.SimulationImage) (node : event.NodeId) (now : U64)
    (ended : Option (U64 × U64 × U64)) (ack : image.PacketDescriptor)
    (b : Board) (ms : List Begun) (c : Board) : Prop :=
  match ended with
  | none => ms = [] ∧ c = b
  | some (number, origin, bytes) => ∃ b1, PairEnds net ack number origin bytes b b1 ∧ Ensues net node now b1 ms c

theorem PairFollows.once {net : image.SimulationImage} {node : event.NodeId} {now : U64} {ended : Option (U64 × U64 × U64)}
    {ack : image.PacketDescriptor} {b c c' : Board} {ms ms' : List Begun}
    (one : PairFollows net node now ended ack b ms c)
    (two : PairFollows net node now ended ack b ms' c') : c' = c ∧ ms' = ms := by
  cases ended with
  | none => obtain ⟨rfl, rfl⟩ := one; obtain ⟨rfl, rfl⟩ := two; exact ⟨rfl, rfl⟩
  | some t =>
    obtain ⟨b1, ends, follows⟩ := one
    obtain ⟨b2, ends', follows'⟩ := two
    obtain rfl := ends.once ends'
    exact follows.once follows'

/-- A finished predecessor keeps what the run says of the host. -/
theorem counted_keeps {sel : Option roce_selective.HostSelectiveRoceState} {b : Board}
    {stages : stage_index.ProbedTable (Option image.CollectiveStage)} {index : stage_index.HostStageIndex} {causes : scalar.PendingCauses}
    {flow : event.FlowId} {signal : scalar.CompletionSignal} {gens}
    (run : scalar.complete_local_successors (lentSenders b.senders) (lentStages b.stages) b.index flow signal b.causes =
      ok (gens, stages, index, causes)) :
    gens = lentSenders b.senders ∧ (Keyed b.causes → Keyed causes) ∧
      Keeps' sel b { b with stages := keptStages stages, index := index, causes := causes } := by
  obtain ⟨rfl, C, table, keys⟩ := locally_completed (fixed := plannedOf) (fun _ _ => rfl) run
  exact ⟨rfl, keys, fun _ g at' idle => ⟨g, at', rfl, idle⟩, id, rfl, C.same, rfl, fun old j g r t there stage off tcp => by
    obtain ⟨r0, was, live⟩ := C.live j r stage
    exact old j g r0 t there was (live.trans off) tcp, table, fun _ old => (completed_indexed run old).1, completed_heard run, rfl⟩

/-- **The shipped `complete_pair`** takes the step `PairEnds`. -/
theorem pair_ended {x y : Rust} {node : image.NodeDescriptor} {ack : image.PacketDescriptor} {number origin bytes : U64}
    {causes causes' : scalar.PendingCauses} (whole : x.local_node = none)
    (run : scalar.host.TransitionState.complete_pair x node ack number origin bytes causes = ok (.Ok (), y, causes')) :
    ∃ s i b, (states x.hosts)[node.state_slot.val]? = some s ∧ (indices x.hosts)[node.state_slot.val]? = some i ∧
      PairEnds x.image ack number origin bytes (boardOf x s i causes) b ∧ causes' = b.causes ∧
      (Keyed causes → Keyed causes') ∧ Keeps' s.roce_selective (boardOf x s i causes) b ∧
      b.senders = s.generators ∧ b.next = s.next_payload_seq ∧
      Rewritten x y node.state_slot.val { s with stages := b.stages } { i with index := b.index } ∧ ∃ hs, y = { x with hosts := hs } := by
  unfold scalar.host.TransitionState.complete_pair at run
  obtain ⟨⟨r, back⟩, lend, run1⟩ := bound run
  clear run
  cases r with
  | Err e => simp at run1
  | Ok p =>
  obtain ⟨v, index⟩ := p
  obtain ⟨s, i, host, slot, rfl, gens, vstages, _, payload, seq, put⟩ := stages_lent whole lend
  simp only [uncurry] at run1
  obtain ⟨⟨o, index1⟩, first, run2⟩ := bound run1
  clear run1
  obtain rfl : index1 = i.index := by
    unfold stage_index.HostStageIndex.first_generator at first
    obtain ⟨_, _, first⟩ := bound first
    obtain ⟨_, note, first⟩ := bound first
    cases same note; cases same first; rfl
  -- The host is written back unchanged if the flow has no stage.
  have plain : ∃ hs, back (.Ok (v, i.index)) = { x with hosts := hs } ∧
      Rewritten x (back (.Ok (v, i.index))) node.state_slot.val s i := by
    obtain ⟨hs, eq, own, slots, form⟩ := put v.generators v.stages v.next_payload_seq v.next_origin_seq i.index
    have eq' : back (.Ok (v, i.index)) = { x with hosts := hs } := eq
    refine ⟨hs, eq', ?_⟩
    rw [eq']
    rw [gens, vstages, payload, seq] at own
    exact ⟨own, slots, form, ⟨rfl, rfl⟩, .silent rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  cases o with
  | none =>
    cases same run2
    obtain ⟨hs, eq, R⟩ := plain
    exact ⟨s, i, boardOf x s i causes, host, slot, ⟨none, first, rfl⟩, rfl, id, .refl _, rfl, rfl, R, ⟨hs, eq⟩⟩
  | some position =>
  obtain ⟨o1, look, run3⟩ := bound run2
  clear run2
  have here : s.stages.val[position.val]?.join = o1 := by rw [vstages] at look; exact stage_looked look
  cases o1 with
  | none =>
    simp only [core.option.Option.is_none, Option.isNone_none, ite_true] at run3
    cases same run3
    obtain ⟨hs, eq, R⟩ := plain
    exact ⟨s, i, boardOf x s i causes, host, slot, ⟨some position, first, by
      simp only [Option.bind_some, boardOf, here]⟩, rfl, id, .refl _, rfl, rfl, R, ⟨hs, eq⟩⟩
  | some stage =>
  simp only [core.option.Option.is_none, Option.isNone_some, Bool.false_eq_true, ite_false] at run3
  obtain ⟨r1, way, run4⟩ := bound run3
  clear run3
  cases r1 with
  | Err e => simp at run4
  | Ok delay =>
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at run4
  obtain ⟨⟨pt, stages, index2, causes1⟩, counts, run5⟩ := bound run4
  clear run4
  simp only [uncurry] at run5
  cases same run5
  rw [gens, vstages] at counts
  obtain ⟨rfl, keys, K⟩ := counted_keeps (sel := s.roce_selective) (b := boardOf x s i causes) counts
  obtain ⟨hs, eq, own, slots, form⟩ := put (lentSenders s.generators) stages v.next_payload_seq v.next_origin_seq index2
  have eq' : back (.Ok ({ v with generators := lentSenders (boardOf x s i causes).senders, stages := stages }, index2)) =
      { x with hosts := hs } := eq
  rw [payload, seq] at own
  refine ⟨s, i, { boardOf x s i causes with stages := keptStages stages, index := index2, causes := causes' }, host, slot,
    ⟨some position, first, ?_⟩, rfl, keys, K, rfl, rfl, ?_, ⟨hs, eq'⟩⟩
  · simp only [Option.bind_some, boardOf, here]
    exact ⟨delay, stages, index2, causes', way, counts, rfl⟩
  · rw [eq']
    exact ⟨own, slots, form, ⟨rfl, rfl⟩, .silent rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- **The last part of a feedback arrival whose pair has ended**, on the shipped code. -/
private theorem paired {SPRAY : Bool} {x x1 y : Rust} {node : image.NodeDescriptor} {a : Raw} {ack : image.PacketDescriptor}
    {number origin bytes : U64} {causes : scalar.PendingCauses} {mid out : Children} {s : image.HostState}
    {i : stage_index.HostStageSlot} (supplied : Supplied x node.id s i noCauses) (owner : node.id = a.target)
    (host : (states x.hosts)[node.state_slot.val]? = some s) (index : (indices x.hosts)[node.state_slot.val]? = some i)
    (ends : scalar.host.TransitionState.complete_pair x node ack number origin bytes noCauses = ok (.Ok (), x1, causes))
    (act : scalar.host.TransitionState.activate_causes SPRAY x1 node a causes mid = ok (.Ok (), y, out)) :
    ∃ c ms q last, PairFollows x.image node.id a.key.time_ns (some (number, origin, bytes)) ack (boardOf x s i noCauses) ms c ∧
      EndStarts SPRAY x y node a s i c ms q last mid out := by
  obtain ⟨s', i', b, host', index', step, rfl, keys, K, senders, _, R, hs, rfl⟩ := pair_ended supplied.whole ends
  obtain rfl := Option.some.inj (host.symm.trans host')
  obtain rfl := Option.some.inj (index.symm.trans index')
  let x1 : Rust := { x with hosts := hs }
  let s1 : image.HostState := { s with stages := b.stages }
  obtain ⟨host1, slot1⟩ := R.here host index
  have board : boardOf x1 s1 { i with index := b.index } b.causes = b := by
    obtain ⟨_, _, step⟩ := step
    have port : TcpBurst.portOf (TcpTimeout.sends s1) x1 s1 = TcpBurst.portOf (TcpTimeout.sends s) x s := rfl
    unfold boardOf
    rw [port]
    split at step
    · subst step; exact rfl
    · obtain ⟨_, _, _, _, _, _, rfl⟩ := step; exact rfl
  have K1 : Keeps' s.roce_selective (boardOf x s i noCauses) (boardOf x1 s1 { i with index := b.index } b.causes) := by rw [board]; exact K
  obtain ⟨c, ms, q, last, S⟩ := stages_started (supplied.moved R.moved supplied.store rfl K1 supplied.agrees (keys keyed_none) supplied.sorted supplied.older)
    owner host1 slot1 (stage_releases act)
  have follows := S.follows
  rw [board] at follows
  exact ⟨c, ms, q, last, ⟨b, step, follows⟩, S.after rfl rfl R ⟨_, rfl⟩ K1⟩

/-- **The last part of the shipped feedback arrivals.** -/
theorem followed {SPRAY : Bool} {x y : Rust} {node : image.NodeDescriptor} {a : Raw} {ack : image.PacketDescriptor}
    {ended : Option (U64 × U64 × U64)} {mid out : Children} {s : image.HostState} {i : stage_index.HostStageSlot}
    (supplied : Supplied x node.id s i noCauses) (owner : node.id = a.target)
    (host : (states x.hosts)[node.state_slot.val]? = some s) (index : (indices x.hosts)[node.state_slot.val]? = some i)
    (run : AfterPair SPRAY x y node a ack ended mid out) :
    ∃ c ms q last, PairFollows x.image node.id a.key.time_ns ended ack (boardOf x s i noCauses) ms c ∧
      EndStarts SPRAY x y node a s i c ms q last mid out := by
  cases ended with
  | none =>
    obtain ⟨rfl, rfl⟩ := run
    obtain ⟨c, ms, q, last, S⟩ := stages_started supplied owner host index (.inl ⟨rfl, rfl, rfl⟩)
    obtain ⟨_, eq, eq'⟩ | ⟨no, _⟩ := S.follows
    · exact ⟨c, ms, q, last, ⟨eq, eq'⟩, S.ends host index⟩
    · exact absurd rfl no
  | some t =>
    obtain ⟨number, origin, bytes⟩ := t
    obtain ⟨causes0, x1, causes, blank, ends, act⟩ := run
    obtain rfl := no_causes blank
    exact paired supplied owner host index ends act

/-- A timer of the starts belongs to a sender that was not done. -/
theorem AllBegin.arms {net : image.SimulationImage} {node : event.NodeId} {now : U64} {l : List image.FlowGeneratorState}
    {seq last : U64} {ms : List Begun} {T : List (event.FlowId × event.PayloadId)} (h : AllBegin T net node now l seq ms last) :
    ∀ entry ∈ ms.flatMap Begun.armed, ∃ g ∈ l, entry.1 = g.flow.val ∧ ¬Idle g := by
  induction h with
  | nil => simp
  | @cons g seq m ms last _ _ live one _ ih =>
    intro entry mem
    rcases List.mem_append.mp (List.flatMap_cons ▸ mem) with mem | mem
    · obtain ⟨g0, inside, fixed, busy⟩ := live
      refine ⟨g0, inside, ?_, busy⟩
      rw [show g0.flow = g.flow from congrArg Prod.fst fixed]
      cases one with
      | nothing _ _ bare => rw [bare.2.2] at mem; cases mem
      | packet _ _ _ _ _ _ _ bare => rw [bare.2.2] at mem; cases mem
      | pace _ _ _ bare => rw [bare.2.2] at mem; cases mem
      | window _ made _ _ _ _ _ =>
        rw [made] at mem
        obtain ⟨e, _, rfl⟩ := Option.map_eq_some_iff.mp (Option.mem_toList.mp mem)
        rfl
    · exact ih entry mem

/-- Only the endpoint tables of a sender can affect its deadlines on the two sides
    of the feedback. The stages change neither table. -/
def HostExchange (image : SimulationImage HostRoles) (host flow now : Nat)
    (was after : Option RustTime.image.SwiftHostReceivers) (old next gone : Option ArmedTimer)
    (sent : List Event) : Prop :=
  ∀ {id slot : Nat} {s t : RoleState HostRoles .host}, id = host →
    s.privateState.rest.state.swift_receivers = was →
    t.privateState.rest.state.swift_receivers = after →
    Exchange image ⟨id, .host, slot⟩ s t flow now old next gone sent

theorem HostExchange.ordinary {image : SimulationImage HostRoles} {host flow now : Nat}
    {was after : Option RustTime.image.SwiftHostReceivers} {old next gone : Option ArmedTimer} {sent : List Event}
    (other : OrdinaryTimer image flow) (swap : Swap host now old next gone sent) :
    HostExchange image host flow now was after old next gone sent := by
  rintro id slot s t rfl _ _
  exact .ordinary other swap

/-- **The effect of feedback on the timers of its host, with the starts** `ms` after the plan `first`. The feedback
    does `own` to the timer of its flow. A sender that starts has another flow, and it starts only if the
    feedback leaves its own flow without a timer (`done`). -/
theorem feedback_starts {image : SimulationImage (family (Role Kept))} {replies : Replies (Role Kept)}
    (once : ∀ {k input a plan plan' timer timer'}, replies k input a plan timer → replies k input a plan' timer' →
      plan = plan' ∧ timer = timer')
    (armed : image.armedTimers = armedTimers) {m : NodeDescriptor} {h : model.TransitionHandler} {a : Raw} {mark : Bool}
    {input : RoleState (family (Role Kept)) m.kind} (host : m.kind = .host) (owner : m.id = a.target.val)
    (came : a.kind = .RemoteArrival) {flow : Nat}
    (feedback : (image.packetIdentity a.payload.val).kind = .feedback)
    (named : (image.packetIdentity a.payload.val).flow = flow)
    {R : RoleState (family (Role Kept)) .host} (here : HEq input R) {first : Plan Kept} {timer : Option ArmedTimer}
    {i : stage_index.HostStageSlot} {c : Board} {ms : List Begun} (does : replies .host R a (withStarts first i c ms) timer)
    {net : RustTime.image.SimulationImage} {l : List RustTime.image.FlowGeneratorState} {seq0 last : U64} {T : List (event.FlowId × event.PayloadId)}
    (begins : AllBegin T net a.target a.key.time_ns l seq0 ms last)
    (recovery : SameRecovery first.rest.state.roce_selective c.pairs)
    (timers : (armedIn first.rest.state.roce_selective c.senders.val).Perm
      (armedIn first.rest.state.roce_selective first.rest.state.generators.val ++ ms.flatMap Begun.armed))
    (news : NewSegments image R c.port.queue.1 (ms.flatMap Begun.burst))
    (sole : ((armedIn first.rest.state.roce_selective c.senders.val).map (·.1)).Nodup)
    (apart : ∀ entry ∈ ms.flatMap Begun.armed, entry.1 ≠ flow)
    (others : besides flow (armedIn first.rest.state.roce_selective first.rest.state.generators.val) = besides flow (armedAt R))
    (own : ∀ seq, HostExchange image a.target.val flow a.key.time_ns.val
      R.privateState.rest.state.swift_receivers first.rest.state.swift_receivers ((armedAt R).lookup flow)
      ((armedIn first.rest.state.roce_selective first.rest.state.generators.val).lookup flow) timer
      ((emits a seq first.ops).filter fun child => child.kind == .retransmissionTimeout))
    (done : ms ≠ [] → (armedIn first.rest.state.roce_selective first.rest.state.generators.val).lookup flow = none)
    {seq : U64} {rows : List Recorded} {req : Option scalar.SupersededTimer} {r : TransitionResult (family (Role Kept)) m.kind}
    (called : DispatchProof.Model.Replied image replies h m a mark input seq rows req r) : FeedbackTimerEffect image m (wire a mark) input r := by
  subst named
  obtain ⟨id, k, slot⟩ := m
  cases host
  cases here
  obtain ⟨p, q, busy, marks, _, _, plan', timer', call⟩ := called
  obtain ⟨rfl, rfl⟩ := once does call.does
  obtain rfl := call.result
  obtain ⟨tells, each⟩ := begins.alarms (flow := fun p => (image.packetIdentity p).flow) fun q inside => (news.data q inside).2
  rw [← recovery.armed c.senders.val] at timers sole
  refine starting_effect armed (a := a) (seq := seq.val) (ops1 := first.ops) (ops2 := ms.flatMap Begun.ops) (fun _ => rfl) rfl owner rfl
    (by change kind a.kind = _; rw [came]; rfl) feedback others timers sole apart rfl tells
    (fun o inside alarm => ?_) (own seq.val owner rfl rfl)
    fun some' => done fun none' => some' (by rw [none']; rfl)
  · obtain ⟨target, later, q, new, is⟩ := each o inside alarm
    obtain ⟨wired, start, timed⟩ := news.new q new
    rw [← is]
    exact ⟨target, later, (news.data q new).1, wired, news.waits q new, start, timed⟩

/-- The senders of a host keep their flows, so the flows stay distinct. -/
theorem flows_apart {s s' : image.HostState} (fixed : s'.generators.val.map fixedOf = s.generators.val.map fixedOf)
    (distinct : (s.generators.val.map (·.flow)).Nodup) : (s'.generators.val.map (·.flow)).Nodup := by
  have := congrArg (List.map Prod.fst) fixed
  rw [List.map_map, List.map_map] at this
  exact Eq.mpr (congrArg List.Nodup this) distinct

/-- The written sender is one of the host. -/
theorem written_here {s s' : image.HostState} {position : Usize} {g g' : image.FlowGeneratorState}
    (at' : s.generators.val[position.val]? = some g) (write : s'.generators = s.generators.set position g') : g' ∈ s'.generators.val := by
  rw [write, alloc.vec.Vec.set_val_eq]
  exact List.mem_of_getElem? (List.getElem?_set_self (List.getElem?_eq_some_iff.mp at').1)

/-- Stages start only after feedback that ends its pair. -/
theorem PairFollows.ended {net : image.SimulationImage} {node : event.NodeId} {now : U64} {ended : Option (U64 × U64 × U64)}
    {ack : image.PacketDescriptor} {b c : Board} {ms : List Begun} (one : PairFollows net node now ended ack b ms c) (some' : ms ≠ []) :
    ended ≠ none := by
  rintro rfl
  exact some' one.1

/-- A sender that starts is not done, so it is not the sender that has just ended. -/
theorem EndStarts.apart {SPRAY : Bool} {x y : Rust} {node : image.NodeDescriptor} {a : Raw} {s : image.HostState} {i : stage_index.HostStageSlot}
    {c : Board} {ms : List Begun} {q : alloc.collections.vec_deque.VecDeque event.PayloadId alloc.alloc.Global} {last : U64}
    {mid out : Children} (T : EndStarts SPRAY x y node a s i c ms q last mid out) (distinct : (s.generators.val.map (·.flow)).Nodup)
    {g : image.FlowGeneratorState} (sender : g ∈ s.generators.val) (idle : ms ≠ [] → Idle g) :
    ∀ entry ∈ ms.flatMap Begun.armed, entry.1 ≠ g.flow.val := by
  intro entry inside eq
  obtain ⟨g1, other, flow, busy⟩ := T.begins.arms entry inside
  obtain rfl := List.inj_on_of_nodup_map distinct other sender (UScalar.eq_of_val_eq (flow.symm.trans eq))
  exact busy (idle fun none' => by rw [none'] at inside; cases inside)

/-- A TCP sender without BBR that has begun does not start again. If it has no timer, no timer of the starts is its own. -/
theorem EndStarts.begun {SPRAY : Bool} {x y : Rust} {node : image.NodeDescriptor} {a : Raw} {s : image.HostState} {i : stage_index.HostStageSlot}
    {c : Board} {ms : List Begun} {q : alloc.collections.vec_deque.VecDeque event.PayloadId alloc.alloc.Global} {last : U64}
    {mid out : Children} (T : EndStarts SPRAY x y node a s i c ms q last mid out) (distinct : (s.generators.val.map (·.flow)).Nodup)
    {g : image.FlowGeneratorState} {t : image.TcpGenerator} (sender : g ∈ s.generators.val) (kind : g.kind = .Tcp t)
    (sent : ms ≠ [] → t.next_sequence.val ≠ 0 ∧ t.active_timer = none) (free : ¬ WithBbr (scores s.tcp_receivers) g.flow) : ∀ entry ∈ ms.flatMap Begun.armed, entry.1 ≠ g.flow.val := by
  intro entry inside eq
  obtain ⟨began, rests⟩ := sent fun none' => by rw [none'] at inside; cases inside
  obtain ⟨p, here⟩ := List.mem_iff_getElem?.mp sender
  have now := T.stays here kind began free
  have all := T.timers.mem_iff.mpr (List.mem_append_right _ inside)
  obtain ⟨g1, other, shown⟩ := List.mem_filterMap.mp all
  obtain ⟨timer, armed, rfl⟩ := Option.map_eq_some_iff.mp shown
  have distinct : (c.senders.val.map (·.flow)).Nodup := by
    have := congrArg (List.map Prod.fst) T.keeps.fixed
    rw [List.map_map, List.map_map] at this
    exact Eq.mpr (congrArg List.Nodup this) distinct
  obtain rfl := List.inj_on_of_nodup_map distinct other (List.mem_of_getElem? now) (UScalar.eq_of_val_eq eq)
  unfold armedOf at armed
  rw [kind] at armed
  simp only [rests, Option.map_none] at armed
  cases armed

/-- After the starts each flow has at most one timer. -/
theorem EndStarts.sole {SPRAY : Bool} {x y : Rust} {node : image.NodeDescriptor} {a : Raw} {s : image.HostState} {i : stage_index.HostStageSlot}
    {c : Board} {ms : List Begun} {q : alloc.collections.vec_deque.VecDeque event.PayloadId alloc.alloc.Global} {last : U64}
    {mid out : Children} (T : EndStarts SPRAY x y node a s i c ms q last mid out) (distinct : (s.generators.val.map (·.flow)).Nodup) :
    ((armedIn s.roce_selective c.senders.val).map (·.1)).Nodup := by
  have flows : c.senders.val.map (·.flow) = s.generators.val.map (·.flow) := by
    have := congrArg (List.map Prod.fst) T.keeps.fixed
    rw [List.map_map, List.map_map] at this; exact this
  rw [← flows] at distinct
  have distinct : (c.senders.val.map (·.flow.val)).Nodup := by
    have := distinct.map (f := fun f : event.FlowId => f.val) fun _ _ eq => UScalar.eq_of_val_eq eq
    rwa [List.map_map] at this
  refine distinct.sublist ?_
  unfold armedIn
  generalize c.senders.val = l
  induction l with
  | nil => exact .slnil
  | cons g l ih =>
    rw [List.filterMap_cons]
    cases armedOf s.roce_selective g with
    | none => exact .cons _ ih
    | some _ => exact ih.cons_cons _

end DispatchProof.HostArm
