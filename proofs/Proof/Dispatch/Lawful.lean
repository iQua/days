import Proof.Dispatch.Pinned
import Proof.Dispatch.Serve

/-! # What each body owes for the scheduling results

The five results speak of a successful run and of other orders of the same
steps. A step is a call of a body, at any input: another order passes through
states that the shipped run never visits. -/

namespace DispatchProof

open Aeneas Aeneas.Std Result RustTime DaysExecutor DispatchSpec EventProof FelProof.Live
open Model TimeProof ServiceProof

variable {S : StateFamily} {R : NodeKind → Type}

/-- The packet that a port's discipline names at a ready token, if any. -/
abbrev Choice (S : StateFamily) := (n : NodeDescriptor) → Raw → RoleState S n.kind → Option PayloadId

/-- The packets that children of one kind carry over the service lane. -/
def carried (image : SimulationImage S) (kind : EventKind) (children : List Event) : List PayloadId :=
  (children.filter fun c => c.kind = kind ∧
    (image.packetIdentity c.payload).kind.deliveryLane = some .service).map Event.payload

theorem carried_none {image : SimulationImage S} {kind : EventKind} {children : List Event}
    (none : ∀ c ∈ children, c.kind = kind → (image.packetIdentity c.payload).kind.deliveryLane ≠ some .service) :
    carried image kind children = [] := by
  simp only [carried, List.map_eq_nil_iff, List.filter_eq_nil_iff, decide_eq_true_eq]
  exact fun c mem ⟨is, lane⟩ => none c mem is lane

/-- **How a call may start service.** A ready token finds the port free. The packet
    that the discipline names goes into service, or none, and the completion and
    the arrival of this call carry it. It stays there until its own completion: no
    other event starts, drops or replaces a packet in service. -/
structure Starts (image : SimulationImage S) (choice : Choice S) (n : NodeDescriptor) (a : Raw)
    (input : RoleState S n.kind) (r : TransitionResult S n.kind) : Prop where
  ready : a.kind = .TxReady → ((n.kind = .host → input.committedService = []) ∧
    ∀ p ∈ (choice n a input).toList, p ∉ input.committedService) ∧
    r.nextState.committedService.Perm ((choice n a input).toList ++ input.committedService) ∧
    carried image .txComplete r.children = (choice n a input).toList ∧
    carried image .remoteArrival r.children = (choice n a input).toList
  done : a.kind = .TxComplete → a.payload.val ∈ input.committedService ∧
    r.nextState.committedService = input.committedService.erase a.payload.val
  other : a.kind ≠ .TxReady → a.kind ≠ .TxComplete → r.nextState.committedService = input.committedService
  /-- No other event sends a packet of the service lane over a link. -/
  quiet : a.kind ≠ .TxReady → carried image .remoteArrival r.children = []

/-- With one idle port the chosen packet is the entire service. -/
theorem Starts.one {image : SimulationImage S} {choice : Choice S} {n : NodeDescriptor} {a : Raw}
    {input : RoleState S n.kind} {r : TransitionResult S n.kind} (step : Starts image choice n a input r)
    (ready : a.kind = .TxReady) (free : input.committedService = []) :
    r.nextState.committedService = (choice n a input).toList ∧
    carried image .txComplete r.children = (choice n a input).toList ∧
    carried image .remoteArrival r.children = (choice n a input).toList := by
  obtain ⟨_, now, children⟩ := step.ready ready
  rw [free, List.append_nil] at now
  refine ⟨?_, children⟩
  cases is : choice n a input <;> rw [is] at now <;> simpa using now

/-- **What each body owes for F1 to F5.** -/
structure Lawful (image : SimulationImage S) (choice : Choice S) (body : Body S) : Prop where
  determinate : Determinate body
  keys : ∀ {h n a mark input seq rows req r}, body h n a mark input seq rows req r →
    ObservationRecordsUseEventKey (wire a mark) r
  channels : ∀ {h n a mark input seq rows req r}, body h n a mark input seq rows req r →
    RemoteChildrenCertified image n (wire a mark) r
  starts : ∀ {h n a mark input seq rows req r}, body h n a mark input seq rows req r →
    Starts image choice n a input r

/-- The arms' lemmas give the lemma for the whole dispatcher. -/
theorem Lawful.dispatched {image : SimulationImage S} {choice : Choice S}
    {arms : model.TransitionHandler → Body S} (each : ∀ h, Lawful image choice (arms h)) :
    Lawful image choice (Dispatched arms) :=
  ⟨fun {h} => (each h).determinate, fun {h} => (each h).keys, fun {h} => (each h).channels,
    fun {h} => (each h).starts⟩

/-- The packet at the queue position that `port.pick` names. -/
def Model.Port.choice (port : Port R) : Choice (family R) := fun n a input =>
  ((port.select input.privateState.layout a).pick n.kind input.privateState.rest a input.serviceQueue input.privateState.waiting).bind
    (input.serviceQueue[·]?)

/-- A choice that agrees with the port at this LP's kind will do: hosts and
    switches have their own arms. -/
theorem Model.Serves.starts {image : SimulationImage (family R)} {port : Port R} {choice : Choice (family R)}
    {h : model.TransitionHandler} {n : NodeDescriptor} {a : Raw} {mark : Bool} {input : RoleState (family R) n.kind}
    {seq : U64} {rows : List Recorded} {req : Option scalar.SupersededTimer}
    {r : TransitionResult (family R) n.kind} (same : choice n = port.choice n)
    (call : Serves image port h n a mark input seq rows req r) : Starts image choice n a input r := by
  obtain ⟨p, q, marks, _, _, kindA, _, _, _, rfl, unique, _, _, call⟩ := call
  refine ⟨fun _ => ?_, fun done => absurd (kindA.symm.trans done) (by simp), fun other => absurd kindA other, fun other => absurd kindA other⟩
  have host : n.kind = .host → p.occupied = [] := by
    intro k
    have free := unique.2
    unfold Private.free at free
    split at free
    · simp [Private.occupied, *]
    · cases k.symm.trans free.1
  rw [same]
  split at call
  · rename_i none
    obtain ⟨_, rfl⟩ := call
    simp [Model.Port.choice, none, idleFrame, carried]
    exact host
  · rename_i i some
    obtain ⟨s, d, arr, next, one, control, _, rfl⟩ := call
    have lane := one.routed.lane
    unfold serveFrame carried
    dsimp only
    rw [ahead_filter control (fun x => by simp [x.lane]), ahead_filter control (fun x => by simp [x.lane])]
    have free : s.payload.val ∉ p.occupied := List.disjoint_of_nodup_append unique.1 (List.mem_of_getElem? one.at')
    simp [Model.Port.choice, some, one.at', free, Private.engage_perm, servicePair, Service.done, Service.arrival, Recorded.wire, wire, kind, lane]
    exact host

theorem Model.Serves.lawful {image : SimulationImage (family R)} {port : Port R} (machine : MachineState (family R)) :
    Lawful image port.choice (Serves image port) :=
  ⟨Serves.determinate, Serves.keys, fun call => (Serves.effects call machine).channels, Serves.starts rfl⟩

theorem Model.Completes.starts {image : SimulationImage (family R)} {disc : Discipline R} {choice : Choice (family R)}
    {h : model.TransitionHandler} {n : NodeDescriptor} {a : Raw} {mark : Bool} {input : RoleState (family R) n.kind}
    {seq : U64} {rows : List Recorded} {req : Option scalar.SupersededTimer}
    {r : TransitionResult (family R) n.kind} (call : Completes image disc h n a mark input seq rows req r) :
    Starts image choice n a input r := by
  obtain ⟨p, q, marks, next, reserve, _, _, done, _, _, _, rfl, _, holds, _, _, _, _, rfl⟩ := call
  exact ⟨fun ready => absurd (done.symm.trans ready) (by simp), fun _ => ⟨holds.active, rfl⟩, fun _ other => absurd done other,
    fun _ => by cases reserve <;> simp [carried, Egress.finishFrame, Host.wake, Recorded.wire, wire, kind]⟩

theorem Model.Completes.lawful {image : SimulationImage (family R)} {disc : Discipline R} {choice : Choice (family R)}
    (oracle : DescriptorOracleWellFormed image) (machine : MachineState (family R)) :
    Lawful image choice (Completes image disc) :=
  ⟨Completes.determinate, Completes.keys, fun call => (Completes.effects oracle call machine).channels,
    Completes.starts⟩

/-! ## The general lemmas: a run in two parts, and another order -/

variable {image : SimulationImage S} {step : TransitionRelation S}

theorem canonical_split {eligible : Event → Prop} {before after : MachineState S} {xs ys : List Event}
    (run : CanonicalSerialExecution image step eligible before (xs ++ ys) after) :
    ∃ mid, CanonicalSerialExecution image step eligible before xs mid ∧
      CanonicalSerialExecution image step eligible mid ys after := by
  induction xs generalizing before with
  | nil => exact ⟨before, .refl _, run⟩
  | cons _ _ ih =>
    cases run with
    | step first rest =>
      obtain ⟨mid, front, back⟩ := ih rest
      exact ⟨mid, .step first front, back⟩

/-- The same events in the same order lead to one state of the image. -/
theorem order_agree (ids : UniqueNodeIds image) (det : TransitionDeterministic step)
    {x y u v : MachineState S} {xs : List Event} (agree : Agree image x y)
    (left : ExecutionInOrder image step x xs u) (right : ExecutionInOrder image step y xs v) :
    Agree image u v := by
  induction left generalizing y with
  | refl => cases right; exact agree
  | step first _ ih =>
    cases right with
    | step head tail => exact ih (agree.next ids det first head) tail

theorem before_trans {a b c : Event} {order : List Event} (once : order.Nodup)
    (left : AppearsBefore a b order) (right : AppearsBefore b c order) : AppearsBefore a c order := by
  induction order with
  | nil => exact absurd (appearsBefore_mem_left left) (by simp)
  | cons z zs ih =>
    obtain ⟨fresh, once⟩ := List.nodup_cons.mp once
    rw [appearsBefore_cons_iff] at left right ⊢
    rcases left with ⟨rfl, inside⟩ | left <;> rcases right with ⟨same, here⟩ | right
    · exact absurd (same ▸ inside) fresh
    · exact .inl ⟨rfl, appearsBefore_mem_right right⟩
    · exact absurd (same ▸ appearsBefore_mem_right left) fresh
    · exact .inr (ih once left right)

/-- A serial execution whose events meet a smaller cut is one for that cut. -/
theorem canonical_narrow {C D : Event → Prop} {before after : MachineState S} {es : List Event} (into : ∀ e, D e → C e)
    (run : CanonicalSerialExecution image step C before es after) (all : ∀ e ∈ es, D e) :
    CanonicalSerialExecution image step D before es after := by
  induction run with
  | refl => exact .refl _
  | step first _ ih =>
    exact .step ⟨⟨first.1.1, all _ List.mem_cons_self, fun o mem d => first.1.2.2 o mem (into o d)⟩, first.2⟩
      (ih fun e mem => all e (List.mem_cons_of_mem _ mem))

/-- Two states that agree replay each other. -/
theorem Agree.strong {x y : MachineState S} (h : Agree image x y) : StrongMachineReplay image x y := by
  refine ⟨h.roles, fun n mem => ?_, h.summary, h.packets, h.departures, h.arrivals, h.pending,
    h.cursor, h.allocated ▸ List.Perm.refl _, h.edges ▸ List.Perm.refl _⟩
  rw [h.stores n mem]
  exact ownedStoresEquivalent_refl _

/-- A round in which every LP runs to the horizon that the engines take, `min (S + 1, G + L)`: `G` is the least time of a
    pending event at the start of the round, `L` the least delay of a channel, and `S` the stop time (`globalHorizon`).
    Nothing here says that the horizon is safe. -/
def HorizonRound (image : SimulationImage S) (step : TransitionRelation S) (start : RoundState S) (events : List Event)
    (finish : RoundState S) : Prop :=
  ∃ drained emissions cut, SequentialRoundDrain image step (constantGlobalBounds image start.machine) start events drained ∧
    RoundEmissionDelta start.machine drained.machine emissions ∧
    DrainedConsistentCut emissions start.machine.pending events (constantGlobalBounds image start.machine) cut
      (drained.cancelled.drop start.cancelled.length) ∧
    CompleteCanonicalExchange image drained finish ∧ PostExchangeStart image finish

theorem HorizonRound.ready {start finish : RoundState S} {events : List Event} (round : HorizonRound image step start events finish) :
    PostExchangeStart image finish := by
  obtain ⟨_, _, _, _, _, _, _, ready⟩ := round
  exact ready

private theorem least_named {α : Type} (measure : α → ExtendedTime) (items : List α) {start : ExtendedTime} {t : Nat}
    (is : items.foldl (fun current item => extendedMin current (measure item)) start = some t) :
    start = some t ∨ ∃ item ∈ items, measure item = some t := by
  induction items generalizing start with
  | nil => exact .inl is
  | cons item rest ih =>
    rcases ih is with one | ⟨other, mem, eq⟩
    · cases start with
      | none => exact .inr ⟨item, List.mem_cons_self, by simpa [extendedMin] using one⟩
      | some a =>
        cases own : measure item with
        | none => exact .inl (by simpa [extendedMin, own] using one)
        | some b =>
          simp only [extendedMin, own, Option.some.injEq] at one
          rcases Nat.le_total a b with le | le
          · exact .inl (congrArg some ((Nat.min_eq_left le).symm.trans one))
          · exact .inr ⟨item, List.mem_cons_self, own.trans (congrArg some ((Nat.min_eq_right le).symm.trans one))⟩
    · exact .inr ⟨other, List.mem_cons_of_mem _ mem, eq⟩

/-- The horizon is after some pending event, if one is left up to the stop. -/
theorem horizon_progress (positive : PositiveChannelBounds image) {s : MachineState S} (wf : MachineWellFormed image s) :
    BoundFamilyMakesProgress image s (constantGlobalBounds image s) := by
  rintro ⟨e, mem, inside⟩
  obtain ⟨g, least, le⟩ := minimumLPFrontier_le_of_pending image s wf mem
  obtain none' | ⟨n, _, own⟩ := least_named (fun n : NodeDescriptor => leastPendingTimeFor s.pending n.id) image.nodes least
  · cases none'
  obtain none' | ⟨first, held, time⟩ := least_named (fun e : Event => some e.key.timeNs) _ own
  · cases none'
  refine ⟨first, (List.mem_filter.mp held).1, (belowConstantTimeBound_iff _ _).mpr ?_⟩
  have time := Option.some.inj time
  simp only [withinInclusiveStop] at inside
  simp only [globalHorizon, frontierPlusLookahead, least]
  cases delay : minimumChannelDelay image with
  | none => simp only [stopExclusive]; omega
  | some l =>
    obtain none' | ⟨channel, declared, own⟩ := least_named (fun c : RemoteChannel => some c.minDelayNs) image.channels delay
    · cases none'
    have := positive channel declared
    have own := Option.some.inj own
    have : first.key.timeNs < min (image.stopTimeNs + 1) (g + l) := by omega
    exact this

/-- The round of the model, when its horizon is safe. -/
theorem HorizonRound.safe {start finish : RoundState S} {events : List Event} (round : HorizonRound image step start events finish)
    (positive : PositiveChannelBounds image) (ready : PostExchangeStart image start)
    (valid : ConstantGlobalBoundsValid image step start.machine) :
    ∃ cut, SafeHorizonRound image step (constantGlobalBounds image start.machine) cut start events finish := by
  obtain ⟨drained, emissions, cut, drain, sent, all, exchange, ready'⟩ := round
  refine ⟨cut, ready, valid, horizon_progress positive ready.2.1, fun n _ => ?_, drained, drain, emissions, sent, all, exchange, ready'⟩
  simp only [constantGlobalBounds, globalHorizon]
  split
  · exact Nat.le_refl _
  · exact Nat.min_le_left _ _

/-- Such rounds, one after the other. -/
inductive HorizonRounds (image : SimulationImage S) (step : TransitionRelation S) : RoundState S → RoundState S → Prop
  | refl (state) : HorizonRounds image step state state
  | step {start finish last : RoundState S} {events : List Event} (round : HorizonRound image step start events finish)
      (rest : HorizonRounds image step finish last) : HorizonRounds image step start last

/-! ## F1 to F5 on one successful run of the shipped driver -/

section Results

variable {H M A X Y : Type} {c : Containers H M A} {d : Driver A X Y} {v : View S X}
    {body : Body S} {cursor : ∀ {k : NodeKind}, RoleState S k → Nat}
    {before after : MachineState S} {q last : Queue H M} {x final : X} {y : Y}
    {log : List (Visit H M X)} {frames : List (Frame S)} {choice : Choice S}
    (ex : Execution c d image (pinned body cursor) v q before x y last final log frames after)
    (lawful : Lawful image choice body)

include ex lawful

theorem Execution.replayable : ReplayAssumptions image (graph (pinned body cursor)) :=
  replay image _ ex.protocol.laws (graph_deterministic (Functional.pinned lawful.determinate))
    fun _ _ _ _ tr => by
      obtain ⟨_, _, _, rfl, ret⟩ := tr
      exact lawful.keys ret.called.1

/-- **F1. Lookahead.** Every event that the run sends to another LP uses a declared
    channel, and it arrives at least that channel's delay after its cause. After
    the run, no LP can receive an event below the constant global bound. -/
theorem Execution.lookahead :
    (∀ f ∈ frames, ∀ child ∈ f.result.children, child.target ≠ f.node.id →
      ∃ channel ∈ image.channels, ChannelCarries image f.node.id child channel ∧
        f.parent.key.timeNs + channel.minDelayNs ≤ child.key.timeNs) ∧
    ConstantGlobalBoundsValid image (graph (pinned body cursor)) after := by
  have certified : CertifiedBoundSoundness image (graph (pinned body cursor)) := fun _ _ _ _ tr => by
    obtain ⟨_, _, _, rfl, ret⟩ := tr
    exact lawful.channels ret.called.1
  refine ⟨fun f mem child inside away => ?_, ?_⟩
  · obtain ⟨channel, declared, carries, _, later⟩ := ((ex.serial.2.2.1 f mem).2.2.2.2 child inside).2.2.2 away
    exact ⟨channel, declared, carries, later⟩
  exact constantGlobalBoundsValid_of_channels image _ (EventProof.role_correct (realized _))
    (EventProof.child_obligations (realized _)).1 certified _ (barrier_ready ex.pending.machine)

/-- **F2. One round.** From any point of the run, a safe-horizon round with one horizon for all LPs
    executes the next events of the run, and no others. From its end, the rest of the run leads
    to the run's result. A round that reaches the stop ends in the run's result. `Execution.rounds_exist`
    ([RoundExists.lean](RoundExists.lean)) gives such a round from every point of a run to the stop. Our concrete runs do not
    meet `full`, because their caller sets a horizon. -/
theorem Execution.serial_round (full : d.cut = none) {pre post : List (Frame S)} {mid : MachineState S} {horizon : Nat}
    {cut : Event → Prop} {drained : List Event} {finish : RoundState S} (split : frames = pre ++ post)
    (reached : ExecutionInOrder image (graph (pinned body cursor)) before (pre.map Frame.parent) mid)
    (round : SafeHorizonRound image (graph (pinned body cursor)) (fun _ => horizon) cut (barrier mid) drained finish) :
    ∃ now later result, post = now ++ later ∧ drained.Perm (now.map Frame.parent) ∧
      ExecutionInOrder image (graph (pinned body cursor)) finish.machine (later.map Frame.parent) result ∧
      SameMachineResult image after result ∧
      (StoppedThroughInclusiveStop image finish → SameMachineResult image after finish.machine) := by
  have safety := ex.replayable lawful
  have ⟨ids, oracle, det, targets, advance, descriptors, keys⟩ := safety
  -- The run, cut at `mid`.
  obtain ⟨serial, stop⟩ := ex.serial.1
  rw [split, List.map_append] at serial
  obtain ⟨here, front, back⟩ := canonical_split serial
  have front := canonicalSerialExecution_to_executionInOrder front
  have agree := order_agree ids det ⟨fun _ _ => rfl, fun _ _ => rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    front reached
  have wf := executionInOrder_preserves_machineWellFormed image _ ids oracle targets descriptors
    before here _ ex.start.machine front
  -- The round, in key order.
  have none := safeHorizonRound_finish_noBelowBound image _ ids _ cut _ _ _ round
  obtain ⟨ready, _, _, within, drain, ran, _, _, exact', exchange, ready'⟩ := round
  obtain ⟨scalar, exec, same⟩ := sequentialRoundDrain_materializes_scalar image _ ids oracle targets descriptors det
    _ _ _ _ _ ready ran exchange ready'
  obtain ⟨order, fin, exec, keyed, perm, same'⟩ := executionInOrder_sort image _ ids oracle targets descriptors det advance
    keys _ _ _ ready.2.1 (sequentialRoundDrain_targetKeyOrdered image _ ids oracle targets descriptors det advance
      _ _ _ _ ready ran) exec
  have same := strongMachineReplay_trans image (strongMachineReplay_symm image same') same
  have round := executionInOrder_to_canonicalRestricted image _ ids oracle targets descriptors
    (belowBound fun _ => horizon) _ fin order ready.2.1 keyed
    (fun e mem => ((exact'.2.2 e).mp ((exact'.2.1 e).mp (perm.mem_iff.mp mem))).2)
    (by rw [same.2.2.2.2.2.2.1]; exact none) exec
  -- The run up to the horizon.
  let early : Frame S → Bool := fun f => decide (belowBound (fun _ => horizon) f.parent)
  obtain ⟨now, later, eq, all, first⟩ : ∃ now later, post = now ++ later ∧ (∀ f ∈ now, early f = true) ∧
      ∀ f rest, later = f :: rest → early f = false :=
    ⟨post.takeWhile early, post.dropWhile early, (List.takeWhile_append_dropWhile).symm,
      fun f mem => List.all_eq_true.mp List.all_takeWhile f mem, fun f rest eq => by
        have := List.head?_dropWhile_not early post
        rw [eq] at this
        simpa using this⟩
  rw [eq, List.map_append] at back
  obtain ⟨half, head, tail⟩ := canonical_split back
  have eligible : ∀ e ∈ half.pending, belowBound (fun _ => horizon) e → FelSpec.Eligible image.stopTimeNs d.cut e := by
    intro e mem below
    have wf := executionInOrder_preserves_machineWellFormed image _ ids oracle targets descriptors
      _ half _ wf (canonicalSerialExecution_to_executionInOrder head)
    obtain ⟨n, at', _⟩ := (wf.2.2.2.1 e mem).2
    have := within n at'
    rw [belowConstantTimeBound_iff] at below
    simp only [FelSpec.Eligible, full, withinInclusiveStop, stopExclusive] at this ⊢
    refine ⟨by omega, by simp⟩
  have none' : NoEligibleEvent (belowBound fun _ => horizon) half.pending := by
    intro e mem below
    have able := eligible e mem below
    cases later with
    | nil => cases tail; exact stop e mem able
    | cons f rest =>
      cases tail with
      | step one _ =>
        have least := one.1.2.2 e mem able
        have := of_decide_eq_false (first f rest rfl)
        rw [belowConstantTimeBound_iff] at this below
        change EventKey.lexLE _ _ at least
        unfold EventKey.lexLE at least
        omega
  have head : CanonicalSerialExecution image (graph (pinned body cursor)) (belowBound fun _ => horizon) here
      (now.map Frame.parent) half := by
    cases now with
    | nil => cases head; exact .refl _
    | cons f rest =>
      have node : ∃ n, n ∈ image.nodes := by
        cases head with | step one _ => exact ⟨_, one.2.2.choose_spec.1⟩
      obtain ⟨n, at'⟩ := node
      refine canonical_narrow (fun e below => ?_) head fun e mem => ?_
      · have := within n at'
        rw [belowConstantTimeBound_iff] at below
        simp only [FelSpec.Eligible, full, withinInclusiveStop, stopExclusive] at this ⊢
        exact ⟨by omega, by simp⟩
      · obtain ⟨g, inside, rfl⟩ := List.mem_map.mp mem
        exact of_decide_eq_true (all g inside)
  obtain ⟨names, agree'⟩ := canonical_agree safety _ wf agree ⟨head, none'⟩ round
  have same := strongMachineReplay_trans image agree'.strong same
  obtain ⟨result, rest, equal⟩ := executionInOrder_of_strongMachineReplay image _ ids _ _ after _ same
    (canonicalSerialExecution_to_executionInOrder tail)
  have equal := strongMachineReplay_implies_result image _ _ equal
  refine ⟨now, later, result, eq, names ▸ perm.symm, rest, equal, fun done => ?_⟩
  cases later with
  | nil => cases rest; exact equal
  | cons f _ =>
    cases tail with
    | step one _ =>
      exact absurd one.1.2.1.1 (done _ (same.2.2.2.2.2.2.1 ▸ one.1.1))

/-- **F3. A whole run.** Safe-horizon rounds from the image to the stop end in the
    run's result. -/
theorem Execution.serial_rounds (init : InitialMachine image before) (full : d.cut = none)
    {schedule : List BoundFamily} {finish : RoundState S}
    (rounds : SafeHorizonRounds image (graph (pinned body cursor)) (barrier before) schedule finish)
    (stop : StoppedThroughInclusiveStop image finish) :
    SameMachineResult image after finish.machine :=
  have ⟨_, _, det, _, _, _, keys⟩ := ex.replayable lawful
  (ex.rounds det keys init full rounds stop).2

/-- **The horizon of the engines is safe.** `min (S + 1, G + L)` is safe in every state of a run, and so after each
    round: no LP can still receive an event from another LP with a time below it. Rounds that take this horizon, from
    the first state to the stop, end in the result of the run, and it is safe at the end of each of them. A single round
    from any point of the run executes the next events of the run and no others. An accepted image has positive channel
    delays (`Passed.formed`). `Execution.rounds_exist` ([RoundExists.lean](RoundExists.lean)) proves that a run has these rounds. Our
    concrete runs do not meet `full`, because their caller sets a horizon. -/
theorem Execution.horizon (init : InitialMachine image before) (full : d.cut = none) (positive : PositiveChannelBounds image) :
    (∀ events mid, ExecutionInOrder image (graph (pinned body cursor)) before events mid →
      ConstantGlobalBoundsValid image (graph (pinned body cursor)) mid) ∧
    (∀ pre post mid drained finish, frames = pre ++ post →
      ExecutionInOrder image (graph (pinned body cursor)) before (pre.map Frame.parent) mid →
      HorizonRound image (graph (pinned body cursor)) (barrier mid) drained finish →
      ∃ now later, post = now ++ later ∧ drained.Perm (now.map Frame.parent)) ∧
    ∀ finish, HorizonRounds image (graph (pinned body cursor)) (barrier before) finish →
      ConstantGlobalBoundsValid image (graph (pinned body cursor)) finish.machine ∧
      (StoppedThroughInclusiveStop image finish → SameMachineResult image after finish.machine) := by
  have safety := ex.replayable lawful
  have ⟨ids, oracle, _, targets, _, descriptors, _⟩ := safety
  have certified : CertifiedBoundSoundness image (graph (pinned body cursor)) := fun _ _ _ _ tr => by
    obtain ⟨_, _, _, rfl, ret⟩ := tr
    exact lawful.channels ret.called.1
  have safe {state : RoundState S} (ready : PostExchangeStart image state) :
      ConstantGlobalBoundsValid image (graph (pinned body cursor)) state.machine :=
    constantGlobalBoundsValid_of_channels image _ (EventProof.role_correct (realized _))
      (EventProof.child_obligations (realized _)).1 certified _ ready
  refine ⟨fun events mid reached => safe (barrier_ready (executionInOrder_preserves_machineWellFormed image _ ids oracle
    targets descriptors before mid _ ex.start.machine reached)), fun pre post mid drained finish split reached round => ?_,
    fun finish rounds => ?_⟩
  · have ready := barrier_ready (executionInOrder_preserves_machineWellFormed image _ ids oracle
      targets descriptors before mid _ ex.start.machine reached)
    obtain ⟨cut, round⟩ := round.safe positive ready (safe ready)
    obtain ⟨now, later, _, eq, names, _⟩ := ex.serial_round lawful full split reached round
    exact ⟨now, later, eq, names⟩
  · obtain ⟨schedule, rounds, ready⟩ : ∃ schedule, SafeHorizonRounds image (graph (pinned body cursor)) (barrier before) schedule finish ∧
        PostExchangeStart image finish := by
      have ready := barrier_ready ex.start.machine
      generalize barrier before = state at rounds ready
      induction rounds with
      | refl => exact ⟨_, .refl _, ready⟩
      | step round _ ih =>
        obtain ⟨schedule, rest, last⟩ := ih round.ready
        obtain ⟨cut, round⟩ := round.safe positive ready (safe ready)
        exact ⟨_, .step round rest, last⟩
    exact ⟨safe ready, ex.serial_rounds lawful init full rounds⟩

/-- **F4. Service starts.** A packet goes into service only at a ready token, and it is
    the one that the port's discipline names. It leaves only at its own completion. -/
theorem Execution.starts : ∀ f ∈ frames, ∃ a mark, f.parent = wire a mark ∧
    Starts image choice f.node a f.input f.result := by
  intro f mem
  obtain ⟨a, mark, _, eq, ret⟩ := (ex.serial.2.2.1 f mem).2.2.2.1
  exact ⟨a, mark, eq, lawful.starts ret.called.1⟩

/-- **F5. Any other order.** An order of the run's events in which each event comes after
    its cause, and each LP keeps its key order, can be executed. It ends in the
    run's result. -/
theorem Execution.reordered {order : List Event} (same : order.Perm (frames.map Frame.parent))
    (causes : ∀ f ∈ frames, ∀ child ∈ f.result.children, child ∈ order → AppearsBefore f.parent child order)
    (lps : ∀ a ∈ order, ∀ b ∈ order, a.target = b.target → a.key < b.key → AppearsBefore a b order) :
    ∃ result, ExecutionInOrder image (graph (pinned body cursor)) before order result ∧
      SameMachineResult image after result := by
  have safety := ex.replayable lawful
  have ⟨ids, oracle, _, targets, _, descriptors, _⟩ := safety
  have serial := ex.serial.1.1
  have once : order.Nodup := same.symm.nodup
    (executionInOrder_events_nodup image _ ids oracle targets descriptors before after _ ex.start.machine
      (canonicalSerialExecution_to_executionInOrder serial))
  have edge : ∀ {a b}, (a, b) ∈ frames.flatMap Frame.edges → a ∈ order ∧ (b ∈ order → AppearsBefore a b order) := by
    intro a b mem
    obtain ⟨f, inside, mem⟩ := List.mem_flatMap.mp mem
    obtain ⟨child, here, eq⟩ := List.mem_map.mp mem
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj eq
    exact ⟨same.mem_iff.mpr (List.mem_map_of_mem inside), causes f inside child here⟩
  have cause : ∀ {a b}, RecordedCausalBefore (frames.flatMap Frame.edges) a b → b ∈ order →
      a ∈ order ∧ AppearsBefore a b order := by
    intro a b chain
    induction chain with
    | direct one => exact fun mem => ⟨(edge one).1, (edge one).2 mem⟩
    | tail one _ ih => exact fun mem => ⟨(edge one).1, before_trans once ((edge one).2 (ih mem).1) (ih mem).2⟩
  refine canonicalSerial_reorder image _ safety _ before after _ order _ ex.start.machine serial
    ex.serial.2.2.2.1 ⟨same, fun a ma b mb required => ?_⟩
  rcases required with chain | ⟨lp, _, key⟩
  · exact (cause chain (same.mem_iff.mpr mb)).2
  · exact lps a (same.mem_iff.mpr ma) b (same.mem_iff.mpr mb) lp key

end Results

end DispatchProof
