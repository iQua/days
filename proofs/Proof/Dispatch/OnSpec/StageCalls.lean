import Proof.Dispatch.OnSpec.SelectiveSound
import Proof.Dispatch.OnSpec.StageWalk

/-! # Each call of a host keeps its senders in a good state, with stages

`Keeps'` says it for one step: `SendSide` and `Within` hold again, and no stage goes back to sleep. `sides_step` proves it for each call
of a host. Its premise `Unheard` says that the packet of the event is no feedback for a pair that sleeps. It is proved for each run in
`StageWaits`. The witness is in `StageWitness`. -/

namespace DispatchProof.OnSpec

open Aeneas Aeneas.Std Result RustTime DaysExecutor DispatchSpec EventProof FelProof FelProof.Live
open Model Completion SwitchArm HostArm Assembly

/-- **The state of a host with stages**: `SendSide`, `Within`, and the pairs with selective records are in a valid state. The first argument
    `true` of `Recovered` leaves the sets of the link open. -/
structure Sided (net : image.SimulationImage) (s₀ : image.HostState) (k : HostArm.Kept) : Prop where
  sides : SendSide net s₀ k.state.generators.val k.state.stages.val k.state.pfc
  within : Within k.state.stages.val
  pairs : Recovered true net k

/-- **What one step of a host keeps.** -/
structure Keeps' (net : image.SimulationImage) (s₀ : image.HostState) (k k' : HostArm.Kept) : Prop where
  sided : Sided net s₀ k'
  fewer : ∀ i, Dormant k'.state.stages.val i → Dormant k.state.stages.val i

/-- **The packet of the event is no feedback for a pair that sleeps.** -/
def Unheard (s₀ : image.HostState) (content : Sent) (a : Raw) (k : HostArm.Kept) : Prop :=
  ∀ packet, Brings content a packet → kindOf packet.kind = .feedback → ∀ (i : Nat) g, k.state.generators.val[i]? = some g →
    g.flow = packet.flow → ¬Sleeps s₀ k.state.stages.val i

variable {net : image.SimulationImage} {s₀ : image.HostState} {k k' : HostArm.Kept} {a : Raw}

theorem Keeps'.quiet (old : Sided net s₀ k) (gens : k'.state.generators = k.state.generators) (stages : k'.state.stages = k.state.stages)
    (link : k'.state.pfc = k.state.pfc) (records : k'.state.roce_selective = k.state.roce_selective) : Keeps' net s₀ k k' :=
  ⟨⟨by rw [gens, stages, link]; exact old.1, by rw [stages]; exact old.2, old.3.still _ gens records link⟩, fun _ => by rw [stages]; exact id⟩

/-- A step that changes no stage. -/
theorem Keeps'.moves (old : Sided net s₀ k) (sides : SendSide net s₀ k'.state.generators.val k.state.stages.val k'.state.pfc)
    (stages : k'.state.stages = k.state.stages) (pairs : Recovered true net k') : Keeps' net s₀ k k' :=
  ⟨⟨by rw [stages]; exact sides, by rw [stages]; exact old.2, pairs⟩, fun _ => by rw [stages]; exact id⟩

/-! ## The pairs with selective records -/

/-- The senders of a host keep their flows. -/
theorem OccursAt.fixed {net : image.SimulationImage} {slot : Nat} {k : HostArm.Kept} (now : OccursAt net slot k) {s₀ : image.HostState}
    (first : net.host_states.val[slot]? = some s₀) : k.state.generators.val.map fixedOf = s₀.generators.val.map fixedOf := by
  obtain ⟨x, s, still, host, state, _⟩ := now
  have same := congrArg (·[slot]?) still.fixed
  simp only [senders, List.getElem?_map, host, first, Option.map_some, Option.some.injEq] at same
  rw [state]; exact same

/-- No call changes the flow or the kind of a sender. -/
theorem OccursAt.fixed_at {net : image.SimulationImage} {slot : Nat} {k : HostArm.Kept} (now : OccursAt net slot k) {s₀ : image.HostState}
    (first : net.host_states.val[slot]? = some s₀) {i : Nat} {g : image.FlowGeneratorState} (at' : k.state.generators.val[i]? = some g) :
    ∃ g₀, s₀.generators.val[i]? = some g₀ ∧ fixedOf g₀ = fixedOf g := by
  have same := congrArg (·[i]?) (now.fixed first)
  simp only [List.getElem?_map, at', Option.map_some] at same
  exact Option.map_eq_some_iff.mp same.symm

/-- The queue pairs among `gens` are queue pairs of the image. -/
def Kinds (s₀ : image.HostState) (gens : List image.FlowGeneratorState) : Prop :=
  ∀ (i : Nat) g r, gens[i]? = some g → g.kind = .Roce r → ∃ g₀ r₀, s₀.generators.val[i]? = some g₀ ∧ g₀.kind = .Roce r₀

theorem OccursAt.kinds {slot : Nat} (now : OccursAt net slot k) (first : net.host_states.val[slot]? = some s₀) : Kinds s₀ k.state.generators.val := by
  intro i g r at' kind
  have same := congrArg (·[i]?) (now.fixed first)
  simp only [List.getElem?_map, at', Option.map_some] at same
  obtain ⟨g₀, at₀, eq⟩ := Option.map_eq_some_iff.mp same.symm
  obtain ⟨_, r₀, kind₀⟩ := fixed_pair eq.symm kind
  exact ⟨g₀, r₀, at₀, kind₀⟩

theorem Kinds.set {gens : List image.FlowGeneratorState} (old : Kinds s₀ gens) {p : Nat} {g g' : image.FlowGeneratorState} (at' : gens[p]? = some g)
    (step : ∀ r', g'.kind = .Roce r' → ∃ r, g.kind = .Roce r) : Kinds s₀ (gens.set p g') := by
  intro i h r there kind
  by_cases here : p = i
  · subst here
    rw [List.getElem?_set_self (List.getElem?_eq_some_iff.mp at').1] at there
    cases there
    obtain ⟨r1, is⟩ := step r kind
    exact old p g r1 at' is
  · rw [List.getElem?_set_ne here] at there
    exact old i h r there kind

/-- What `Recovered true` says: the records of the senders and of the receivers are valid. -/
theorem Recovered.valid (live : ∀ (i : Nat) g r s, k.state.generators.val[i]? = some g → g.kind = .Roce r →
      recordFor k.state.roce_selective g.flow = some s → SelectiveProof.Live g r s)
    (receivers : ∀ state, k.state.roce_selective = some state → ∀ p ∈ state.receivers.val, SelectiveProof.ReceiverInv p) : Recovered true net k :=
  ⟨live, fun off => absurd off (by simp), fun off => absurd off (by simp), receivers⟩

/-- **The queue pairs among `gens` are queue pairs of the image, and their records are valid.** -/
def PairsLive (s₀ : image.HostState) (sel : Option roce_selective.HostSelectiveRoceState) (gens : List image.FlowGeneratorState) : Prop :=
  ∀ (i : Nat) g r, gens[i]? = some g → g.kind = .Roce r → (∃ g₀ r₀, s₀.generators.val[i]? = some g₀ ∧ g₀.kind = .Roce r₀) ∧
    ∀ s, recordFor sel g.flow = some s → SelectiveProof.Live g r s

theorem PairsLive.set {sel : Option roce_selective.HostSelectiveRoceState} {gens : List image.FlowGeneratorState} (old : PairsLive s₀ sel gens) {p : Nat}
    {g g' : image.FlowGeneratorState} (at' : gens[p]? = some g) (step : ∀ r', g'.kind = .Roce r' → (∃ r, g.kind = .Roce r) ∧
      ∀ s, recordFor sel g'.flow = some s → SelectiveProof.Live g' r' s) : PairsLive s₀ sel (gens.set p g') := by
  intro i h r there kind
  by_cases here : p = i
  · subst here
    rw [List.getElem?_set_self (List.getElem?_eq_some_iff.mp at').1] at there
    cases there
    obtain ⟨⟨r1, is⟩, live⟩ := step r kind
    exact ⟨(old p g r1 at' is).1, live⟩
  · rw [List.getElem?_set_ne here] at there
    exact old i h r there kind

/-- **A pair with a record is in a valid state after its start**, because it slept until then. -/
theorem Launches.lives {node : event.NodeId} {now next : U64} {sel : Option roce_selective.HostSelectiveRoceState} {g : image.FlowGeneratorState}
    {s : image.CollectiveStage} {port port' : TcpBurst.Port} {m : Begun} (launch : Launches net node now sel g s next port m port')
    (old : ∀ r, g.kind = .Roce r → Asleep g r ∧ ∀ s, recordFor sel g.flow = some s → SelectiveProof.Live g r s) :
    ∀ r', m.sender.kind = .Roce r' → (∃ r, g.kind = .Roce r) ∧ ∀ s, recordFor sel m.sender.flow = some s → SelectiveProof.Live m.sender r' s := by
  intro r' kind'
  cases launch with
  | timer is => exact absurd is (by rw [show g.kind = _ from kind']; simp [StageProof.classify])
  | pair kind plain =>
    refine ⟨⟨_, kind⟩, fun s look => ?_⟩
    rw [show recordFor sel (StageProof.anchored g _ now).flow = none from (looks_record plain).1] at look
    cases look
  | @selective q record status kind own reads =>
    refine ⟨⟨_, kind⟩, fun s look => ?_⟩
    obtain ⟨still, live⟩ := old q kind
    have live := live s look
    cases kind'
    have facts := live.valid.inv.facts
    exact ⟨⟨SelectiveProof.facts_iff.mpr { facts with }, live.valid.cursor, fun waits => absurd (still.parked.symm.trans waits) (by simp)⟩,
      live.ready.follows rfl rfl rfl live.ready.alpha live.ready.dormant live.ready.fixed⟩
  | hpcc | window => cases kind'

/-- **The counts and the starts of one event** keep the pairs with records in a valid state. -/
theorem PairsLive.feeds {node : event.NodeId} {now : U64} {sel : Option roce_selective.HostSelectiveRoceState} {side flow step} {t t' : Tables}
    {ms : List Begun} {link : Option image.HostPfcState} (all : Feeds net node now sel side flow step t ms t')
    (plain : ∀ flow, Bare s₀.roce_selective flow → Bare sel flow) (sides : SendSide net s₀ t.senders t.stages link) (within : Within t.stages)
    (old : PairsLive s₀ sel t.senders) : PairsLive s₀ sel t'.senders := by
  obtain ⟨stages, counts, starts⟩ := all
  have mid := sides.fewer (stages' := stages) fun _ => counts.dormant
  rcases starts with ⟨_, _, rfl⟩ | starts
  · exact old
  have launched : ∀ {t t' : Tables} {ms}, Launched net node now sel t ms t' → SendSide net s₀ t.senders t.stages link → Within t.stages →
      PairsLive s₀ sel t.senders → PairsLive s₀ sel t'.senders := by
    intro t t' ms all
    induction all with
    | done => exact fun _ _ old => old
    | more first sender stage launch rest ih =>
      intro sides within old
      obtain ⟨mid, counts⟩ := SendSide.launch launch sender stage (first.off stage) plain sides within
      refine ih mid counts (old.set sender (launch.lives fun r kind => ?_))
      obtain ⟨⟨g₀, r₀, at₀, kind₀⟩, live⟩ := old _ _ r sender kind
      exact ⟨(sides.asleep _ _ ⟨⟨_, stage, first.off stage⟩, g₀, at₀, .inl ⟨r₀, kind₀⟩⟩ sender).roce kind, live⟩
  exact launched starts mid (counts.within within) old

/-! ## The steps of senders that are no queue pairs -/

theorem constant_plain {a : Raw} {d : image.PacketDescriptor} {g g' : image.FlowGeneratorState} {next next' nodes stop : U64} {o}
    (run : scalar.source.constant a.target nodes stop a d g next = ok (.Ok o, g', next')) : ¬QueuePair g := by
  have all : Sizes.Holds (scalar.source.constant a.target nodes stop a d g next) fun res => ∀ t, res.1 = .Ok t → ¬QueuePair g := by
    unfold scalar.source.constant
    unwind
    all_goals intro o eq
    all_goals first
      | (simp at eq; done)
      | (rintro (⟨_, is⟩ | ⟨_, is⟩) <;> simp_all; done)
  exact all _ run _ rfl

theorem timeout_flow {node : event.NodeId} {a : Raw} {g g' : image.FlowGeneratorState} {hit}
    (run : scalar.tcp.timeout g node a = ok (some hit, g')) : hit.1 = g.flow ∧ ∃ t, g.kind = .Tcp t := by
  have all : Sizes.Holds (scalar.tcp.timeout g node a) fun res => ∀ hit, res.1 = some hit → hit.1 = g.flow ∧ ∃ t, g.kind = .Tcp t := by
    unfold scalar.tcp.timeout
    unwind
    all_goals intro o eq
    all_goals first
      | (simp at eq; done)
      | (cases eq; exact ⟨rfl, _, ‹_›⟩)
  exact all _ run _ rfl

theorem prepared_source {source : scalar.tcp.Source} {g g' : image.FlowGeneratorState} {next next' sourced sourced' : U64} {choice fill reserved plan}
    (run : scalar.tcp.prepare source g next sourced choice fill reserved = ok (.Ok plan, g', next', sourced')) : ¬QueuePair g := by
  have all : Sizes.Holds (scalar.tcp.prepare source g next sourced choice fill reserved) fun res => ∀ t, res.1 = .Ok t → ¬QueuePair g := by
    unfold scalar.tcp.prepare
    unwind
    all_goals intro o eq
    all_goals first
      | (simp at eq; done)
      | (rintro (⟨_, is⟩ | ⟨_, is⟩) <;> simp_all; done)
  exact all _ run _ rfl

theorem initial_source {node : event.NodeId} {now : U64} {d header} {g g' : image.FlowGeneratorState} {sourced sourced' : U64}
    (run : scalar.tcp.initial node now d header g sourced = ok (.Ok (), g', sourced')) : ¬QueuePair g := by
  have all : Sizes.Holds (scalar.tcp.initial node now d header g sourced) fun res => ∀ t, res.1 = .Ok t → ¬QueuePair g := by
    unfold scalar.tcp.initial
    unwind
    all_goals intro o eq
    all_goals first
      | (simp at eq; done)
      | (rintro (⟨_, is⟩ | ⟨_, is⟩) <;> simp_all; done)
  exact all _ run _ rfl

theorem heard_source {DCTCP : Bool} {node : event.NodeId} {key : event.EventKey} {flow : event.FlowId} {h : scalar.tcp.Ack} {full : Bool}
    {g g' : image.FlowGeneratorState} {note} (run : scalar.tcp.feedback DCTCP node key flow h full g = ok (.Ok note, g')) : ¬QueuePair g := by
  unfold scalar.tcp.feedback at run
  rintro (⟨_, kind⟩ | ⟨_, kind⟩) <;> simp [kind] at run

/-- The calls for the other sources and for DCQCN refuse a queue pair. -/
theorem pair_sourceless {a : Raw} {d : image.PacketDescriptor} {g g' : image.FlowGeneratorState} {next sourced seq total : U64}
    {o : SourceTick.Decision} {source : scalar.TickSource} (step : SourceSteps net a d g next sourced o g' seq total source) : ¬QueuePair g := by
  rintro (⟨_, kind⟩ | ⟨q, kind⟩)
  · exact sourceless kind step
  cases source with
  | Compute => exact step.elim
  | Dcqcn =>
    obtain ⟨count, t, _, step, _⟩ := step
    have all : Sizes.Holds (scalar.dcqcn.tick a.target count net.stop_time_ns false a d g next sourced none)
        fun res => ∀ t, res.1 = .Ok t → False := by
      unfold scalar.dcqcn.tick
      simp only [kind]
      unwind
      all_goals intro t eq; simp at eq
    exact all _ step _ rfl
  | Rate =>
    obtain ⟨count, t, _, step, _⟩ := step
    have all : Sizes.Holds (scalar.source.rate a.target count net.stop_time_ns a d g next sourced)
        fun res => ∀ t, res.1 = .Ok t → False := by
      unfold scalar.source.rate
      simp only [kind]
      unwind
      intro t eq; simp at eq
    exact all _ step _ rfl

/-- **Steps of senders that are no queue pairs.** -/
theorem SendSide.others {gens gens' : List image.FlowGeneratorState} {stages link} (old : SendSide net s₀ gens stages link)
    (path : Path (fun g g' => ¬QueuePair g ∧ ∀ g₀, Sound net s₀ g₀ g → Sound net s₀ g₀ g') gens gens') : SendSide net s₀ gens' stages link := by
  have sizes : gens.length = gens'.length := List.Forall₂.length_eq path
  have each : ∀ (i : Nat) (h : i < gens.length) (h' : i < gens'.length),
      Relation.ReflTransGen (fun g g' => ¬QueuePair g ∧ ∀ g₀, Sound net s₀ g₀ g → Sound net s₀ g₀ g') gens[i] gens'[i] := fun i h h' => by
    have := (List.forall₂_iff_get.mp path).2 i h h'
    simpa only [List.get_eq_getElem] using this
  have steps : ∀ {g g' : image.FlowGeneratorState}, Relation.ReflTransGen (fun g g' => ¬QueuePair g ∧ ∀ g₀, Sound net s₀ g₀ g → Sound net s₀ g₀ g') g g' →
      ∀ g₀, Sound net s₀ g₀ g → Sound net s₀ g₀ g' := fun all g₀ => by
    induction all with
    | refl => exact id
    | tail _ last ih => exact last.2 g₀ ∘ ih
  refine ⟨List.forall₂_iff_get.mpr ⟨old.sound.length_eq.trans sizes, fun i one two => ?_⟩, fun i h sleeps there => ?_, old.order, old.parks⟩
  · have before := (List.forall₂_iff_get.mp old.sound).2 i one (sizes ▸ two)
    simp only [List.get_eq_getElem] at before ⊢
    exact steps (each i (sizes ▸ two) two) _ before
  · obtain ⟨inside, rfl⟩ := List.getElem?_eq_some_iff.mp there
    have inside' : i < gens.length := sizes ▸ inside
    have was := List.getElem?_eq_getElem inside'
    have all := each i inside' inside
    have pair := (old.asleep i _ sleeps was).pair
    rcases Relation.ReflTransGen.cases_head all with eq | ⟨_, step, _⟩
    · rw [← eq]; exact old.asleep i _ sleeps was
    · exact absurd pair step.1

/-- The reaction of a pair to feedback keeps its flow and its kind. -/
theorem _root_.DispatchProof.HostArm.Reacts.fixed {node : event.NodeId} {stop : U64} {cls : U8} {packet : image.PacketDescriptor}
    {header : image.RoceAckHeader} {nack : Bool} {pfc : Option image.HostPfcState} {position : Usize} {g : image.FlowGeneratorState}
    {out : HostArm.Reaction} (step : HostArm.Reacts node stop cls packet header nack pfc position g a out) :
    out.generator.flow = g.flow ∧ out.generator.kind = .Roce out.sender := by
  obtain ⟨r, g1, g2, una, answer, _, note, react, _, link, _⟩ := step
  refine ⟨(respond_quiet link).2.2.trans ((feedback_keeps react).1.flow.trans ?_), (respond_ended link).kind⟩
  unfold scalar.qp.note_feedback at note
  obtain ⟨_, _, note⟩ := bound note
  obtain ⟨_, _, note⟩ := bound note
  obtain ⟨cf, _, note⟩ := bound note
  cases cf with
  | Continue _ => cases same note; rfl
  | Break _ => obtain ⟨_, _, note⟩ := bound note; cases same note; rfl

/-- To write the HPCC history of a flow back does not touch the sets of the link. -/
theorem history_sets {link : Option image.HostPfcState} {flow : event.FlowId} {history back}
    (run : scalar.host.hpcc_history link flow = ok (some history, back)) (h) :
    ∀ l', back (some h) = some l' → ∃ l, link = some l ∧ l'.pause_parked = l.pause_parked ∧ l'.paused_by_controller = l.paused_by_controller := by
  unfold scalar.host.hpcc_history at run
  rcases link with _ | ⟨a, b, _ | (_ | _ | _)⟩
  all_goals simp only [image.HostPfcState.hpcc_state_mut, bind_ok] at run
  all_goals first
    | (cases (Prod.mk.inj (same run)).1; done)
    | (obtain ⟨o, find, run⟩ := bound run
       cases o with
       | none => cases (Prod.mk.inj (same run)).1
       | some position =>
         obtain ⟨⟨entry, put⟩, take, run⟩ := bound run
         cases same run
         intro l' is
         cases is
         exact ⟨_, rfl, rfl, rfl⟩)

/-- To write it back adds no pair to a set. -/
theorem history_link {link : Option image.HostPfcState} {flow : event.FlowId} {history back}
    (run : scalar.host.hpcc_history link flow = ok (some history, back)) (h) : ∀ l', back (some h) = some l' → ∃ l, link = some l ∧
      (Ordered8 l.pause_parked → Ordered8 l'.pause_parked) ∧ ∀ w' ∈ l'.pause_parked.val, ∀ i ∈ members w', ∃ w ∈ l.pause_parked.val, i ∈ members w := by
  intro l' is
  obtain ⟨l, was, parked, _⟩ := history_sets run h l' is
  exact ⟨l, was, by rw [parked]; exact _root_.id, fun w mem i inside => ⟨w, parked ▸ mem, inside⟩⟩

/-- **A pair that sleeps has no tick**, because its pacer is off. -/
theorem Asleep.ticks {HPCC : Bool} {g g' : image.FlowGeneratorState} {r : image.RoceGenerator} (still : Asleep g r) (kind : g.kind = .Roce r)
    {found : Option roce_selective.RoceSelectiveSenderState} {flow : event.FlowId} {position : Usize} {count next sourced next' sourced' : U64}
    {pfc pfc' : Option image.HostPfcState} {sel sel' : Option roce_selective.HostSelectiveRoceState} {rows rows' : scalar.host.RoceRows}
    {step : scalar.host.pair.Tick}
    (run : scalar.host.pair.tick (transportOf g.kind found.isSome) HPCC
      { network := net, full := false, node := a.target, node_count := count, parent := a, flow := flow, position := position }
      g next sourced pfc sel rows = ok (.Ok step, g', next', sourced', pfc', sel', rows')) : False := by
  suffices scalar.pfc.host.armed a flow g = ok (.Ok ()) from absurd (still.armed.symm.trans (armed_tick kind this).tick) (by simp)
  rw [kind] at run
  cases found with
  | none =>
    change scalar.host.pair.tick scalar.host.pair.GO_BACK_N _ _ _ _ _ _ _ _ = _ at run
    unfold scalar.host.pair.tick at run
    rw [ite_eq_left rfl] at run
    obtain ⟨⟨_, _, _, _, _, _⟩, run, done⟩ := bound run
    cases same done
    obtain ⟨_, _, _, _, _, armed, _⟩ := PairTick.go_back_n_ticked run
    exact armed
  | some s =>
    change scalar.host.pair.tick scalar.host.pair.SELECTIVE _ _ _ _ _ _ _ _ = _ at run
    unfold scalar.host.pair.tick at run
    rw [ite_eq_right (by simp [scalar.host.pair.SELECTIVE, scalar.host.pair.GO_BACK_N]), ite_eq_left (by rfl)] at run
    unfold scalar.host.pair.selective_repeat at run
    dsimp only at run
    obtain ⟨o, armed, run⟩ := bound run
    cases o with
    | Err e => simp [core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at run
    | Ok u => exact armed

/-- **A pair that sleeps has no timeout**, because no byte of it is in flight. -/
theorem Asleep.expires {g : image.FlowGeneratorState} {r : image.RoceGenerator} (still : Asleep g r) (kind : g.kind = .Roce r)
    {flow : event.FlowId} {pfc : Option image.HostPfcState} {sel : Option roce_selective.HostSelectiveRoceState} {position : Usize} {new : Renewal}
    (own : g.flow = flow) (live : ∀ s, recordFor sel g.flow = some s → SelectiveProof.Live g r s)
    (step : anyQp net flow pfc sel position g a (some new)) : False := by
  have sent := still.sent
  rcases step with ⟨_, r', kind', live', _⟩ | ⟨r', s, back, kind', found, due, _⟩ | step | step
  · cases kind.symm.trans kind'
    rw [RoceProof.live_timeout_refines] at live'
    have := ((RoceProof.expires_iff g r a).mp (same live')).2.2.1
    omega
  · cases kind.symm.trans kind'
    subst own
    have facts := (live s (recordFor_some found)).valid.inv.facts
    rw [SelectiveProof.live_selective_timeout_refines (g := g), ok.injEq] at due
    simp only [SelectiveSpec.liveTimeout, SelectiveProof.selectiveSenderState, Bool.and_eq_true, decide_eq_true_eq] at due
    have less : s.una_ord.val < s.high_ord.val := of_decide_eq_true due.1.1.1.2
    have first := SelectiveProof.frontier_mul_lt_total facts.mtu (Nat.lt_of_lt_of_le less facts.high)
    have more := Nat.mul_le_mul_right r.pacer.mtu_bytes.val (Nat.succ_le_of_lt less)
    have mtu := facts.mtu
    rw [facts.bytes, facts.next, facts.una] at sent
    unfold SelectiveSpec.frontierBytes at sent
    rw [Nat.succ_mul] at more
    omega
  all_goals
    obtain ⟨_, kind', _⟩ := step
    cases kind.symm.trans kind'

/-- **A queue pair that has done nothing has no tick.** -/
theorem Unsent.ticks {HPCC : Bool} {g g' : image.FlowGeneratorState} (still : Unsent g) {found : Option roce_selective.RoceSelectiveSenderState}
    {flow : event.FlowId} {position : Usize} {count next sourced next' sourced' : U64} {pfc pfc' : Option image.HostPfcState}
    {sel sel' : Option roce_selective.HostSelectiveRoceState} {rows rows' : scalar.host.RoceRows} {step : scalar.host.pair.Tick}
    (run : scalar.host.pair.tick (transportOf g.kind found.isSome) HPCC
      { network := net, full := false, node := a.target, node_count := count, parent := a, flow := flow, position := position }
      g next sourced pfc sel rows = ok (.Ok step, g', next', sourced', pfc', sel', rows')) : False := by
  rcases still with ⟨r, kind, still⟩ | ⟨q, kind, still⟩
  · exact still.ticks kind run
  · rw [transport_hpcc kind, tick_hpcc] at run
    obtain ⟨⟨_, _, _, _, _⟩, run, done⟩ := bound run
    unfold scalar.host.pair.hpcc at run
    simp only [kind, still.flags.1, Bool.false_eq_true, ite_false] at run
    obtain ⟨_, _, run⟩ := bound run
    cases same run
    cases same done

/-- **A queue pair that has done nothing has no timeout.** -/
theorem Unsent.expires {g : image.FlowGeneratorState} (still : Unsent g) {flow : event.FlowId} {pfc : Option image.HostPfcState}
    {sel : Option roce_selective.HostSelectiveRoceState} {position : Usize} {new : Renewal} (own : g.flow = flow)
    (live : ∀ r s, g.kind = .Roce r → recordFor sel g.flow = some s → SelectiveProof.Live g r s)
    (step : anyQp net flow pfc sel position g a (some new)) : False := by
  rcases still with ⟨r, kind, still⟩ | ⟨q, kind, still⟩
  · exact still.expires kind own (fun s => live r s kind) step
  · rcases step with ⟨_, _, kind', _⟩ | ⟨_, _, _, kind', _⟩ | ⟨_, kind', due, _⟩ | ⟨_, kind', _⟩ <;> cases kind.symm.trans kind'
    have dead := ((HpccProof.live_spec (history := []) due).mp rfl).1
    have sent := still.sent
    change (if _ then _ else _) = _ at dead
    split at dead
    · omega
    · cases dead

/-- **The pairs at `ps` start again.** None of them sleeps. -/
theorem SendSide.awakened {One : image.FlowGeneratorState → Option (event.PayloadId × U64) → image.FlowGeneratorState → Prop}
    {ps : List Usize} {gens gens' : List image.FlowGeneratorState} {ts} {stages link} (all : Awakens One ps gens gens' ts)
    (one : ∀ {g o g'}, One g o g' → ∀ g₀, Sound net s₀ g₀ g → Sound net s₀ g₀ g') (awake : ∀ p ∈ ps, ¬Sleeps s₀ stages p.val)
    (old : SendSide net s₀ gens stages link) : SendSide net s₀ gens' stages link := by
  induction all with
  | done => exact old
  | more at' step _ ih =>
    exact ih (fun p mem => awake p (List.mem_cons_of_mem _ mem)) (old.one at' (one step) (awake _ (List.mem_cons_self ..)) (.rests _ _))

section
variable {HPCC : Bool} {content : Sent} {carried : Carried} {slot : Nat} {input : RoleState Rows .host} {plan : Plan HostArm.Kept}
  {timer : Option ArmedTimer}

/-- **A pacing tick keeps the pairs with records in a valid state.** -/
theorem Recovered.ticks (now : OccursAt net slot input.privateState.rest) (one : OneSender net)
    (flowed : ∀ s ∈ net.host_states.val, ∀ g ∈ s.generators.val, ∃ f, flowOf net g.flow = some f)
    (first : net.host_states.val[slot]? = some s₀) (old : Sided net s₀ input.privateState.rest)
    {found : Option roce_selective.RoceSelectiveSenderState} {flow : event.FlowId} {position : Usize} {count next sourced : U64}
    {g g' : image.FlowGeneratorState} {pfc : Option image.HostPfcState} {sel : Option roce_selective.HostSelectiveRoceState}
    {step : scalar.host.pair.Tick} (at' : input.privateState.rest.state.generators.val[position.val]? = some g) (own : g.flow = flow)
    (which : scalar.selective.find_sender input.privateState.rest.state.roce_selective flow = ok found)
    (run : scalar.host.pair.tick (transportOf g.kind found.isSome) HPCC
      { network := net, full := false, node := a.target, node_count := count, parent := a, flow := flow, position := position }
      g input.privateState.rest.state.next_payload_seq input.privateState.rest.state.sourced_packets input.privateState.rest.state.pfc
      input.privateState.rest.state.roce_selective ⟨none, none⟩ = ok (.Ok step, g', next, sourced, pfc, sel, ⟨none, none⟩))
    {k' : HostArm.Kept} (gens : k'.state.generators = input.privateState.rest.state.generators.set position g')
    (records : k'.state.roce_selective = sel) : Recovered true net k' := by
  have mem := List.mem_of_getElem? at'
  have single := now.single one
  have other := fun is bare => old.3.other single k' position g g' at' gens is (fun off => absurd off (by simp)) bare
  obtain ⟨fixed, _⟩ := tick_keeps own which (now.occurs.counted g mem) run
  by_cases hpcc : ∃ q, g.kind = .Hpcc q
  · obtain ⟨q, kind⟩ := hpcc
    rw [transport_hpcc kind, tick_hpcc] at run
    obtain ⟨⟨_, _, _, _, _⟩, _, eq⟩ := bound run
    cases same eq
    exact other records fun r' is => by obtain ⟨_, _, is⟩ := fixed_pair fixed is; cases kind.symm.trans is
  by_cases swift : ∃ q, g.kind = .Swift q
  · obtain ⟨q, kind⟩ := swift
    rw [transport_swift kind, tick_swift] at run
    obtain ⟨⟨_, _, _, _, _, _⟩, _, eq⟩ := bound run
    cases same eq
    exact other records fun r' is => by obtain ⟨_, _, is⟩ := fixed_pair fixed is; cases kind.symm.trans is
  rw [transport_other hpcc swift] at run
  unfold scalar.host.pair.tick at run
  obtain ⟨record, _, borrow⟩ := looks_record which
  cases found with
  | none =>
    rw [ite_eq_left (by rfl)] at run
    obtain ⟨⟨_, _, _, _, _, _⟩, _, eq⟩ := bound run
    cases same eq
    have flow : g'.flow = _ := (congrArg Prod.fst fixed).trans own
    exact other records fun r' _ => by rw [flow]; exact record
  | some s =>
    rw [ite_eq_right (by simp [protocolOf, scalar.host.pair.SELECTIVE, scalar.host.pair.GO_BACK_N]), ite_eq_left (by rfl)] at run
    obtain ⟨cls, class'⟩ := sender_class flowed (id := 0) (input := input) (fun s₁ first' => by
      cases first.symm.trans first'; exact old.1.sound) now at'
    by_cases pair : ∃ r, g.kind = .Roce r
    · obtain ⟨_, kind⟩ := pair
      have := Recovers.ticks old.3 at' single (own ▸ class') own kind fixed trivial borrow run
      refine .put gens ?_
      rw [records]
      exact ⟨this.live, fun off => absurd off (by simp), fun off => absurd off (by simp), this.receivers⟩
    · obtain ⟨_, _, _, _, _, kind, _⟩ := DispatchProof.PairTick.selective_repeat_keeps run
      exact absurd ⟨_, kind⟩ pair

/-- **The counts and the starts after the step `first`** of the protocol, which changes no stage. -/
theorem Keeps'.fed {k : HostArm.Kept} {first : Plan HostArm.Kept} {i : stage_index.HostStageSlot} {c : Board} {ms : List Begun} {sel side flow step}
    (old : Sided net s₀ k) (sides : SendSide net s₀ first.rest.state.generators.val k.state.stages.val first.rest.state.pfc)
    (stages : first.rest.state.stages = k.state.stages) (plain : ∀ flow, Bare s₀.roce_selective flow → Bare sel flow)
    (pairs : Recovered true net first.rest) (kinds : Kinds s₀ first.rest.state.generators.val) (records : first.rest.state.roce_selective = sel)
    (feeds : Feeds net a.target a.key.time_ns sel side flow step (tablesOf (boardAfter input first i)) ms (tablesOf c)) :
    Keeps' net s₀ k (withStarts first i c ms).rest := by
  have sides1 : SendSide net s₀ (tablesOf (boardAfter input first i)).senders (tablesOf (boardAfter input first i)).stages first.rest.state.pfc := by
    change SendSide net s₀ first.rest.state.generators.val first.rest.state.stages.val _; rw [stages]; exact sides
  have within1 : Within (tablesOf (boardAfter input first i)).stages := by change Within first.rest.state.stages.val; rw [stages]; exact old.2
  obtain ⟨one, two, three⟩ := SendSide.feeds (link := first.rest.state.pfc) feeds plain sides1 within1
  subst records
  have live := PairsLive.feeds feeds plain sides1 within1 fun i g r at' kind => ⟨kinds i g r at' kind, fun s => pairs.live i g r s at' kind⟩
  refine ⟨⟨one, two, .valid (fun i g r s at' kind => (live i g r at' kind).2 s) pairs.receivers⟩, fun i d => ?_⟩
  have := three i d
  change Dormant first.rest.state.stages.val i at this
  rwa [stages] at this

/-- **What the feedback of a pair does to the tables**: its own sender moved from `g` to `g'`. If the flow has ended, its end counts and
    stages start. -/
theorem follows_feeds {first : Plan HostArm.Kept} {i : stage_index.HostStageSlot} {c : Board} {ms : List Begun} {sel ended} {packet : image.PacketDescriptor}
    {position : Usize} {g g' : image.FlowGeneratorState} (now : OccursAt net slot input.privateState.rest) (one : OneSender net) (joined : Joined net)
    (index : input.privateState.rest.index = some i)
    (found : stage_index.HostStageIndex.first_generator i.index packet.flow = ok (some position, i.index))
    (at' : input.privateState.rest.state.generators.val[position.val]? = some g) (flow : g'.flow = g.flow) (other : ∀ t, g'.kind ≠ .Tcp t)
    (gens : first.rest.state.generators = input.privateState.rest.state.generators.set position g')
    (within : Within input.privateState.rest.state.stages.val)
    (stages : first.rest.state.stages = input.privateState.rest.state.stages)
    (starts : PairFollows net a.target a.key.time_ns sel ended packet (boardAfter input first i) ms c) :
    ended = none ∧ ms = [] ∧ c = boardAfter input first i ∨
      ended ≠ none ∧ Feeds net a.target a.key.time_ns sel (·.local) packet.flow .completed (tablesOf (boardAfter input first i)) ms (tablesOf c) := by
  have list : first.rest.state.generators.val = input.privateState.rest.state.generators.val.set position.val g' := by
    rw [gens, alloc.vec.Vec.set_val_eq]
  have H : Hosted net (boardAfter input first i) := by
    refine (now.hosted one joined index (portAfter input first)).reflowed stages rfl rfl ?_ fun h mem => ?_
    · change first.rest.state.generators.val.map _ = input.privateState.rest.state.generators.val.map _
      rw [list, List.map_set, flow]
      refine List.ext_getElem? fun j => ?_
      by_cases eq : position.val = j
      · subst eq; obtain ⟨inside, value⟩ := List.getElem?_eq_some_iff.mp at'; simp [inside, value]
      · rw [List.getElem?_set_ne eq]
    · change h ∈ first.rest.state.generators.val at mem
      rw [list] at mem
      rcases List.mem_or_eq_of_mem_set mem with was | rfl
      · exact (now.occurs.counted h was).windowed
      · exact fun t is => absurd is (other t)
  have here : (boardAfter input first i).senders.val[position.val]? = some g' := by
    change first.rest.state.generators.val[position.val]? = _
    rw [list, List.getElem?_set_self (List.getElem?_eq_some_iff.mp at').1]
  exact starts.feeds H rfl (by change Within first.rest.state.stages.val; rw [stages]; exact within) found here
    (flow.trans (now.occurs.named index found at'))

/-- The senders stay in a good state through it. -/
theorem Keeps'.follows {first : Plan HostArm.Kept} {i : stage_index.HostStageSlot} {c : Board} {ms : List Begun} {sel ended} {packet : image.PacketDescriptor}
    {position : Usize} {g g' : image.FlowGeneratorState} (now : OccursAt net slot input.privateState.rest) (one : OneSender net) (joined : Joined net)
    (index : input.privateState.rest.index = some i)
    (found : stage_index.HostStageIndex.first_generator i.index packet.flow = ok (some position, i.index))
    (at' : input.privateState.rest.state.generators.val[position.val]? = some g) (flow : g'.flow = g.flow) (other : ∀ t, g'.kind ≠ .Tcp t)
    (gens : first.rest.state.generators = input.privateState.rest.state.generators.set position g')
    (old : Sided net s₀ input.privateState.rest)
    (sides : SendSide net s₀ (input.privateState.rest.state.generators.val.set position.val g') input.privateState.rest.state.stages.val first.rest.state.pfc)
    (stages : first.rest.state.stages = input.privateState.rest.state.stages) (plain : ∀ flow, Bare s₀.roce_selective flow → Bare sel flow)
    (pairs : Recovered true net first.rest) (kinds : Kinds s₀ first.rest.state.generators.val) (records : first.rest.state.roce_selective = sel)
    (starts : PairFollows net a.target a.key.time_ns sel ended packet (boardAfter input first i) ms c) :
    Keeps' net s₀ input.privateState.rest (withStarts first i c ms).rest := by
  have sides : SendSide net s₀ first.rest.state.generators.val input.privateState.rest.state.stages.val first.rest.state.pfc := by
    rw [gens, alloc.vec.Vec.set_val_eq]; exact sides
  rcases follows_feeds now one joined index found at' flow other gens old.2 stages starts with ⟨_, rfl, rfl⟩ | ⟨_, feeds⟩
  · exact .moves old sides stages (pairs.still _ rfl rfl rfl)
  · exact .fed old sides stages plain pairs kinds records feeds

/-- **What the shared handler of an arriving packet keeps.** -/
theorem SendSide.replies (now : OccursAt net slot input.privateState.rest) (one : OneSender net) (joined : Joined net) (all : Controlled net)
    (told : Told net content a) (separate : Edges.Separate net) (first : net.host_states.val[slot]? = some s₀)
    (time : a.key.time_ns.val ≤ net.stop_time_ns.val) (quiet : Unheard s₀ content a input.privateState.rest) (old : Sided net s₀ input.privateState.rest)
    (does : hostReplies HPCC content carried .host input a plan timer) : Keeps' net s₀ input.privateState.rest plan.rest := by
  have own' := now.occurs.image
  have counted := now.occurs.counted
  have plain : ∀ flow, Bare s₀.roce_selective flow → Bare input.privateState.rest.state.roce_selective flow :=
    fun _ => bare_same (now.recorded first)
  have sounds : ∀ {g g' g₀}, Moved HPCC (flattened input.privateState.rest) a g g' → Sound net s₀ g₀ g → Sound net s₀ g₀ g' :=
    fun move => move.sounds own' counted plain time
  have awake : ∀ {packet} {i : Nat} {g}, Brings content a packet → kindOf packet.kind = .feedback →
      input.privateState.rest.state.generators.val[i]? = some g → g.flow = packet.flow → ¬Sleeps s₀ input.privateState.rest.state.stages.val i :=
    fun brings kind at' flow => quiet _ brings kind _ _ at' flow
  have single := now.single one
  have kinds := now.kinds first
  have moves := fun k' path records => old.3.moves k' path records fun off => absurd off (by simp)
  have other := fun k' position g g' at' gens records => old.3.other single k' position g g' at' gens records fun off => absurd off (by simp)
  obtain ⟨kind, does⟩ := does
  cases kind with
  | plain => obtain ⟨_, _, _, _, _, _, rfl, _⟩ := does; exact .quiet old rfl rfl rfl rfl
  | dcqcn =>
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, rfl, _⟩ := does; exact .quiet old rfl rfl rfl rfl
  | tcpData =>
    obtain ⟨packet, header, i, advance, first, ms, c, takes, arrived, rfl⟩ := does
    rw [own'] at arrived
    have ⟨index, stages, senders, link, records⟩ : input.privateState.rest.index = some i ∧ first.rest.state.stages = input.privateState.rest.state.stages ∧
        first.rest.state.generators = input.privateState.rest.state.generators ∧ first.rest.state.pfc = input.privateState.rest.state.pfc ∧
        first.rest.state.roce_selective = input.privateState.rest.state.roce_selective := by
      cases takes with | takes _ _ _ index => exact ⟨index, rfl, rfl, rfl, rfl⟩
    exact .fed old (by rw [senders, link]; exact old.1) stages plain (old.3.still _ senders records link) (by rw [senders]; exact kinds) records
      (arrived.feeds (hosted_after now one joined index senders stages) rfl)
  | tcpAck =>
    obtain ⟨packet, header, i, gs, note, first, b, ms, c, credits, counts, starts, rfl⟩ := does
    obtain ⟨sides, stages, index, later, pairs, kinds, records⟩ : SendSide net s₀ first.rest.state.generators.val input.privateState.rest.state.stages.val
          first.rest.state.pfc ∧
        first.rest.state.stages = input.privateState.rest.state.stages ∧ first.rest.index = some i ∧ first.join.later = [] ∧
        Recovered true net first.rest ∧ Kinds s₀ first.rest.state.generators.val ∧
        first.rest.state.roce_selective = input.privateState.rest.state.roce_selective := by
      cases credits with
      | rests hears _ =>
        refine ⟨old.1.others (Path.at hears.sender ⟨heard_source hears.step, fun _ => sounds (.tcpAck hears.route hears.step)⟩), rfl, hears.index, rfl,
          moves _ (Path.at hears.sender (.none (heard_apart hears.step).1)) rfl, ?_, rfl⟩
        change Kinds s₀ (input.privateState.rest.state.generators.set _ _).val
        rw [alloc.vec.Vec.set_val_eq]
        exact kinds.set hears.sender fun r is => absurd is ((heard_apart hears.step).1 r)
      | sends hears _ _ _ prepares =>
        have mid : ∀ x, (input.privateState.rest.state.generators.set _ x).val[_]? = some x := fun x => by
          rw [alloc.vec.Vec.set_val_eq]; exact List.getElem?_set_self (List.getElem?_eq_some_iff.mp hears.sender).1
        refine ⟨old.1.others ((Path.at hears.sender ⟨heard_source hears.step, fun _ => sounds (.tcpAck hears.route hears.step)⟩).trans
          (Path.at (mid _) ⟨prepared_source prepares, fun _ => sounds (.tcpSend prepares)⟩)), rfl, hears.index, rfl,
          moves _ ((Path.at hears.sender (.none (heard_apart hears.step).1)).trans (Path.at (mid _) (.none (prepared_apart prepares).1))) rfl, ?_, rfl⟩
        have next := kinds.set hears.sender fun r is => absurd is ((heard_apart hears.step).1 r)
        have mid := mid
        change Kinds s₀ ((input.privateState.rest.state.generators.set _ _).set _ _).val
        rw [alloc.vec.Vec.set_val_eq]
        rw [← alloc.vec.Vec.set_val_eq] at next
        exact next.set (mid _) fun r is => absurd is ((prepared_apart prepares).1 r)
    by_cases last : lastAck note header = none
    · obtain rfl := unstaged_step (.inl last) counts
      have quiet : withStarts first i c ms = first := by
        obtain ⟨rfl, rfl⟩ := unstaged_ensues rfl starts
        refine Eq.trans ?_ (withStarts_quiet (input := input) index later)
        simp only [boardAfter, stages]
      rw [quiet]
      exact .moves old sides stages pairs
    · exact .fed old sides stages plain pairs kinds records (ack_feeds now one joined all old.2 credits counts starts last)
  | roceData =>
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, i, ms, c, _, _, _, _, _, _, _, _, _, _, _, _, _, _, index, rfl, starts, rfl, _⟩ := does
    rw [own'] at starts
    exact .fed old old.1 rfl plain (old.3.still _ rfl rfl rfl) kinds rfl (starts.feeds (hosted_after now one joined index rfl rfl) rfl)
  | plainFeedback =>
    obtain ⟨_, _, count, _, _, brings, tallied, index, how, rfl, _⟩ := does
    rcases how with ⟨_, g, found, at', one', rfl, _⟩ | ⟨_, _, rfl, _⟩
    · refine .moves old ?_ rfl (moves _ (Path.at at' .tallied) rfl)
      have := old.1.one at' (fun _ => sounds (.tallied one')) (awake brings tallied.feedback.1 at' (now.occurs.named index found at')) (.rests _ _)
      simpa [quietly, resend] using this
    · exact .quiet old rfl rfl rfl rfl
  | cnp =>
    obtain ⟨_, _, _, _, _, _, _, brings, kind, index, found, at', step, rfl, _⟩ := does
    refine .moves old ?_ rfl (moves _ (Path.at at' (.none (fixed_unpaired (feedback_cut step).1.1 fun r is => by
      obtain ⟨_, other⟩ := noticed step; cases is.symm.trans other))) rfl)
    have := old.1.one at' (fun _ => sounds (.cnp step)) (awake brings (by rw [kind]; rfl) at' (now.occurs.named index found at')) (.rests _ _)
    simpa [quietly, resend] using this
  | roceFeedback =>
    obtain ⟨packet, header, nack, _, position, i, g, out, c, ms, first', brings, what, index, found, at', class', step, rfl, starts, rfl, _⟩ := does
    rw [own'] at starts
    have own := now.occurs.named index found at'
    have feedback : kindOf packet.kind = .feedback := by rw [what]; cases nack <;> rfl
    have cumulative := told.cumulative separate brings (n := header.acknowledgment.val) feedback (by unfold edgeOf; rw [what]; cases nack <;> rfl)
    have bare := now.bare _ cumulative
    have ⟨r, _, _, _, _, kind, _⟩ := step
    have ⟨g₀, at₀⟩ : ∃ g₀, s₀.generators.val[position.val]? = some g₀ :=
      ⟨_, List.getElem?_eq_getElem (old.1.sound.length_eq ▸ (List.getElem?_eq_some_iff.mp at').1)⟩
    have K := HostArm.Reacts.fixed step
    have touch : Touches input.privateState.rest.state.pfc out.pfc position fun _ _ _ _ => True := by
      obtain ⟨_, _, _, _, _, _, _, _, _, link, _⟩ := step
      exact respond_touches link
    refine .follows now one joined index found at' K.1 (fun t is => by cases K.2.symm.trans is) rfl old ?_ rfl plain
      (other _ position g out.generator at' rfl rfl fun r' _ => bare_record (K.1.trans own ▸ bare)) ?_ rfl starts
    swap
    · change Kinds s₀ (input.privateState.rest.state.generators.set _ _).val
      rw [alloc.vec.Vec.set_val_eq]; exact kinds.set at' fun _ _ => ⟨r, kind⟩
    exact old.1.one at' (fun _ => sounds (.roceAck what step)) (awake brings feedback at' own) touch
  | selectiveData =>
    obtain ⟨_, _, sel, position, _, r', _, _, _, _, _, _, _, _, _, _, i, ms, c, _, _, data, some', chosen, _, _, arrive, _, _, index, rfl, starts, rfl, _⟩ := does
    rw [own'] at starts
    have pairs : ∀ k' : HostArm.Kept, k'.state.generators = input.privateState.rest.state.generators →
        k'.state.roce_selective = some { sel with receivers := sel.receivers.set position r' } → Recovered true net k' := by
      intro k' gens is
      refine Recovers.carry old.3 (gens ▸ .refl _) (fun flow => ?_) (fun state' is' q mem => ?_) fun off => absurd off (by simp)
      · rw [is]; exact (recordFor_senders _).trans (by rw [← some'])
      · cases Option.some.inj (is.symm.trans is')
        rcases List.mem_or_eq_of_mem_set (by simpa using mem) with mem | rfl
        · exact old.3.receivers sel some' q mem
        · exact (arrive_received (old.3.receivers sel some' _ (List.mem_of_getElem? chosen.2)) data arrive).2
    refine .fed old old.1 rfl (fun flow is => ?_) (pairs _ rfl rfl) kinds rfl (starts.feeds (hosted_after now one joined index rfl rfl) rfl)
    have := plain flow is
    change Bare (some { sel with receivers := sel.receivers.set position r' }) flow
    rw [some'] at this
    unfold Bare scalar.selective.find_sender_mut at this ⊢
    dsimp only at this ⊢
    obtain ⟨back, run⟩ := this
    obtain ⟨o, search, run⟩ := bound run
    rw [search, bind_ok]
    cases o with
    | none => exact ⟨_, rfl⟩
    | some _ => obtain ⟨_, _, run⟩ := bound run; simp [uncurry] at run
  | selectiveFeedback =>
    obtain ⟨packet, said, position, i, g, out, c, ms, _, brings, spoken, index, found, at', step, rfl, starts, rfl, _⟩ := does
    rw [own'] at starts
    have own := now.occurs.named index found at'
    have K := SelectiveReacts.keeps own step
    have feedback : kindOf packet.kind = .feedback := by rw [spoken]; cases said <;> rfl
    have touch : Touches input.privateState.rest.state.pfc out.pfc position fun _ _ _ _ => True := by
      obtain ⟨_, _, _, _, _, _, _, _, _, _, _, link, _⟩ := id step
      exact unpark_touches link
    have other' : ∀ t, out.generator.kind ≠ .Tcp t := by
      intro t is
      obtain ⟨r, kind, _⟩ := K.token
      have := congrArg Prod.snd K.fixed
      simp only [fixedOf, is, kind] at this
      cases this
    have kind : ∃ r, g.kind = .Roce r := by obtain ⟨r, kind, _⟩ := K.token; exact ⟨r, kind⟩
    refine .follows now one joined index found at' K.flow other' rfl old ?_ rfl (fun flow is => bare_same K.records (plain flow is))
      (.put rfl (Recovers.feeds old.3 at' single own (own' ▸ step))) ?_ rfl starts
    swap
    · change Kinds s₀ (input.privateState.rest.state.generators.set _ _).val
      rw [alloc.vec.Vec.set_val_eq]; exact kinds.set at' fun _ _ => kind
    exact old.1.one at' (fun _ => sounds (.selectiveAck own step)) (awake brings feedback at' own) touch
  | hpccData =>
    obtain ⟨on, _, _, _, _, _, _, _, _, _, _, _, _, _, _, i, ms, c, _, _, _, _, _, _, _, _, _, _, index, rfl, starts, rfl, _⟩ := does
    rw [own'] at starts
    exact .fed old old.1 rfl plain (old.3.still _ rfl rfl rfl) kinds rfl (starts.feeds (hosted_after now one joined index rfl rfl) rfl)
  | hpccFeedback =>
    obtain ⟨on, packet, header, nack, hops, position, i, g, out, c, ms, _, brings, what, _, index, found, at', step, rfl, starts, rfl, _⟩ := does
    rw [own'] at starts
    have own := now.occurs.named index found at'
    obtain ⟨q, K⟩ := step.keeps
    have feedback : kindOf packet.kind = .feedback := by unfold HpccSays at what; rw [what]; cases nack <;> rfl
    -- The history of the flow is written back, and then the pair may leave its set.
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, takes, _, link, _⟩ := id step
    have written := fun h => old.1.linked (history_link takes h)
    refine .follows now one joined index found at' K.flow (fun t is => by cases K.after.symm.trans is) rfl old ?_ rfl plain
      (other _ position g out.generator at' rfl rfl fun r' is => by cases K.after.symm.trans is) ?_ rfl starts
    swap
    · change Kinds s₀ (input.privateState.rest.state.generators.set _ _).val
      rw [alloc.vec.Vec.set_val_eq]; exact kinds.set at' fun r is => by cases K.after.symm.trans is
    exact (written _).one at' (fun _ => sounds (.hpccAck on step)) (awake brings feedback at' own) (unpark_touches link)
  | pause =>
    obtain ⟨_, header, link, change, sets, _, _, _, left, after, _, _, _, port, _, _, _, resumed, rfl, _⟩ := does
    unfold Resumed at resumed
    split at resumed
    · obtain ⟨_, class', positions, _, _, _, _, at', members', starts, _, is⟩ := resumed
      have mem' := List.mem_of_getElem? at'
      refine .moves old ?_ rfl (Recovers.revived old.3 counted (awakens (fun _ _ => rfl) starts) fun off => absurd off (by simp))
      have restarts := SendSide.awakened (awakens (fun _ _ => rfl) starts) (fun ⟨_, _, one'⟩ g₀ => sounds (.restart one'))
        (fun p mem sleeps => old.1.parks p.val link sleeps port class' mem' (by rw [positions_all members'] at mem; exact List.mem_map_of_mem mem)) old.1
      refine restarts.linked fun l' some' => ?_
      cases some'
      refine ⟨link, port, fun order => (released_class order at' is).1, fun w' inside i held => ?_⟩
      change w' ∈ left.val at inside
      rw [is] at inside
      rcases List.mem_or_eq_of_mem_set inside with was | rfl
      · exact ⟨w', was, held⟩
      · cases held
    · obtain ⟨_, _, rfl, rfl, _⟩ := resumed
      refine .moves old ?_ rfl (moves _ (.refl _) rfl)
      refine old.1.linked fun l' some' => ?_
      cases some'
      exact ⟨link, port, id, fun w' inside i held => ⟨w', inside, held⟩⟩
  | credit =>
    obtain ⟨_, _, link, credit, link1, _, _, _, _, positions, left, after, _, _, _, _, port, refund, _, _, _, unparks, starts, rfl, _⟩ := does
    have parked : link1.pause_parked = link.pause_parked := (refund_sets refund).2
    obtain ⟨which, order, edits⟩ := unparks.wakes (parked ▸ old.1.order link port)
    refine .moves old ?_ rfl (Recovers.revived old.3 counted (awakens (fun _ _ => rfl) starts) fun off => absurd off (by simp))
    have restarts := SendSide.awakened (awakens (fun _ _ => rfl) starts) (fun ⟨_, _, one'⟩ g₀ => sounds (.restart one'))
      (fun p mem sleeps => by
        obtain ⟨⟨c, w, there, inside⟩, _⟩ := (which p).mp mem
        exact old.1.parks p.val link sleeps port w (parked ▸ List.mem_of_getElem? there) (List.mem_map_of_mem inside)) old.1
    refine restarts.linked fun l' some' => ?_
    cases some'
    refine ⟨link, port, fun _ => order, fun w' inside i held => ?_⟩
    obtain ⟨c, at'⟩ := List.mem_iff_getElem?.mp inside
    obtain ⟨w, there, rel⟩ := edits c w' at'
    exact ⟨w, parked ▸ List.mem_of_getElem? there, ((rel i).mp held).1⟩
  | notice =>
    obtain ⟨packet, i, stages, index, causes, c, ms, brings, kind, has, counts, starts, rfl, _⟩ := does
    rw [own'] at starts
    have feeds := Arrived.feeds (now.hosted one joined has (portIn input)) rfl ⟨stages, index, causes, counts, starts⟩
    obtain ⟨one', two, three⟩ := SendSide.feeds (link := input.privateState.rest.state.pfc) feeds plain (by exact old.1) (by exact old.2)
    have live := PairsLive.feeds (link := input.privateState.rest.state.pfc) feeds plain (by exact old.1) (by exact old.2)
      fun i g r at' kind => ⟨kinds i g r at' kind, fun s => old.3.live i g r s at' kind⟩
    exact ⟨⟨one', two, .valid (fun i g r s at' kind => (live i g r at' kind).2 s) old.3.receivers⟩, three⟩

/-- A Go-back-N sender of a run is in a good state. -/
theorem Sided.good (old : Sided net s₀ input.privateState.rest) (now : OccursAt net slot input.privateState.rest) (first : net.host_states.val[slot]? = some s₀)
    {g : image.FlowGeneratorState} (mem : g ∈ input.privateState.rest.state.generators.val) (r) (kind : g.kind = .Roce r)
    (bare : Bare input.privateState.rest.state.roce_selective g.flow) : Good g r := by
  refine Senders.good (id := 0) (input := input) (fun s first' => ?_) now mem kind bare
  cases first.symm.trans first'
  exact old.1.sound

theorem Sided.window (old : Sided net s₀ input.privateState.rest) (now : OccursAt net slot input.privateState.rest) (first : net.host_states.val[slot]? = some s₀)
    {g : image.FlowGeneratorState} (mem : g ∈ input.privateState.rest.state.generators.val) {q : hpcc.HpccGenerator} (kind : g.kind = .Hpcc q) : Holding g q := by
  refine Senders.window (id := 0) (input := input) (fun s first' => ?_) now mem kind
  cases first.symm.trans first'
  exact old.1.sound

/-- **A pacing timer keeps the senders good**, with stages. A pair that sleeps has no tick, because its pacer is off. -/
theorem SendSide.paces {image : SimulationImage Rows} {timed : Nat → Option Content} (now : OccursAt net slot input.privateState.rest) (one : OneSender net)
    (joined : Joined net) (staffed : Staffed net) (first : net.host_states.val[slot]? = some s₀) (time : a.key.time_ns.val ≤ net.stop_time_ns.val)
    (flowed : ∀ s ∈ net.host_states.val, ∀ g ∈ s.generators.val, ∃ f, flowOf net g.flow = some f)
    (old : Sided net s₀ input.privateState.rest) (does : Paces HPCC image timed .host input a plan) :
    Keeps' net s₀ input.privateState.rest plan.rest := by
  have own' := now.occurs.image
  have counted := now.occurs.counted
  have plain : ∀ flow, Bare s₀.roce_selective flow → Bare input.privateState.rest.state.roce_selective flow :=
    fun _ => bare_same (now.recorded first)
  have sounds : ∀ {g g' g₀}, Moved HPCC (flattened input.privateState.rest) a g g' → Sound net s₀ g₀ g → Sound net s₀ g₀ g' :=
    fun move => move.sounds own' counted plain time
  have kinds := now.kinds first
  have ticks : ∀ {message flow b mark}, StageTicks message flow input.privateState.rest (portIn input) a b mark →
      Keeps' net s₀ input.privateState.rest (takes input a none b mark).rest := by
    intro message flow b mark does
    obtain ⟨i, position, g, g', op, c, ms, has, at', own, constant, E, feeds, rfl, rfl⟩ := timer_feeds now one joined staffed old.2 does
    have mid : SendSide net s₀ (input.privateState.rest.state.generators.val.set position.val g') input.privateState.rest.state.stages.val
        input.privateState.rest.state.pfc := by
      refine old.1.one at' (fun _ sound => sound.constant constant) (fun sleeps => ?_) (.rests _ _)
      obtain ⟨_, is⟩ := constant
      rcases (old.1.asleep _ g sleeps at').pair with ⟨_, kind⟩ | ⟨_, kind⟩ <;> cases kind.symm.trans is
    obtain ⟨sides, within, less⟩ := SendSide.feeds feeds plain mid old.2
    have rests : ∀ r', g'.kind ≠ .Roce r' := by
      obtain ⟨_, is⟩ := constant
      intro r' is'
      cases E with
      | compute => cases is.symm.trans is'
      | message => simp [StageProof.sent, is] at is'
    have live := PairsLive.feeds feeds plain mid old.2 <|
      PairsLive.set (fun i g r at' kind => ⟨kinds i g r at' kind, fun s => old.3.live i g r s at' kind⟩) at' fun r is => absurd is (rests r)
    exact ⟨⟨sides, within, .valid (fun i g r s at' kind => (live i g r at' kind).2 s) old.3.receivers⟩, less⟩
  obtain ⟨own, b, mark, does, rfl⟩ := does
  cases does with
  | pair _ _ does =>
    obtain ⟨found, position, g, _, _, g', _, _, _, _, finds, at', which, size, step, rfl⟩ := does
    have mem := List.mem_of_getElem? at'
    have own := now.occurs.named finds.choose_spec.1 finds.choose_spec.2 at'
    have step' := step
    rw [own'] at step'
    refine .moves old ?_ rfl (Recovered.ticks now one flowed first old at' own which step' rfl rfl)
    change SendSide net s₀ (input.privateState.rest.state.generators.set position g').val _ _
    rw [alloc.vec.Vec.set_val_eq]
    refine old.1.one at' (fun _ => sounds (.pairTick mem own which size step)) (fun sleeps => ?_) ?_
    · exact (old.1.asleep _ g sleeps at').ticks step'
    · refine (tick_touches (active := True) trivial own (old.good now first mem) (fun _ => old.window now first mem) (counted g mem) which step').any
  | source _ _ _ does =>
    obtain ⟨_, _, _, _, _, _, _, _, at', step, _, rfl⟩ := does
    exact .moves old (old.1.others (Path.at at' ⟨pair_sourceless step, fun _ => sounds (.source step)⟩)) rfl
      (old.3.moves _ (Path.at at' (.none (fixed_unpaired step.stepped.choose_spec.2.fixed fun r is => sourceless is step))) rfl
        fun off => absurd off (by simp))
  | compute _ _ _ _ does => exact ticks does
  | message _ _ _ does => exact ticks does

/-- The timeout of the TCP senders of a host. -/
theorem Keeps'.expires {plan : Plan HostArm.Kept} (now : OccursAt net slot input.privateState.rest) (first : net.host_states.val[slot]? = some s₀)
    (time : a.key.time_ns.val ≤ net.stop_time_ns.val) (old : Sided net s₀ input.privateState.rest) (does : TcpTimeout.Timeouts input a plan) :
    Keeps' net s₀ input.privateState.rest plan.rest := by
  have sounds : ∀ {g g' g₀}, Moved false (flattened input.privateState.rest) a g g' → Sound net s₀ g₀ g → Sound net s₀ g₀ g' :=
    fun move => move.sounds now.occurs.image now.occurs.counted (fun _ => bare_same (now.recorded first)) time
  have pairs := old.3.expires does
  cases does with
  | stale => exact .quiet old rfl rfl rfl rfl
  | due R =>
    refine .moves old ?_ rfl pairs
    have := Path.set (R := fun g g' => ¬QueuePair g ∧ ∀ g₀, Sound net s₀ g₀ g → Sound net s₀ g₀ g') R.sender
      ⟨prepared_source R.prepares, fun _ => sounds (.tcpSend R.prepares)⟩
    rw [← R.stores] at this
    exact old.1.others ((Path.expired_loop (fun {g g' hit} due =>
      ⟨(by obtain ⟨-, t, kind⟩ := timeout_flow due; rintro (⟨_, is⟩ | ⟨_, is⟩) <;> cases is.symm.trans kind), fun _ => sounds (.tcpExpire due)⟩) _ _ R.expires).trans this)

variable {HeapT M A Y : Type} {r : Setting HeapT M A Y}

/-- **Each step of a host keeps its senders in a good state**, with stages. -/
theorem SendSide.step {h : model.TransitionHandler} {id : Nat} {mark : Bool} {seq : U64} {rows : List Recorded} {req : Option scalar.SupersededTimer}
    {res : TransitionResult Rows .host} (own : r.net = net) (now : OccursAt net slot input.privateState.rest) (one : OneSender net) (joined : Joined net)
    (all : Controlled net) (staffed : Staffed net) (separate : Edges.Separate net) (first : net.host_states.val[slot]? = some s₀)
    (time : a.key.time_ns.val ≤ net.stop_time_ns.val) (call : bodies r h h (⟨id, .host, slot⟩ : NodeDescriptor) a mark input seq rows req res)
    (told : h = .HostRemoteArrival → Told net r.values.content a)
    (quiet : h = .HostRemoteArrival → Unheard s₀ r.values.content a input.privateState.rest)
    (flowed : ∀ s ∈ net.host_states.val, ∀ g ∈ s.generators.val, ∃ f, flowOf net g.flow = some f)
    (old : Sided net s₀ input.privateState.rest) :
    Keeps' net s₀ input.privateState.rest res.nextState.privateState.rest := by
  have own' := now.occurs.image
  have counted := now.occurs.counted
  have plain : ∀ flow, Bare s₀.roce_selective flow → Bare input.privateState.rest.state.roce_selective flow :=
    fun _ => bare_same (now.recorded first)
  have sounds : ∀ {g g' g₀}, Moved r.HPCC (flattened input.privateState.rest) a g g' → Sound net s₀ g₀ g → Sound net s₀ g₀ g' :=
    fun move => move.sounds own' counted plain time
  have single := now.single one
  have moves := fun k' path records => old.3.moves k' path records fun off => absurd off (by simp)
  have other := fun k' position g g' at' gens records => old.3.other single k' position g g' at' gens records fun off => absurd off (by simp)
  have serve : Serves r.image r.port h (⟨id, .host, slot⟩ : NodeDescriptor) a mark input seq rows req res →
      Keeps' net s₀ input.privateState.rest res.nextState.privateState.rest := by
    rintro ⟨p, q, marks, _, _, _, _, _, _, rfl, _, _, _, pick⟩
    split at pick
    · obtain ⟨_, rfl⟩ := pick; exact .quiet old rfl rfl rfl rfl
    · obtain ⟨_, _, _, _, _, _, _, rfl⟩ := pick
      refine .moves old (old.1.linked fun l' is => ?_) rfl (moves _ (.refl _) rfl)
      obtain ⟨l, was, rfl⟩ := Option.map_eq_some_iff.mp (show Option.map _ p.rest.state.pfc = some l' from is)
      exact ⟨l, was, _root_.id, fun w mem i held => ⟨w, mem, held⟩⟩
  have complete : Completes r.image (ports (finishing r.HPCC)) h (⟨id, .host, slot⟩ : NodeDescriptor) a mark input seq rows req res →
      Keeps' net s₀ input.privateState.rest res.nextState.privateState.rest := by
    rintro ⟨p, q, marks, next, reserve, _, _, _, _, _, _, rfl, _, _, _, _, _, _, rfl⟩
    exact .quiet old rfl rfl rfl rfl
  cases h with
  | HostTxReady => exact serve call
  | SwitchTxReady => exact serve call
  | HostTxComplete => exact complete call
  | SwitchTxComplete => exact complete call
  | HostPacketArrival =>
    obtain ⟨p, q, busy, marks, _, _, plan, call⟩ := call
    rw [call.result]
    have arrives : a.kind = .PacketArrival := by
      have same : EventProof.kind .PacketArrival = EventProof.kind a.kind := congrArg Prod.snd call.branch
      cases is : a.kind <;> simp_all [EventProof.kind]
    obtain ⟨_, _, b, _, does, planned⟩ := call.does
    rw [planned]
    cases does with
    | preloaded => exact .quiet old rfl rfl rfl rfl
    | constant _ _ at' size step _ stored =>
      refine .moves old ?_ rfl (moves _ (stored ▸ .set at' (.none (constant_apart step).1)) rfl)
      exact old.1.others (stored ▸ .set at' ⟨constant_plain step, fun _ => sounds (.constant (arrives := arrives) size step)⟩)
    | tcp _ _ at' one' _ _ prepares _ stored =>
      refine .moves old ?_ rfl (moves _ (stored ▸ .set at' (.none (prepared_apart prepares).1)) rfl)
      have mid : ∀ x, (input.privateState.rest.state.generators.val.set _ x)[_]? = some x :=
        fun x => List.getElem?_set_self (List.getElem?_eq_some_iff.mp at').1
      have two := (Path.set (R := fun g g' => ¬QueuePair g ∧ ∀ g₀, Sound net s₀ g₀ g → Sound net s₀ g₀ g') at'
        ⟨initial_source one', fun _ => sounds (.tcpFirst one')⟩).trans
        (Path.set (mid _) ⟨prepared_source prepares, fun _ => sounds (.tcpSend prepares)⟩)
      rw [List.set_set] at two
      exact old.1.others (stored ▸ two)
  | HostRetransmissionTimeout =>
    rcases call with ⟨_, _, _, _, _, _, _, _, _, _, rest, ops, _, _, renews, _, _, _, _, rfl⟩ | ⟨_, p, q, busy, marks, _, _, plan, call⟩
    · obtain ⟨flow, position, i, g, out, _, index, found, at', step, how⟩ := renews
      cases out with
      | none => obtain ⟨rfl, _⟩ := how; exact .quiet old rfl rfl rfl rfl
      | some new =>
        obtain ⟨_, rfl⟩ := how
        have named := now.occurs.named index found at'
        have counts := counted g (List.mem_of_getElem? at')
        have pairs : ∀ k' : HostArm.Kept, k'.state.generators = input.privateState.rest.state.generators.set position new.generator →
            k'.state.roce_selective = new.selective → Recovered true net k' := by
          intro k' gens records
          rw [own'] at step
          obtain ⟨fixed, _⟩ := any_spares step named counts
          rcases step with ⟨none', step⟩ | step | step | step
          · obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, kept, _⟩ := step
            have flow : new.generator.flow = _ := (congrArg Prod.fst fixed).trans named
            exact other _ position g new.generator at' gens (records.trans kept) fun r' _ => by rw [flow]; exact bare_record (plain_bare none')
          · have := Recovers.expires old.3 at' single named counts step
            refine .put gens ?_
            rw [records]
            exact ⟨this.live, fun off => absurd off (by simp), fun off => absurd off (by simp), this.receivers⟩
          · obtain ⟨_, kind, _, _, _, _, _, _, _, kept, _⟩ := step
            exact other _ position g new.generator at' gens (records.trans kept) fun r' is => by
              obtain ⟨_, _, is⟩ := fixed_pair fixed is; cases kind.symm.trans is
          · obtain ⟨_, kind, _, _, _, _, _, _, rfl⟩ := step
            exact other _ position g _ at' gens records fun r' is => by cases is
        refine .moves old ?_ rfl (pairs _ rfl rfl)
        change SendSide net s₀ (input.privateState.rest.state.generators.set position new.generator).val _ _
        rw [alloc.vec.Vec.set_val_eq]
        refine old.1.one at' (fun _ => sounds (.pairTimeout named step)) (fun sleeps => ?_) ?_
        · exact (old.1.asleep _ g sleeps at').expires named (fun r s kind => old.3.live _ g r s at' kind) step
        · rw [own'] at step
          exact (timeout_touches (active := True) named (fun _ => old.window now first (List.mem_of_getElem? at')) step).any
    · rw [call.result]
      exact Keeps'.expires now first time old call.does
  | HostRemoteArrival =>
    obtain ⟨⟨p, q, busy, marks, _, _, plan, timer, call⟩, _⟩ := call
    rw [call.result]
    exact SendSide.replies now one joined all (told rfl) separate first time (quiet rfl) old call.does
  | HostPacingTimer =>
    obtain ⟨p, q, busy, marks, _, _, plan, call⟩ := call
    rw [call.result]
    exact SendSide.paces now one joined staffed first time flowed old call.does
  | SwitchRemoteArrival =>
    obtain ⟨_, _, _, _, _, call⟩ := call
    exact absurd call.switch (by simp)

end

end DispatchProof.OnSpec
