import Proof.Dispatch.OnSpec.StageWalk

/-! # Each call of a host keeps its senders in a good state, with stages

`Keeps'` says it for one step: `Sides` and `Within` hold again, and no stage goes back to sleep. `sides_step` proves it for each call
of a host. Its premise `Unheard` says that the packet of the event is no feedback for a pair that sleeps. It is proved for each run in
`StageWaits`. The witness is in `StageWitness`. -/

namespace DispatchProof.OnSpec

open Aeneas Aeneas.Std Result RustTime DaysExecutor DispatchSpec EventProof FelProof FelProof.Live
open Model Completion SwitchArm HostArm Assembly

/-- `Sides` and `Within`, for the state of a host. -/
def Sided (net : image.SimulationImage) (s₀ : image.HostState) (k : HostArm.Kept) : Prop :=
  Sides net s₀ k.state.generators.val k.state.stages.val k.state.pfc ∧ Within k.state.stages.val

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
    (link : k'.state.pfc = k.state.pfc) : Keeps' net s₀ k k' :=
  ⟨by unfold Sided; rw [gens, stages, link]; exact old, fun _ => by rw [stages]; exact id⟩

/-- A step that changes no stage. -/
theorem Keeps'.moves (old : Sided net s₀ k) (sides : Sides net s₀ k'.state.generators.val k.state.stages.val k'.state.pfc)
    (stages : k'.state.stages = k.state.stages) : Keeps' net s₀ k k' :=
  ⟨⟨by rw [stages]; exact sides, by rw [stages]; exact old.2⟩, fun _ => by rw [stages]; exact id⟩

/-- **Steps of senders that are no queue pairs.** -/
theorem Sides.others {gens gens' : List image.FlowGeneratorState} {stages link} (old : Sides net s₀ gens stages link)
    (path : Path (fun g g' => Unpaired g' ∧ ∀ g₀, Sound net s₀ g₀ g → Sound net s₀ g₀ g') gens gens') : Sides net s₀ gens' stages link := by
  have sizes : gens.length = gens'.length := List.Forall₂.length_eq path
  have each : ∀ (i : Nat) (h : i < gens.length) (h' : i < gens'.length),
      Relation.ReflTransGen (fun g g' => Unpaired g' ∧ ∀ g₀, Sound net s₀ g₀ g → Sound net s₀ g₀ g') gens[i] gens'[i] := fun i h h' => by
    have := (List.forall₂_iff_get.mp path).2 i h h'
    simpa only [List.get_eq_getElem] using this
  have steps : ∀ {g g' : image.FlowGeneratorState}, Relation.ReflTransGen (fun g g' => Unpaired g' ∧ ∀ g₀, Sound net s₀ g₀ g → Sound net s₀ g₀ g') g g' →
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
    obtain ⟨_, g₀, r₀, at₀, kind₀, bare⟩ := id sleeps
    obtain ⟨r, kind, _⟩ := (steps all g₀ (old.at_place at₀ was)).pair r₀ kind₀ bare
    rcases Relation.ReflTransGen.cases_tail all with eq | ⟨_, _, last⟩
    · rw [eq]; exact old.asleep i _ sleeps was
    · exact absurd kind (last.1 r)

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

/-- **The pairs at `ps` start again.** None of them sleeps. -/
theorem Sides.awakened {One : image.FlowGeneratorState → Option (event.PayloadId × U64) → image.FlowGeneratorState → Prop}
    {ps : List Usize} {gens gens' : List image.FlowGeneratorState} {ts} {stages link} (all : Awakens One ps gens gens' ts)
    (one : ∀ {g o g'}, One g o g' → ∀ g₀, Sound net s₀ g₀ g → Sound net s₀ g₀ g') (awake : ∀ p ∈ ps, ¬Sleeps s₀ stages p.val)
    (old : Sides net s₀ gens stages link) : Sides net s₀ gens' stages link := by
  induction all with
  | done => exact old
  | more at' step _ ih =>
    exact ih (fun p mem => awake p (List.mem_cons_of_mem _ mem)) (old.one at' (one step) (awake _ (List.mem_cons_self ..)) (.rests _ _))

section
variable {HPCC : Bool} {content : Sent} {carried : Carried} {slot : Nat} {input : RoleState Rows .host} {plan : Plan HostArm.Kept}
  {timer : Option ArmedTimer}

/-- **The counts and the starts after the step `first`** of the protocol, which changes no stage. -/
theorem Keeps'.fed {k : HostArm.Kept} {first : Plan HostArm.Kept} {i : stage_index.HostStageSlot} {c : Board} {ms : List Begun} {sel side flow step}
    (old : Sided net s₀ k) (sides : Sides net s₀ first.rest.state.generators.val k.state.stages.val first.rest.state.pfc)
    (stages : first.rest.state.stages = k.state.stages) (plain : ∀ flow, Bare s₀.roce_selective flow → Bare sel flow)
    (feeds : Feeds net a.target a.key.time_ns sel side flow step (tablesOf (boardAfter input first i)) ms (tablesOf c)) :
    Keeps' net s₀ k (withStarts first i c ms).rest := by
  obtain ⟨one, two, three⟩ := Sides.feeds (link := first.rest.state.pfc) feeds plain
    (by change Sides net s₀ first.rest.state.generators.val first.rest.state.stages.val _; rw [stages]; exact sides)
    (by change Within first.rest.state.stages.val; rw [stages]; exact old.2)
  refine ⟨⟨one, two⟩, fun i d => ?_⟩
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
    (sides : Sides net s₀ (input.privateState.rest.state.generators.val.set position.val g') input.privateState.rest.state.stages.val first.rest.state.pfc)
    (stages : first.rest.state.stages = input.privateState.rest.state.stages) (plain : ∀ flow, Bare s₀.roce_selective flow → Bare sel flow)
    (starts : PairFollows net a.target a.key.time_ns sel ended packet (boardAfter input first i) ms c) :
    Keeps' net s₀ input.privateState.rest (withStarts first i c ms).rest := by
  have sides : Sides net s₀ first.rest.state.generators.val input.privateState.rest.state.stages.val first.rest.state.pfc := by
    rw [gens, alloc.vec.Vec.set_val_eq]; exact sides
  rcases follows_feeds now one joined index found at' flow other gens old.2 stages starts with ⟨_, rfl, rfl⟩ | ⟨_, feeds⟩
  · exact .moves old sides stages
  · exact .fed old sides stages plain feeds

/-- **What the shared handler of an arriving packet keeps.** -/
theorem Sides.replies (now : OccursAt net slot input.privateState.rest) (one : OneSender net) (joined : Joined net) (all : Controlled net)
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
  obtain ⟨kind, does⟩ := does
  cases kind with
  | plain => obtain ⟨_, _, _, _, _, _, rfl, _⟩ := does; exact .quiet old rfl rfl rfl
  | dcqcn =>
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, rfl, _⟩ := does; exact .quiet old rfl rfl rfl
  | tcpData =>
    obtain ⟨packet, header, i, advance, first, ms, c, takes, arrived, rfl⟩ := does
    rw [own'] at arrived
    have ⟨index, stages, senders, link⟩ : input.privateState.rest.index = some i ∧ first.rest.state.stages = input.privateState.rest.state.stages ∧
        first.rest.state.generators = input.privateState.rest.state.generators ∧ first.rest.state.pfc = input.privateState.rest.state.pfc := by
      cases takes with | takes _ _ _ index => exact ⟨index, rfl, rfl, rfl⟩
    exact .fed old (by rw [senders, link]; exact old.1) stages plain (arrived.feeds (hosted_after now one joined index senders stages) rfl)
  | tcpAck =>
    obtain ⟨packet, header, i, gs, note, first, b, ms, c, credits, counts, starts, rfl⟩ := does
    obtain ⟨sides, stages, index, later⟩ : Sides net s₀ first.rest.state.generators.val input.privateState.rest.state.stages.val first.rest.state.pfc ∧
        first.rest.state.stages = input.privateState.rest.state.stages ∧ first.rest.index = some i ∧ first.join.later = [] := by
      cases credits with
      | rests hears _ =>
        exact ⟨old.1.others (Path.at hears.sender ⟨heard_unpaired hears.step, fun _ => sounds (.tcpAck hears.route hears.step)⟩), rfl, hears.index, rfl⟩
      | sends hears _ _ _ prepares =>
        have mid : ∀ x, (input.privateState.rest.state.generators.set _ x).val[_]? = some x := fun x => by
          rw [alloc.vec.Vec.set_val_eq]; exact List.getElem?_set_self (List.getElem?_eq_some_iff.mp hears.sender).1
        exact ⟨old.1.others ((Path.at hears.sender ⟨heard_unpaired hears.step, fun _ => sounds (.tcpAck hears.route hears.step)⟩).trans
          (Path.at (mid _) ⟨prepared_unpaired prepares, fun _ => sounds (.tcpSend prepares)⟩)), rfl, hears.index, rfl⟩
    by_cases last : lastAck note header = none
    · obtain rfl := unstaged_step (.inl last) counts
      have quiet : withStarts first i c ms = first := by
        obtain ⟨rfl, rfl⟩ := unstaged_ensues rfl starts
        refine Eq.trans ?_ (withStarts_quiet (input := input) index later)
        simp only [boardAfter, stages]
      rw [quiet]
      exact .moves old sides stages
    · exact .fed old sides stages plain (ack_feeds now one joined all old.2 credits counts starts last)
  | roceData =>
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, i, ms, c, _, _, _, _, _, _, _, _, _, _, _, _, _, _, index, rfl, starts, rfl, _⟩ := does
    rw [own'] at starts
    exact .fed old old.1 rfl plain (starts.feeds (hosted_after now one joined index rfl rfl) rfl)
  | plainFeedback =>
    obtain ⟨_, _, count, _, _, brings, tallied, index, how, rfl, _⟩ := does
    rcases how with ⟨_, g, found, at', one', rfl, _⟩ | ⟨_, _, rfl, _⟩
    · refine .moves old ?_ rfl
      have := old.1.one at' (fun _ => sounds (.tallied one')) (awake brings tallied.feedback.1 at' (now.occurs.named index found at')) (.rests _ _)
      simpa [quietly, resend] using this
    · exact .quiet old rfl rfl rfl
  | cnp =>
    obtain ⟨_, _, _, _, _, _, _, brings, kind, index, found, at', step, rfl, _⟩ := does
    refine .moves old ?_ rfl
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
    refine .follows now one joined index found at' K.1 (fun t is => by cases K.2.symm.trans is) rfl old ?_ rfl plain starts
    exact old.1.one at' (fun _ => sounds (.roceAck what step)) (awake brings feedback at' own) touch
  | selectiveData =>
    obtain ⟨_, _, sel, _, _, _, _, _, _, _, _, _, _, _, _, _, i, ms, c, _, _, _, some', _, _, _, _, _, _, index, rfl, starts, rfl, _⟩ := does
    rw [own'] at starts
    refine .fed old old.1 rfl (fun flow is => ?_) (starts.feeds (hosted_after now one joined index rfl rfl) rfl)
    have := plain flow is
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
    have other : ∀ t, out.generator.kind ≠ .Tcp t := by
      intro t is
      obtain ⟨r, kind, _⟩ := K.token
      have := congrArg Prod.snd K.fixed
      simp only [fixedOf, is, kind] at this
      cases this
    refine .follows now one joined index found at' K.flow other rfl old ?_ rfl (fun flow is => bare_same K.records (plain flow is)) starts
    exact old.1.one at' (fun _ => sounds (.selectiveAck own step)) (awake brings feedback at' own) touch
  | hpccData =>
    obtain ⟨on, _, _, _, _, _, _, _, _, _, _, _, _, _, _, i, ms, c, _, _, _, _, _, _, _, _, _, _, index, rfl, starts, rfl, _⟩ := does
    rw [own'] at starts
    exact .fed old old.1 rfl plain (starts.feeds (hosted_after now one joined index rfl rfl) rfl)
  | hpccFeedback =>
    obtain ⟨on, packet, header, nack, hops, position, i, g, out, c, ms, _, brings, what, _, index, found, at', step, rfl, starts, rfl, _⟩ := does
    rw [own'] at starts
    have own := now.occurs.named index found at'
    obtain ⟨q, K⟩ := step.keeps
    have feedback : kindOf packet.kind = .feedback := by unfold HpccSays at what; rw [what]; cases nack <;> rfl
    have touch : Touches input.privateState.rest.state.pfc out.pfc position fun _ _ _ _ => True := by
      obtain ⟨_, _, _, _, _, _, _, _, _, _, _, takes, _, link, _⟩ := id step
      intro l' is
      obtain ⟨l1, was, sets, cls, now', edit, _⟩ := unpark_touches link l' is
      obtain ⟨l, there, parked, by'⟩ := history_sets takes _ l1 was
      exact ⟨l, there, sets.trans by', cls, now', parked ▸ edit, trivial⟩
    refine .follows now one joined index found at' K.flow (fun t is => by cases K.after.symm.trans is) rfl old ?_ rfl plain starts
    exact old.1.one at' (fun _ => sounds (.hpccAck on step)) (awake brings feedback at' own) touch
  | pause =>
    obtain ⟨_, header, link, change, sets, _, _, _, left, after, _, _, _, port, _, _, _, resumed, rfl, _⟩ := does
    unfold Resumed at resumed
    split at resumed
    · obtain ⟨_, class', positions, _, _, _, _, at', members', starts, _, is⟩ := resumed
      have mem' := List.mem_of_getElem? at'
      refine .moves old ?_ rfl
      have restarts := Sides.awakened (awakens (fun _ _ => rfl) starts) (fun ⟨_, _, one'⟩ g₀ => sounds (.restart one'))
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
      refine .moves old ?_ rfl
      refine old.1.linked fun l' some' => ?_
      cases some'
      exact ⟨link, port, id, fun w' inside i held => ⟨w', inside, held⟩⟩
  | credit =>
    obtain ⟨_, _, link, credit, link1, _, _, _, _, positions, left, after, _, _, _, _, port, refund, _, _, _, unparks, starts, rfl, _⟩ := does
    have parked : link1.pause_parked = link.pause_parked := (refund_sets refund).2
    obtain ⟨which, order, moves⟩ := unparks.wakes (parked ▸ old.1.order link port)
    refine .moves old ?_ rfl
    have restarts := Sides.awakened (awakens (fun _ _ => rfl) starts) (fun ⟨_, _, one'⟩ g₀ => sounds (.restart one'))
      (fun p mem sleeps => by
        obtain ⟨⟨c, w, there, inside⟩, _⟩ := (which p).mp mem
        exact old.1.parks p.val link sleeps port w (parked ▸ List.mem_of_getElem? there) (List.mem_map_of_mem inside)) old.1
    refine restarts.linked fun l' some' => ?_
    cases some'
    refine ⟨link, port, fun _ => order, fun w' inside i held => ?_⟩
    obtain ⟨c, at'⟩ := List.mem_iff_getElem?.mp inside
    obtain ⟨w, there, rel⟩ := moves c w' at'
    exact ⟨w, parked ▸ List.mem_of_getElem? there, ((rel i).mp held).1⟩
  | notice =>
    obtain ⟨packet, i, stages, index, causes, c, ms, brings, kind, has, counts, starts, rfl, _⟩ := does
    rw [own'] at starts
    obtain ⟨one', two, three⟩ := Sides.feeds (link := input.privateState.rest.state.pfc)
      (Arrived.feeds (now.hosted one joined has (portIn input)) rfl ⟨stages, index, causes, counts, starts⟩) plain (by exact old.1) (by exact old.2)
    exact ⟨⟨one', two⟩, three⟩

/-- A Go-back-N sender of a run is in a good state. -/
theorem Sided.good (old : Sided net s₀ input.privateState.rest) (now : OccursAt net slot input.privateState.rest) (first : net.host_states.val[slot]? = some s₀)
    {g : image.FlowGeneratorState} (mem : g ∈ input.privateState.rest.state.generators.val) (r) (kind : g.kind = .Roce r)
    (bare : Bare input.privateState.rest.state.roce_selective g.flow) : Good g r := by
  refine Senders.good (id := 0) (input := input) (fun s first' => ?_) now mem kind bare
  cases first.symm.trans first'
  exact old.1.sound

/-- **A pacing timer keeps the senders good**, with stages. A pair that sleeps has no tick, because its pacer is off. -/
theorem Sides.paces {image : SimulationImage Rows} {timed : Nat → Option Content} (now : OccursAt net slot input.privateState.rest) (one : OneSender net)
    (joined : Joined net) (staffed : Staffed net) (first : net.host_states.val[slot]? = some s₀) (time : a.key.time_ns.val ≤ net.stop_time_ns.val)
    (old : Sided net s₀ input.privateState.rest) (does : Paces HPCC image timed .host input a plan) :
    Keeps' net s₀ input.privateState.rest plan.rest := by
  have own' := now.occurs.image
  have counted := now.occurs.counted
  have plain : ∀ flow, Bare s₀.roce_selective flow → Bare input.privateState.rest.state.roce_selective flow :=
    fun _ => bare_same (now.recorded first)
  have sounds : ∀ {g g' g₀}, Moved HPCC (flattened input.privateState.rest) a g g' → Sound net s₀ g₀ g → Sound net s₀ g₀ g' :=
    fun move => move.sounds own' counted plain time
  have ticks : ∀ {message flow b mark}, StageTicks message flow input.privateState.rest (portIn input) a b mark →
      Keeps' net s₀ input.privateState.rest (takes input a none b mark).rest := by
    intro message flow b mark does
    obtain ⟨i, position, g, g', op, c, ms, has, at', own, constant, E, feeds, rfl, rfl⟩ := timer_feeds now one joined staffed old.2 does
    have mid : Sides net s₀ (input.privateState.rest.state.generators.val.set position.val g') input.privateState.rest.state.stages.val
        input.privateState.rest.state.pfc := by
      refine old.1.one at' (fun _ sound => sound.constant constant) (fun sleeps => ?_) (.rests _ _)
      obtain ⟨r, kind, _⟩ := old.1.asleep _ g sleeps at'
      obtain ⟨_, is⟩ := constant
      cases kind.symm.trans is
    obtain ⟨sides, within, less⟩ := Sides.feeds feeds plain mid old.2
    exact ⟨⟨sides, within⟩, less⟩
  obtain ⟨own, b, mark, does, rfl⟩ := does
  cases does with
  | pair _ _ does =>
    obtain ⟨found, position, g, _, _, g', _, _, _, _, finds, at', which, size, step, rfl⟩ := does
    have mem := List.mem_of_getElem? at'
    have own := now.occurs.named finds.choose_spec.1 finds.choose_spec.2 at'
    refine .moves old ?_ rfl
    change Sides net s₀ (input.privateState.rest.state.generators.set position g').val _ _
    rw [alloc.vec.Vec.set_val_eq]
    refine old.1.one at' (fun _ => sounds (.pairTick mem own which size step)) (fun sleeps => ?_) ?_
    · obtain ⟨r, kind, still, _, bare⟩ := old.1.sleeper sleeps at'
      subst own
      obtain ⟨back, borrow⟩ := plain _ bare
      obtain rfl := found_same which borrow
      rw [kind] at step
      change scalar.host.pair.tick scalar.host.pair.GO_BACK_N _ _ _ _ _ _ _ _ = _ at step
      unfold scalar.host.pair.tick at step
      rw [ite_eq_left rfl] at step
      obtain ⟨⟨_, _, _, _, _, _⟩, step, done⟩ := bound step
      cases same done
      obtain ⟨_, _, _, _, _, armed, _⟩ := PairTick.go_back_n_ticked step
      exact absurd (still.armed.symm.trans (armed_tick kind armed).tick) (by simp)
    · rw [own'] at step
      refine (tick_touches (active := True) trivial own (old.good now first mem) (counted g mem) which step).any
  | source _ _ _ does =>
    obtain ⟨_, _, _, _, _, _, _, _, at', step, _, rfl⟩ := does
    exact .moves old (old.1.others (Path.at at' ⟨fixed_unpaired step.stepped.choose_spec.2.fixed fun r is => sourceless is step,
      fun _ => sounds (.source step)⟩)) rfl
  | compute _ _ _ _ does => exact ticks does
  | message _ _ _ does => exact ticks does

variable {HeapT M A Y : Type} {r : Setting HeapT M A Y}

/-- **Each step of a host keeps its senders in a good state**, with stages. -/
theorem Sides.step {h : model.TransitionHandler} {id : Nat} {mark : Bool} {seq : U64} {rows : List Recorded} {req : Option scalar.SupersededTimer}
    {res : TransitionResult Rows .host} (own : r.net = net) (now : OccursAt net slot input.privateState.rest) (one : OneSender net) (joined : Joined net)
    (all : Controlled net) (staffed : Staffed net) (separate : Edges.Separate net) (first : net.host_states.val[slot]? = some s₀)
    (time : a.key.time_ns.val ≤ net.stop_time_ns.val) (call : bodies r h h (⟨id, .host, slot⟩ : NodeDescriptor) a mark input seq rows req res)
    (told : h = .HostRemoteArrival → Told net r.values.content a)
    (quiet : h = .HostRemoteArrival → Unheard s₀ r.values.content a input.privateState.rest) (old : Sided net s₀ input.privateState.rest) :
    Keeps' net s₀ input.privateState.rest res.nextState.privateState.rest := by
  have own' := now.occurs.image
  have counted := now.occurs.counted
  have plain : ∀ flow, Bare s₀.roce_selective flow → Bare input.privateState.rest.state.roce_selective flow :=
    fun _ => bare_same (now.recorded first)
  have sounds : ∀ {g g' g₀}, Moved r.HPCC (flattened input.privateState.rest) a g g' → Sound net s₀ g₀ g → Sound net s₀ g₀ g' :=
    fun move => move.sounds own' counted plain time
  have serve : Serves r.image r.port h (⟨id, .host, slot⟩ : NodeDescriptor) a mark input seq rows req res →
      Keeps' net s₀ input.privateState.rest res.nextState.privateState.rest := by
    rintro ⟨p, q, marks, _, _, _, _, _, _, rfl, _, _, _, pick⟩
    split at pick
    · obtain ⟨_, rfl⟩ := pick; exact .quiet old rfl rfl rfl
    · obtain ⟨_, _, _, _, _, _, _, rfl⟩ := pick
      refine .moves old (old.1.linked fun l' is => ?_) rfl
      obtain ⟨l, was, rfl⟩ := Option.map_eq_some_iff.mp (show Option.map _ p.rest.state.pfc = some l' from is)
      exact ⟨l, was, _root_.id, fun w mem i held => ⟨w, mem, held⟩⟩
  have complete : Completes r.image (ports (finishing r.HPCC)) h (⟨id, .host, slot⟩ : NodeDescriptor) a mark input seq rows req res →
      Keeps' net s₀ input.privateState.rest res.nextState.privateState.rest := by
    rintro ⟨p, q, marks, next, reserve, _, _, _, _, _, _, rfl, _, _, _, _, _, _, rfl⟩
    exact .quiet old rfl rfl rfl
  cases h with
  | HostTxReady => exact serve call
  | SwitchTxReady => exact serve call
  | HostTxComplete => exact complete call
  | SwitchTxComplete => exact complete call
  | HostPacketArrival =>
    obtain ⟨p, q, busy, marks, _, _, plan, call⟩ := call
    rw [call.result]
    obtain ⟨_, _, b, _, does, planned⟩ := call.does
    rw [planned]
    cases does with
    | preloaded => exact .quiet old rfl rfl rfl
    | constant _ _ at' size step _ stored =>
      refine .moves old ?_ rfl
      exact old.1.others (stored ▸ .set at' ⟨constant_unpaired step, fun _ => sounds (.constant size step)⟩)
    | tcp _ _ at' one' _ _ prepares _ stored =>
      refine .moves old ?_ rfl
      have mid : ∀ x, (input.privateState.rest.state.generators.val.set _ x)[_]? = some x :=
        fun x => List.getElem?_set_self (List.getElem?_eq_some_iff.mp at').1
      have two := (Path.set (R := fun g g' => Unpaired g' ∧ ∀ g₀, Sound net s₀ g₀ g → Sound net s₀ g₀ g') at'
        ⟨initial_unpaired one', fun _ => sounds (.tcpFirst one')⟩).trans
        (Path.set (mid _) ⟨prepared_unpaired prepares, fun _ => sounds (.tcpSend prepares)⟩)
      rw [List.set_set] at two
      exact old.1.others (stored ▸ two)
  | HostRetransmissionTimeout =>
    rcases call with ⟨_, _, _, _, _, _, _, _, _, _, rest, ops, _, _, renews, _, _, _, _, rfl⟩ | ⟨_, p, q, busy, marks, _, _, plan, call⟩
    · obtain ⟨flow, position, i, g, out, _, index, found, at', step, how⟩ := renews
      cases out with
      | none => obtain ⟨rfl, _⟩ := how; exact .quiet old rfl rfl rfl
      | some new =>
        obtain ⟨_, rfl⟩ := how
        have named := now.occurs.named index found at'
        refine .moves old ?_ rfl
        change Sides net s₀ (input.privateState.rest.state.generators.set position new.generator).val _ _
        rw [alloc.vec.Vec.set_val_eq]
        refine old.1.one at' (fun _ => sounds (.pairTimeout named step)) (fun sleeps => ?_) ?_
        · obtain ⟨r, kind, still, _, bare⟩ := old.1.sleeper sleeps at'
          rcases step with ⟨_, r', kind', live, _⟩ | ⟨r', s, back, _, found, _⟩ | step | step
          · cases kind.symm.trans kind'
            rw [RoceProof.live_timeout_refines] at live
            have := ((RoceProof.expires_iff g r a).mp (same live)).2.2.1
            have := still.sent
            omega
          · obtain ⟨back', borrow⟩ := plain _ bare
            rw [named] at borrow
            have := same (found.symm.trans borrow)
            simp at this
          all_goals
            obtain ⟨_, kind', _⟩ := step
            cases kind.symm.trans kind'
        · rw [own'] at step
          exact (timeout_touches (active := True) named (old.good now first (List.mem_of_getElem? at')) step).any
    · rw [call.result]
      cases call.does with
      | stale => exact .quiet old rfl rfl rfl
      | due R =>
        refine .moves old ?_ rfl
        have := Path.set (R := fun g g' => Unpaired g' ∧ ∀ g₀, Sound net s₀ g₀ g → Sound net s₀ g₀ g') R.sender
          ⟨prepared_unpaired R.prepares, fun _ => sounds (.tcpSend R.prepares)⟩
        rw [← R.stores] at this
        exact old.1.others ((Path.expired_loop (fun due => ⟨expired_unpaired due, fun _ => sounds (.tcpExpire due)⟩) _ _ R.expires).trans this)
  | HostRemoteArrival =>
    obtain ⟨⟨p, q, busy, marks, _, _, plan, timer, call⟩, _⟩ := call
    rw [call.result]
    exact Sides.replies now one joined all (told rfl) separate first time (quiet rfl) old call.does
  | HostPacingTimer =>
    obtain ⟨p, q, busy, marks, _, _, plan, call⟩ := call
    rw [call.result]
    exact Sides.paces now one joined staffed first time old call.does
  | SwitchRemoteArrival =>
    obtain ⟨_, _, _, _, _, call⟩ := call
    exact absurd call.switch (by simp)

end

end DispatchProof.OnSpec
