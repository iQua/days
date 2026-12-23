import Proof.Dispatch.OnSpec.StageWaits
import Proof.Dispatch.OnSpec.HpccLink

/-! # The link of a host with stages

The link of a host keeps, for each class, the set of the queue pairs that wait for it. `LinkSide` says that these are exactly the
pairs whose stage has started and that wait for the link. A pair whose stage has not started has data to send and no tick, but it is
in no set. When its stage starts, its pacer is armed, so it does not wait then either (`Feeds.opens`). `LinkSide.step` proves that each
call of a host keeps this, and `linking` that it holds in every state of a run. -/

namespace DispatchProof.OnSpec

open Aeneas Aeneas.Std Result RustTime DaysExecutor DispatchSpec EventProof FelProof FelProof.Live
open Model Completion SwitchArm HostArm Assembly
open SelectiveProof (Live Held ReceiverInv)

variable {net : image.SimulationImage} {s₀ : image.HostState} {gens gens' : List image.FlowGeneratorState}

/-! ## The starts of stages -/

/-- The stage of the sender at the place `i` has started, or the sender has none. -/
abbrev HasStarted (stages : alloc.vec.Vec (Option image.CollectiveStage)) (i : Nat) : Prop := PfcControl.Host.activeAt stages.deref i = true

theorem started_iff {stages : alloc.vec.Vec (Option image.CollectiveStage)} {i : Nat} : HasStarted stages i ↔ ¬Dormant stages.val i := by
  unfold HasStarted PfcControl.Host.activeAt Dormant
  have same' : stages.deref.val = stages.val := by simp [alloc.vec.Vec.deref]
  rw [same']
  rcases stages.val[i]? with _ | _ | s
  · simp
  · simp
  · simp

/-- **What starts do to the senders and stages of a host.** At each place the sender is the same and its stage started before or not
    at all, or the stage was not started and a pair there has its pacer armed. -/
def Opened (gens gens' : List image.FlowGeneratorState) (stages stages' : Records) : Prop :=
  ∀ (i : Nat) g', gens'[i]? = some g' → ∃ g, gens[i]? = some g ∧ (g' = g ∧ (Dormant stages' i ↔ Dormant stages i) ∨
    Dormant stages i ∧ (∀ r', g'.kind = .Roce r' → r'.pacer_armed = true ∧ g'.flow = g.flow ∧ ∃ r, g.kind = .Roce r) ∧
      ∀ q', g'.kind = .Hpcc q' → q'.pacer_armed = true ∧ ∃ q, g.kind = .Hpcc q)

theorem Opened.trans {gens'' : List image.FlowGeneratorState} {stages stages' stages'' : Records} (one : Opened gens gens' stages stages')
    (two : Opened gens' gens'' stages' stages'') : Opened gens gens'' stages stages'' := by
  intro i g2 at2
  obtain ⟨g1, at1, second⟩ := two i g2 at2
  obtain ⟨g, at', first⟩ := one i g1 at1
  refine ⟨g, at', ?_⟩
  rcases second with ⟨rfl, same2⟩ | ⟨off, armed⟩
  · rcases first with ⟨rfl, same1⟩ | first
    · exact .inl ⟨rfl, same2.trans same1⟩
    · exact .inr first
  · rcases first with ⟨rfl, same1⟩ | ⟨off', armed'⟩
    · exact .inr ⟨same1.mp off, armed⟩
    · refine .inr ⟨off', fun r2 kind2 => ?_, fun q2 kind2 => ?_⟩
      · obtain ⟨on, flow2, r1, kind1⟩ := armed.1 r2 kind2
        obtain ⟨_, flow1, rest⟩ := armed'.1 r1 kind1
        exact ⟨on, flow2.trans flow1, rest⟩
      · obtain ⟨on, q1, kind1⟩ := armed.2 q2 kind2
        exact ⟨on, (armed'.2 q1 kind1).2⟩

/-- **The counts and the starts of one event.** -/
theorem Feeds.opens {node : event.NodeId} {now : U64} {sel : Option roce_selective.HostSelectiveRoceState} {side flow step} {t t' : Tables}
    {ms : List Begun} (all : Feeds net node now sel side flow step t ms t') : Opened t.senders t'.senders t.stages t'.stages := by
  obtain ⟨stages, counts, starts⟩ := all
  have mid : Opened t.senders t.senders t.stages stages := fun i g at' => ⟨g, at', .inl ⟨rfl, counts.dormant, fun ⟨s, was, off⟩ => by
    obtain ⟨s', there, live, _⟩ := counts.counts i s was
    exact ⟨s', there, live.trans off⟩⟩⟩
  rcases starts with ⟨_, _, rfl⟩ | starts
  · exact mid
  refine mid.trans ?_
  have launched : ∀ {t t' : Tables} {ms}, Launched net node now sel t ms t' → Opened t.senders t'.senders t.stages t'.stages := by
    intro t t' ms all
    induction all with
    | done => exact fun i g at' => ⟨g, at', .inl ⟨rfl, Iff.rfl⟩⟩
    | @more t t' m ms p g s port first sender stage launch rest ih =>
      refine Opened.trans (fun i g' at' => ?_) ih
      by_cases here : p = i
      · subst here
        rw [List.getElem?_set_self (List.getElem?_eq_some_iff.mp sender).1] at at'
        cases at'
        refine ⟨g, sender, .inr ⟨⟨s, stage, first.off stage⟩, fun r' kind' => ?_, fun q' kind' => ?_⟩⟩
        · cases launch with
          | timer is => exact absurd is (by rw [show g.kind = _ from kind']; simp [StageProof.classify])
          | pair kind => cases kind'; exact ⟨rfl, rfl, _, kind⟩
          | selective kind => cases kind'; exact ⟨rfl, rfl, _, kind⟩
          | hpcc | window => cases kind'
        · cases launch with
          | timer is => exact absurd is (by rw [show g.kind = _ from kind']; simp [StageProof.classify])
          | hpcc kind arms => cases kind'; subst arms; exact ⟨rfl, _, kind⟩
          | _ => cases kind'
      · rw [List.getElem?_set_ne here] at at'
        refine ⟨g', at', .inl ⟨rfl, fun d => d.set.2, fun ⟨s1, was, off⟩ => ⟨s1, ?_, off⟩⟩⟩
        rw [List.getElem?_set_ne here]; exact was
  exact launched starts

/-- A pair with an armed pacer does not wait for the link. -/
theorem armed_stalled {g : image.FlowGeneratorState} {r : image.RoceGenerator} (on : r.pacer_armed = true) : ¬Stalled g r := by
  simp [Stalled, PfcControl.HostRole.ParkedWork, PfcControl.Grid.senderState, PfcControl.Grid.pacerFor, on]

theorem armed_held {g : image.FlowGeneratorState} {r : image.RoceGenerator} {s : roce_selective.RoceSelectiveSenderState}
    (on : r.pacer_armed = true) : ¬Held g r s := by
  simp [Held, SelectiveProof.waitsOn, SelectiveProof.selectiveSenderState, SelectiveProof.selectivePacer, on]

section
variable {stages stages' : alloc.vec.Vec (Option image.CollectiveStage)} {sel : Option roce_selective.HostSelectiveRoceState}
  {link : Option image.HostPfcState}

theorem _root_.DispatchProof.HostArm.LinkSound.opened {l : image.HostPfcState} (old : LinkSound net s₀ gens stages.deref l)
    (opens : Opened gens gens' stages.val stages'.val) :
    LinkSound net s₀ gens' stages'.deref l := by
  refine ⟨old.sets, old.order, fun i g₀ r₀ g' r' cls at₀ kind₀ bare class' at' kind' c w there => ?_,
    fun i g₀ q₀ g' q' cls at₀ kind₀ class' at' kind' c w there => ?_⟩ <;> obtain ⟨g, was, ⟨rfl, same'⟩ | ⟨off, armed⟩⟩ := opens i g' at'
  · refine (old.stalled i g₀ r₀ g' r' cls at₀ kind₀ bare class' was kind' c w there).trans ?_
    change _ ∧ HasStarted stages i ∧ _ ↔ _ ∧ HasStarted stages' i ∧ _
    rw [started_iff, started_iff, same']
  · obtain ⟨on, _, r, kind⟩ := armed.1 r' kind'
    have before := old.stalled i g₀ r₀ g r cls at₀ kind₀ bare class' was kind c w there
    exact ⟨fun h => absurd off (started_iff.mp (before.mp h).2.1), fun h => absurd h.2.2 (armed_stalled on)⟩
  · refine (old.halted i g₀ q₀ g' q' cls at₀ kind₀ class' was kind' c w there).trans ?_
    change _ ∧ HasStarted stages i ∧ _ ↔ _ ∧ HasStarted stages' i ∧ _
    rw [started_iff, started_iff, same']
  · obtain ⟨on, q, kind⟩ := armed.2 q' kind'
    have before := old.halted i g₀ q₀ g q cls at₀ kind₀ class' was kind c w there
    exact ⟨fun h => absurd off (started_iff.mp (before.mp h).2.1), fun h => absurd h.2.2 (Holding.awake on)⟩

theorem HeldSets.opened (old : HeldSets net (HasStarted stages) gens sel link) (opens : Opened gens gens' stages.val stages'.val) :
    HeldSets net (HasStarted stages') gens' sel link := by
  intro l is i g' r' s cls at' kind' look class' c w there
  obtain ⟨g, was, ⟨rfl, same'⟩ | ⟨asleep, armed⟩⟩ := opens i g' at'
  · refine (old l is i g' r' s cls was kind' look class' c w there).trans ?_
    rw [started_iff, started_iff, same']
  · obtain ⟨on, flow, r, kind⟩ := armed.1 r' kind'
    have before := old l is i g r s cls was kind (flow ▸ look) (flow ▸ class') c w there
    exact ⟨fun h => absurd asleep (started_iff.mp (before.mp h).2.1), fun h => absurd h.2.2 (armed_held on)⟩

end

/-! ## The link of a host -/

/-- **The set of a class holds exactly the queue pairs of the class whose stage has started and that wait for the link**: `plain` for
    Go-back-N and HPCC, `pairs` for selective recovery. -/
structure LinkSide (net : image.SimulationImage) (s₀ : image.HostState) (k : HostArm.Kept) : Prop where
  plain : ∀ l, k.state.pfc = some l → LinkSound net s₀ k.state.generators.val k.state.stages.deref l
  pairs : HeldSets net (HasStarted k.state.stages) k.state.generators.val k.state.roce_selective k.state.pfc

/-- The step changes nothing of a pair that the link reads. -/
def Unmoved (g g' : image.FlowGeneratorState) : Prop := Quiet g g' ∧ Carry g g'

theorem Unmoved.none {g g' : image.FlowGeneratorState} (other : Apart g') : Unmoved g g' := ⟨.none other, .none other.1⟩

theorem Path.mono {R S : image.FlowGeneratorState → image.FlowGeneratorState → Prop} (one : ∀ {g g'}, R g g' → S g g') (path : Path R gens gens') :
    Path S gens gens' := List.Forall₂.imp (fun _ _ all => Relation.ReflTransGen.mono (p := S) (fun _ _ => one) _ _ all) path

namespace LinkSide

variable {k k' : HostArm.Kept}

/-- With the valid state of the senders this is the whole state of the pairs with selective records. -/
theorem whole (old : LinkSide net s₀ k) (side : Sided net s₀ k) :
    Recovers false net (HasStarted k.state.stages) k.state.generators.val k.state.roce_selective k.state.pfc :=
  ⟨side.pairs.live, fun _ => side.sides.order, fun _ => old.pairs, side.pairs.receivers⟩

/-- A step that moves no pair into a wait or out of one, and no set of the link. -/
theorem quiet (old : LinkSide net s₀ k) (k' : HostArm.Kept) (path : Path Unmoved k.state.generators.val k'.state.generators.val)
    (stages : k'.state.stages = k.state.stages) (records : k'.state.roce_selective = k.state.roce_selective)
    (sets : ∀ l', k'.state.pfc = some l' → ∃ l, k.state.pfc = some l ∧ l'.paused_by_controller = l.paused_by_controller ∧
      l'.pause_parked = l.pause_parked) : LinkSide net s₀ k' := by
  refine ⟨fun l' is => ?_, ?_⟩
  · obtain ⟨l, was, controllers, parked⟩ := sets l' is
    rw [stages]
    exact LinkSound.quiet (old.plain l was) controllers parked (Path.mono And.left path)
  · rw [stages]
    exact old.pairs.carry (Path.mono And.right path) (fun _ => by rw [records]) fun l' is => by
      obtain ⟨l, was, _, parked⟩ := sets l' is; exact ⟨l, was, parked⟩

theorem moves (old : LinkSide net s₀ k) (k' : HostArm.Kept)
    (path : Path Unmoved k.state.generators.val k'.state.generators.val) (stages : k'.state.stages = k.state.stages)
    (records : k'.state.roce_selective = k.state.roce_selective) (link : k'.state.pfc = k.state.pfc) : LinkSide net s₀ k' :=
  old.quiet k' path stages records fun l' is => ⟨l', link ▸ is, rfl, rfl⟩

theorem still (old : LinkSide net s₀ k) (k' : HostArm.Kept) (gens : k'.state.generators = k.state.generators)
    (stages : k'.state.stages = k.state.stages) (records : k'.state.roce_selective = k.state.roce_selective) (link : k'.state.pfc = k.state.pfc) :
    LinkSide net s₀ k' := ⟨by rw [gens, stages, link]; exact old.plain, by rw [gens, stages, records, link]; exact old.pairs⟩

/-- **A step of the sender at `position`.** -/
theorem one (old : LinkSide net s₀ k) (sound : List.Forall₂ (Sound net s₀) s₀.generators.val k.state.generators.val)
    (plain : ∀ flow, Bare s₀.roce_selective flow → Bare k.state.roce_selective flow)
    (before : ∀ {i : Nat} {g}, k.state.generators.val[i]? = some g → ∃ g₀, s₀.generators.val[i]? = some g₀ ∧ g₀.flow = g.flow)
    (k' : HostArm.Kept) (position : Usize)
    (g g' : image.FlowGeneratorState) (at' : k.state.generators.val[position.val]? = some g)
    (gens : k'.state.generators = k.state.generators.set position g') (stages : k'.state.stages = k.state.stages)
    (touch : Touches k.state.pfc k'.state.pfc position (Agrees net k.state.roce_selective (HasStarted k.state.stages position.val) g g'))
    (pairs : Recovers false net (HasStarted k.state.stages) (k.state.generators.val.set position.val g') k'.state.roce_selective k'.state.pfc) :
    LinkSide net s₀ k' := by
  have list : k'.state.generators.val = k.state.generators.val.set position.val g' := by rw [gens, alloc.vec.Vec.set_val_eq]
  refine ⟨fun l' is => ?_, ?_⟩
  · rw [list, stages]
    exact LinkSound.one old.plain sound plain before at' touch l' is
  · rw [list, stages]; exact pairs.held rfl

/-- A step of a sender without a record. -/
theorem other (old : LinkSide net s₀ k) (side : Sided net s₀ k)
    (plain : ∀ flow, Bare s₀.roce_selective flow → Bare k.state.roce_selective flow)
    (before : ∀ {i : Nat} {g}, k.state.generators.val[i]? = some g → ∃ g₀, s₀.generators.val[i]? = some g₀ ∧ g₀.flow = g.flow)
    (single : ∀ (i j : Nat) g g', k.state.generators.val[i]? = some g → k.state.generators.val[j]? = some g' → g.flow = g'.flow → i = j)
    (k' : HostArm.Kept) (position : Usize) (g g' : image.FlowGeneratorState) (at' : k.state.generators.val[position.val]? = some g)
    (gens : k'.state.generators = k.state.generators.set position g') (stages : k'.state.stages = k.state.stages)
    (records : k'.state.roce_selective = k.state.roce_selective)
    (touch : Touches k.state.pfc k'.state.pfc position (Agrees net k.state.roce_selective (HasStarted k.state.stages position.val) g g'))
    (bare : ∀ r', g'.kind = .Roce r' → recordFor k.state.roce_selective g'.flow = none) : LinkSide net s₀ k' :=
  old.one side.sides.sound plain before k' position g g' at' gens stages touch
    (Recovers.one (old.whole side) (g' := g') at' single (fun _ _ => by rw [records]) (records ▸ side.pairs.receivers) (fun _ => touch.any)
      fun r' s' kind look => by rw [records, bare r' kind] at look; cases look)

/-- A host that sends pays at most for the packet. -/
theorem serves {HeapT M A Y : Type} {r : Setting HeapT M A Y} {write} {h : model.TransitionHandler} {a : Raw} {mark : Bool}
    {id slot : Nat} {input : RoleState Rows .host} {seq : U64} {rows : List Recorded} {req : Option scalar.SupersededTimer}
    {res : TransitionResult Rows .host} (old : LinkSide net s₀ input.privateState.rest)
    (call : Serves r.image (writing write r.port) h (⟨id, .host, slot⟩ : NodeDescriptor) a mark input seq rows req res) :
    LinkSide net s₀ res.nextState.privateState.rest := by
  obtain ⟨p, q, marks, _, _, _, _, _, _, rfl, _, _, _, pick⟩ := call
  split at pick
  · obtain ⟨_, rfl⟩ := pick; exact old.still _ rfl rfl rfl rfl
  · obtain ⟨_, _, _, _, _, _, _, rfl⟩ := pick
    refine old.quiet _ (.refl _) rfl rfl fun l' is => ?_
    obtain ⟨l, was, rfl⟩ := Option.map_eq_some_iff.mp (show Option.map _ p.rest.state.pfc = some l' from is)
    exact ⟨l, was, rfl, rfl⟩

/-- A timeout of a TCP sender. -/
theorem expires {input : RoleState Rows .host} {a : Raw} {plan : Plan HostArm.Kept} (old : LinkSide net s₀ input.privateState.rest)
    (does : TcpTimeout.Timeouts input a plan) : LinkSide net s₀ plan.rest := by
  cases does with
  | stale => exact old.still _ rfl rfl rfl rfl
  | due R =>
    refine old.moves _ ((Path.expired_loop (fun due => .none (expired_apart due)) _ _ R.expires).trans ?_) rfl rfl rfl
    have := Path.set (R := Unmoved) R.sender (.none (prepared_apart R.prepares))
    rw [← R.stores] at this
    exact this

/-- **The counts and the starts of an event.** -/
theorem opened (mid : LinkSide net s₀ k) (opens : Opened k.state.generators.val k'.state.generators.val k.state.stages.val k'.state.stages.val)
    (records : k'.state.roce_selective = k.state.roce_selective) (link : k'.state.pfc = k.state.pfc) : LinkSide net s₀ k' :=
  ⟨fun l is => (mid.plain l (link ▸ is)).opened opens, by rw [records, link]; exact mid.pairs.opened opens⟩

/-- A present queue pair was one in the image. -/
theorem _root_.DispatchProof.OnSpec.OccursAt.paired {slot : Nat} (now : OccursAt net slot k) (first : net.host_states.val[slot]? = some s₀) {i : Nat}
    {g : image.FlowGeneratorState} (at' : k.state.generators.val[i]? = some g) (pair : QueuePair g) :
    ∃ g₀, s₀.generators.val[i]? = some g₀ ∧ QueuePair g₀ := by
  obtain ⟨g₀, at₀, eq⟩ := now.fixed_at first at'
  refine ⟨g₀, at₀, ?_⟩
  have kinds := congrArg Prod.snd eq
  unfold QueuePair at pair ⊢
  rcases pair with ⟨r, is⟩ | ⟨q, is⟩ <;> simp only [fixedOf, is] at kinds <;> cases kind : g₀.kind <;> rw [kind] at kinds <;>
    first | cases kinds | exact .inl ⟨_, rfl⟩ | exact .inr ⟨_, rfl⟩

section
variable {input : RoleState Rows .host} {first : Plan HostArm.Kept} {i : stage_index.HostStageSlot} {c : Board} {ms : List Begun}
  {a : Raw} {slot : Nat} {sel : Option roce_selective.HostSelectiveRoceState}

/-- The counts and the starts after the step `first`. -/
theorem fed {side flow step} (mid : LinkSide net s₀ first.rest)
    (feeds : Feeds net a.target a.key.time_ns sel side flow step (tablesOf (boardAfter input first i)) ms (tablesOf c)) :
    LinkSide net s₀ (withStarts first i c ms).rest :=
  mid.opened (show Opened first.rest.state.generators.val c.senders.val first.rest.state.stages.val c.stages.val from feeds.opens) rfl rfl

/-- The counts and the starts after the feedback of a pair, which moved it from `g` to `g'`. -/
theorem follows {ended} {packet : image.PacketDescriptor} {position : Usize} {g g' : image.FlowGeneratorState}
    (now : OccursAt net slot input.privateState.rest) (one : OneSender net) (joined : Joined net) (index : input.privateState.rest.index = some i)
    (found : stage_index.HostStageIndex.first_generator i.index packet.flow = ok (some position, i.index))
    (at' : input.privateState.rest.state.generators.val[position.val]? = some g) (flow : g'.flow = g.flow) (other : ∀ t, g'.kind ≠ .Tcp t)
    (gens : first.rest.state.generators = input.privateState.rest.state.generators.set position g')
    (within : Within input.privateState.rest.state.stages.val) (stages : first.rest.state.stages = input.privateState.rest.state.stages)
    (starts : PairFollows net a.target a.key.time_ns sel ended packet (boardAfter input first i) ms c)
    (mid : LinkSide net s₀ first.rest) : LinkSide net s₀ (withStarts first i c ms).rest := by
  rcases follows_feeds now one joined index found at' flow other gens within stages starts with ⟨_, rfl, rfl⟩ | ⟨_, feeds⟩
  · exact mid.still _ rfl rfl rfl rfl
  · exact mid.fed feeds

end

section
variable {input : RoleState Rows .host} {plan : Plan HostArm.Kept} {timer : Option ArmedTimer} {a : Raw} {slot : Nat} {content : Sent}
  {carried : Carried}

/-- **What the shared handler of an arriving packet does to the link.** -/
theorem replies {HPCC : Bool} (now : OccursAt net slot input.privateState.rest) (one : OneSender net) (joined : Joined net) (all : Controlled net)
    (told : Told net content a) (separate : Edges.Separate net) (first : net.host_states.val[slot]? = some s₀)
    (remote : a.kind = .RemoteArrival) (low : a.key.phase.val = 0) (side : Sided net s₀ input.privateState.rest)
    (does : hostReplies HPCC content carried .host input a plan timer)
    (old : LinkSide net s₀ input.privateState.rest) : LinkSide net s₀ plan.rest := by
  have own' := now.occurs.image
  have counted := now.occurs.counted
  have sound := side.sides.sound
  have plain : ∀ flow, Bare s₀.roce_selective flow → Bare input.privateState.rest.state.roce_selective flow :=
    fun _ => bare_same (now.recorded first)
  have good := fun {g : image.FlowGeneratorState} (mem : g ∈ input.privateState.rest.state.generators.val) => side.good now first mem
  have single := now.single one
  have still := old.still
  have moves := old.moves
  have step := old.one sound plain (now.before first)
  have other := old.other side plain (now.before first) single
  obtain ⟨kind, does⟩ := does
  cases kind with
  | plain => obtain ⟨_, _, _, _, _, _, rfl, _⟩ := does; exact still _ rfl rfl rfl rfl
  | dcqcn =>
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, rfl, _⟩ := does; exact still _ rfl rfl rfl rfl
  | tcpData =>
    obtain ⟨packet, header, i, advance, first, ms, c, takes, arrived, rfl⟩ := does
    rw [own'] at arrived
    have ⟨index, stages, senders, link, records⟩ : input.privateState.rest.index = some i ∧ first.rest.state.stages = input.privateState.rest.state.stages ∧
        first.rest.state.generators = input.privateState.rest.state.generators ∧ first.rest.state.pfc = input.privateState.rest.state.pfc ∧
        first.rest.state.roce_selective = input.privateState.rest.state.roce_selective := by
      cases takes with | takes _ _ _ index => exact ⟨index, rfl, rfl, rfl, rfl⟩
    exact (still first.rest senders stages records link).fed (arrived.feeds (hosted_after now one joined index senders stages) rfl)
  | tcpAck =>
    obtain ⟨packet, header, i, gs, note, first, b, ms, c, credits, counts, starts, rfl⟩ := does
    obtain ⟨mid, stages, index, later⟩ : LinkSide net s₀ first.rest ∧ first.rest.state.stages = input.privateState.rest.state.stages ∧
        first.rest.index = some i ∧ first.join.later = [] := by
      cases credits with
      | rests hears _ => exact ⟨moves _ (Path.at hears.sender (.none (heard_apart hears.step))) rfl rfl rfl, rfl, hears.index, rfl⟩
      | sends hears _ _ _ prepares =>
        have mid : ∀ x, (input.privateState.rest.state.generators.set _ x).val[_]? = some x := fun x => by
          rw [alloc.vec.Vec.set_val_eq]; exact List.getElem?_set_self (List.getElem?_eq_some_iff.mp hears.sender).1
        exact ⟨moves _ ((Path.at hears.sender (.none (heard_apart hears.step))).trans (Path.at (mid _) (.none (prepared_apart prepares))))
          rfl rfl rfl, rfl, hears.index, rfl⟩
    by_cases last : lastAck note header = none
    · obtain rfl := unstaged_step (.inl last) counts
      have quiet : withStarts first i c ms = first := by
        obtain ⟨rfl, rfl⟩ := unstaged_ensues rfl starts
        refine Eq.trans ?_ (withStarts_quiet (input := input) index later)
        simp only [boardAfter, stages]
      rw [quiet]
      exact mid
    · exact mid.fed (ack_feeds now one joined all side.within credits counts starts last)
  | roceData =>
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, i, ms, c, _, _, _, _, _, _, _, _, _, _, _, _, _, _, index, rfl, starts, rfl, _⟩ := does
    rw [own'] at starts
    exact fed (still _ rfl rfl rfl rfl) (starts.feeds (hosted_after now one joined index rfl rfl) rfl)
  | plainFeedback =>
    obtain ⟨_, _, count, _, _, _, _, _, how, rfl, _⟩ := does
    rcases how with ⟨_, g, _, at', _, rfl, _⟩ | ⟨_, _, rfl, _⟩
    · exact moves _ (Path.at at' ⟨⟨fun r is => ⟨r, is, Iff.rfl⟩, fun q is => ⟨q, is, Iff.rfl⟩⟩, .tallied⟩) rfl rfl rfl
    · exact still _ rfl rfl rfl rfl
  | cnp =>
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, at', step, rfl, _⟩ := does
    refine moves _ (Path.at at' (.none (fixed_apart (feedback_cut step).1.1 ?_))) rfl rfl rfl
    obtain ⟨_, other⟩ := noticed step
    exact ⟨fun r is => (nomatch is.symm.trans other), fun q is => nomatch is.symm.trans other⟩
  | roceFeedback =>
    obtain ⟨packet, header, nack, _, position, i, g, out, c, ms, first', brings, what, index, found, at', class', step, rfl, starts, rfl, _⟩ := does
    rw [own'] at starts class'
    have own := now.occurs.named index found at'
    have feedback : kindOf packet.kind = .feedback := by rw [what]; cases nack <;> rfl
    have cumulative := told.cumulative separate brings (n := header.acknowledgment.val) feedback (by unfold edgeOf; rw [what]; cases nack <;> rfl)
    have bare := now.bare _ cumulative
    have ⟨r, _, _, _, _, kind, _⟩ := step
    have K := HostArm.Reacts.fixed step
    refine follows now one joined index found at' K.1 (fun t is => by cases K.2.symm.trans is) rfl side.within rfl starts ?_
    exact other _ position g out.generator at' rfl rfl rfl
      (acked_link (own ▸ class') step kind (good (List.mem_of_getElem? at') r kind (own ▸ bare))) fun r' _ => bare_record (K.1.trans own ▸ bare)
  | selectiveData =>
    obtain ⟨_, _, sel, position, _, r', _, _, _, _, _, _, _, _, _, _, i, ms, c, _, _, data, some', chosen, _, _, arrive, _, _, index, rfl, starts, rfl, _⟩ := does
    rw [own'] at starts
    refine fed ⟨old.plain, (?_ : Recovers false net _ _ _ _).held rfl⟩ (starts.feeds (hosted_after now one joined index rfl rfl) rfl)
    refine Recovers.carry (old.whole side) (.refl _) (fun flow => ?_) (fun state' is q mem => ?_) fun _ l' is => ⟨l', is, rfl⟩
    · exact (recordFor_senders _).trans (by rw [← some'])
    · cases Option.some.inj is
      rcases List.mem_or_eq_of_mem_set (by simpa using mem) with mem | rfl
      · exact side.pairs.receivers sel some' q mem
      · exact (arrive_received (side.pairs.receivers sel some' _ (List.mem_of_getElem? chosen.2)) data arrive).2
  | selectiveFeedback =>
    obtain ⟨packet, said, position, i, g, out, c, ms, _, brings, spoken, index, found, at', step', rfl, starts, rfl, _⟩ := does
    rw [own'] at starts step'
    have own := now.occurs.named index found at'
    have K := SelectiveReacts.keeps own step'
    have other' : ∀ t, out.generator.kind ≠ .Tcp t := by
      intro t is
      obtain ⟨r, kind, _⟩ := K.token
      have := congrArg Prod.snd K.fixed
      simp only [fixedOf, is, kind] at this
      cases this
    refine follows now one joined index found at' K.flow other' rfl side.within rfl starts ?_
    refine step _ position g out.generator at' rfl rfl ?_ (Recovers.feeds (old.whole side) at' single own step')
    obtain ⟨_, _, _, _, _, _, _, _, kind, looks, _, link, _⟩ := step'
    refine .other (unpark_touches link) (fun r _ _ bare => ?_) fun q is => nomatch kind.symm.trans is
    obtain ⟨back, borrow⟩ := bare
    rw [own] at borrow
    have := same (looks.symm.trans borrow)
    simp at this
  | hpccData =>
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, i, ms, c, _, _, _, _, _, _, _, _, _, _, index, rfl, starts, rfl, _⟩ := does
    rw [own'] at starts
    exact fed (still _ rfl rfl rfl rfl) (starts.feeds (hosted_after now one joined index rfl rfl) rfl)
  | hpccFeedback =>
    obtain ⟨_, packet, header, nack, hops, position, i, g, out, c, ms, first', _, _, _, index, found, at', step, rfl, starts, rfl, _⟩ := does
    rw [own'] at starts step
    have own := now.occurs.named index found at'
    have ⟨_, _, q, _, _, _, _, _, _, kind, _⟩ := step
    obtain ⟨_, K⟩ := step.keeps
    have holding := side.window now first (List.mem_of_getElem? at') kind
    refine follows now one joined index found at' K.flow (fun t is => by cases K.after.symm.trans is) rfl side.within rfl starts ?_
    exact other _ position g out.generator at' rfl rfl rfl (hpcc_acked_link holding kind own step) fun r' is => nomatch K.after.symm.trans is
  | pause =>
    obtain ⟨_, header, link, change, sets, _, _, _, left, after', _, _, _, port, _, commands, _, resumed, rfl, _⟩ := does
    have link' := old.plain link port
    have ascends : ∀ c ∈ sets.val, Ascending c := ascending_after link'.sets fun mask before _ =>
      (commanded_sound remote low link'.sets commands mask before).2.2
    unfold Resumed at resumed
    split at resumed
    · obtain ⟨_, class', positions, _, _, _, _, at', all, starts, _, is⟩ := resumed
      obtain ⟨order, sets'⟩ := released_class link'.order at' is
      rw [← positions_all all] at sets'
      refine ⟨fun l' is => ?_, (Recovers.revived (old.whole side) counted (awakens (fun _ _ => rfl) starts) fun _ l' some' => ?_).held rfl⟩
      · obtain rfl := Option.some.inj is
        exact LinkSound.revived link' sound plain (awakens (fun _ _ => rfl) starts) ascends order sets'
      · cases Option.some.inj some'
        exact ⟨link, port, order, sets'⟩
    · obtain ⟨_, _, rfl, rfl, _⟩ := resumed
      refine ⟨fun l' is => ?_, (Recovers.carry (old.whole side) (.refl _) (fun _ => rfl) side.pairs.receivers fun _ l' some' => ?_).held rfl⟩
      · obtain rfl := Option.some.inj is
        exact ⟨ascends, link'.order, link'.stalled, link'.halted⟩
      · cases Option.some.inj some'
        exact ⟨link, port, rfl⟩
  | credit =>
    obtain ⟨_, _, link, credit, link1, _, _, _, _, positions, left, after', _, _, _, _, port, refund, _, _, _, unparks, starts, rfl, _⟩ := does
    have link' := old.plain link port
    obtain ⟨sets, parked⟩ : link1.paused_by_controller = link.paused_by_controller ∧ link1.pause_parked = link.pause_parked :=
      refund_sets refund
    obtain ⟨_, order, moves⟩ := unparks.wakes (parked ▸ link'.order)
    have moves : ∀ (c : Nat) w', left.val[c]? = some w' → ∃ w, link.pause_parked.val[c]? = some w ∧
        ∀ j, (∃ c₀, ∀ (c1 : Nat) v, link.pause_parked.val[c1]? = some v → j ∈ members v → c1 = c₀) →
          (j ∈ members w' ↔ j ∈ members w ∧ j ∉ positions.val.map UScalar.val) := fun c w' at' => by
      obtain ⟨w, there, rel⟩ := moves c w' at'
      exact ⟨w, parked ▸ there, fun j _ => rel j⟩
    refine ⟨fun l' is => ?_, (Recovers.revived (old.whole side) counted (awakens (fun _ _ => rfl) starts) fun _ l' some' => ?_).held rfl⟩
    · obtain rfl := Option.some.inj is
      exact LinkSound.revived link' sound plain (awakens (fun _ _ => rfl) starts) (sets ▸ link'.sets) order moves
    · cases Option.some.inj some'
      exact ⟨link, port, order, moves⟩
  | notice =>
    obtain ⟨packet, i, stages, index, causes, c, ms, brings, kind, has, counts, starts, rfl, _⟩ := does
    rw [own'] at starts
    have feeds := Arrived.feeds (now.hosted one joined has (portIn input)) rfl ⟨stages, index, causes, counts, starts⟩
    exact old.opened feeds.opens rfl rfl

/-- **What a pacing timer does to the link.** A pair whose stage has not started has no tick, because its pacer is off. -/
theorem paces {HPCC : Bool} {image : SimulationImage Rows} {timed : Nat → Option Content} (now : OccursAt net slot input.privateState.rest) (one : OneSender net)
    (joined : Joined net) (staffed : Staffed net) (first : net.host_states.val[slot]? = some s₀)
    (flowed : ∀ s ∈ net.host_states.val, ∀ g ∈ s.generators.val, ∃ f, flowOf net g.flow = some f)
    (side : Sided net s₀ input.privateState.rest) (does : Paces HPCC image timed .host input a plan)
    (old : LinkSide net s₀ input.privateState.rest) : LinkSide net s₀ plan.rest := by
  have own' := now.occurs.image
  have counted := now.occurs.counted
  have sound := side.sides.sound
  have plain : ∀ flow, Bare s₀.roce_selective flow → Bare input.privateState.rest.state.roce_selective flow :=
    fun _ => bare_same (now.recorded first)
  have single := now.single one
  have ticks : ∀ {message flow b mark}, StageTicks message flow input.privateState.rest (portIn input) a b mark →
      LinkSide net s₀ (takes input a none b mark).rest := by
    intro message flow b mark does
    obtain ⟨i, position, g, g', op, c, ms, has, at', own, ⟨_, constant⟩, E, feeds, rfl, rfl⟩ := timer_feeds now one joined staffed side.within does
    have rests : Apart g' := by
      refine ⟨fun r' is' => ?_, fun r' is' => ?_⟩ <;> cases E with
      | compute => cases constant.symm.trans is'
      | message => simp [StageProof.sent, constant] at is'
    let k := input.privateState.rest
    have mid : LinkSide net s₀ { k with state := { k.state with generators := k.state.generators.set position g' } } :=
      old.moves _ (Path.at at' (.none rests)) rfl rfl rfl
    refine mid.opened ?_ rfl rfl
    have opens := feeds.opens
    rw [← alloc.vec.Vec.set_val_eq] at opens
    exact opens
  obtain ⟨own, b, mark, does, rfl⟩ := does
  cases does with
  | pair _ _ does =>
    obtain ⟨found, position, g, _, _, g', _, _, _, _, finds, at', which, size, step, rfl⟩ := does
    have mem := List.mem_of_getElem? at'
    have own := now.occurs.named finds.choose_spec.1 finds.choose_spec.2 at'
    rw [own'] at step
    obtain ⟨fixed, _⟩ := tick_keeps own which (counted g mem) step
    have touch := fun (active : Prop) (runs : active) => tick_touches runs own (side.good now first mem)
      (fun _ => side.window now first mem) (counted g mem) which step
    obtain ⟨record, _, borrow⟩ := looks_record which
    by_cases pair : QueuePair g
    · have runs : HasStarted input.privateState.rest.state.stages position.val := started_iff.mpr fun dormant => by
        obtain ⟨g₀, at₀, kind₀⟩ := now.paired first at' pair
        exact (side.sides.asleep _ g ⟨dormant, g₀, at₀, kind₀⟩ at').ticks step
      rcases _root_.id pair with ⟨r, kind⟩ | ⟨q, kind⟩
      swap
      · rw [transport_hpcc kind, tick_hpcc] at step
        obtain ⟨⟨_, _, _, _, _⟩, _, eq⟩ := bound step
        cases same eq
        exact old.other side plain (now.before first) single _ position g g' at' rfl rfl rfl (touch _ runs) fun r' is =>
          absurd is (fixed_unpaired fixed (fun r is => nomatch kind.symm.trans is) r')
      have flow : g'.flow = _ := (congrArg Prod.fst fixed).trans own
      cases found with
      | none =>
        unfold scalar.host.pair.tick at step
        rw [kind] at step
        change (if scalar.host.pair.GO_BACK_N = scalar.host.pair.GO_BACK_N then _ else _) = _ at step
        rw [ite_eq_left (by rfl)] at step
        obtain ⟨⟨_, _, _, _, _, _⟩, _, eq⟩ := bound step
        cases same eq
        exact old.other side plain (now.before first) single _ position g g' at' rfl rfl rfl (touch _ runs) fun r' _ => by rw [flow]; exact record
      | some s =>
        have repeats := step
        rw [kind] at repeats
        change scalar.host.pair.tick scalar.host.pair.SELECTIVE _ _ _ _ _ _ _ _ = _ at repeats
        unfold scalar.host.pair.tick at repeats
        rw [ite_eq_right (by simp [scalar.host.pair.SELECTIVE, scalar.host.pair.GO_BACK_N]), ite_eq_left (by rfl)] at repeats
        obtain ⟨cls, class'⟩ := sender_class flowed (id := 0) (input := input) (fun s₁ first' => by
          cases first.symm.trans first'; exact sound) now at'
        exact old.one sound plain (now.before first) _ position g g' at' rfl rfl (touch _ runs)
          (Recovers.ticks (old.whole side) at' single (own ▸ class') own kind fixed runs borrow repeats)
    · have other : Touches input.privateState.rest.state.pfc _ position (Agrees net input.privateState.rest.state.roce_selective
          (HasStarted input.privateState.rest.state.stages position.val) g g') :=
        .other (touch True trivial).any (fun r is => absurd (.inl ⟨r, is⟩) pair) fun q is => pair (.inr ⟨q, is⟩)
      refine old.other side plain (now.before first) single _ position g g' at' rfl rfl ?_ other fun r' is =>
        absurd is (fixed_unpaired fixed (fun r is => pair (.inl ⟨r, is⟩)) r')
      by_cases swift : ∃ q, g.kind = .Swift q
      · obtain ⟨q, kind⟩ := swift
        rw [transport_swift kind, tick_swift] at step
        obtain ⟨⟨_, _, _, _, _, _⟩, _, eq⟩ := bound step
        cases same eq; rfl
      rw [transport_other (fun is => pair (.inr is)) swift] at step
      unfold scalar.host.pair.tick at step
      cases found with
      | none =>
        rw [ite_eq_left (by rfl)] at step
        obtain ⟨⟨_, _, _, _, _, _⟩, _, eq⟩ := bound step
        cases same eq; rfl
      | some s =>
        rw [ite_eq_right (by simp [protocolOf, scalar.host.pair.SELECTIVE, scalar.host.pair.GO_BACK_N]), ite_eq_left (by rfl)] at step
        obtain ⟨_, _, _, _, _, kind, _⟩ := DispatchProof.PairTick.selective_repeat_keeps step
        exact absurd (.inl ⟨_, kind⟩) pair
  | source _ _ _ does =>
    obtain ⟨_, _, _, _, _, _, _, _, at', step, _, rfl⟩ := does
    exact old.moves _ (Path.at at' (.none (fixed_apart step.stepped.choose_spec.2.fixed ⟨fun r is => sourceless is step, fun q is => hpcc_sourceless is step⟩))) rfl rfl rfl
  | compute _ _ _ _ does => exact ticks does
  | message _ _ _ does => exact ticks does

variable {HeapT M A Y : Type} {r : Setting HeapT M A Y}

/-- **Each step of a host keeps its link in a good state**, with stages. -/
theorem step {h : model.TransitionHandler} {id : Nat} {mark : Bool} {seq : U64} {rows : List Recorded} {req : Option scalar.SupersededTimer}
    {res : TransitionResult Rows .host} (now : OccursAt net slot input.privateState.rest) (one : OneSender net)
    (joined : Joined net) (all : Controlled net) (staffed : Staffed net) (separate : Edges.Separate net) (first : net.host_states.val[slot]? = some s₀)
    (phase : a.key.phase.val = eventPhase (EventProof.kind a.kind))
    (call : bodies r h h (⟨id, .host, slot⟩ : NodeDescriptor) a mark input seq rows req res)
    (told : a.kind = .RemoteArrival → Told net r.values.content a)
    (flowed : ∀ s ∈ net.host_states.val, ∀ g ∈ s.generators.val, ∃ f, flowOf net g.flow = some f)
    (side : Sided net s₀ input.privateState.rest)
    (old : LinkSide net s₀ input.privateState.rest) : LinkSide net s₀ res.nextState.privateState.rest := by
  have own' := now.occurs.image
  have counted := now.occurs.counted
  have sound := side.sides.sound
  have plain : ∀ flow, Bare s₀.roce_selective flow → Bare input.privateState.rest.state.roce_selective flow :=
    fun _ => bare_same (now.recorded first)
  have single := now.single one
  have still := old.still
  have moves := old.moves
  have serve : Serves r.image r.port h (⟨id, .host, slot⟩ : NodeDescriptor) a mark input seq rows req res →
      LinkSide net s₀ res.nextState.privateState.rest := fun call =>
    old.serves (write := fun _ d => d) (by rw [writing_none rfl]; exact call)
  have complete : Completes r.image (ports (finishing r.HPCC)) h (⟨id, .host, slot⟩ : NodeDescriptor) a mark input seq rows req res →
      LinkSide net s₀ res.nextState.privateState.rest := by
    rintro ⟨p, q, marks, next, reserve, _, _, _, _, _, _, rfl, _, _, _, _, _, _, rfl⟩
    exact still _ rfl rfl rfl rfl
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
    | preloaded => exact still _ rfl rfl rfl rfl
    | constant _ _ at' size step _ stored => exact moves _ (stored ▸ .set at' (.none (constant_apart step))) rfl rfl rfl
    | tcp _ _ at' first _ _ prepares _ stored => exact moves _ (stored ▸ .set at' (.none (prepared_apart prepares))) rfl rfl rfl
  | HostRetransmissionTimeout =>
    rcases call with ⟨_, _, _, _, _, _, _, _, _, _, rest, ops, _, _, renews, _, _, _, _, rfl⟩ | ⟨_, p, q, busy, marks, _, _, plan, call⟩
    · obtain ⟨_, position, i, g, out, _, index, found, at', step, how⟩ := renews
      cases out with
      | none => obtain ⟨rfl, _⟩ := how; exact still _ rfl rfl rfl rfl
      | some new =>
        obtain ⟨_, rfl⟩ := how
        have named := now.occurs.named index found at'
        have mem := List.mem_of_getElem? at'
        rw [own'] at step
        have touch := timeout_touches (active := HasStarted input.privateState.rest.state.stages position.val) named
          (fun _ => side.window now first mem) step
        obtain ⟨fixed, _⟩ := any_spares step named (counted g mem)
        rcases step with ⟨none', step⟩ | step | step | step
        · obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, kept, _⟩ := step
          have flow : new.generator.flow = _ := (congrArg Prod.fst fixed).trans named
          exact old.other side plain (now.before first) single _ position g new.generator at' rfl rfl kept touch fun r' _ => by
            rw [flow]; exact bare_record (plain_bare none')
        · exact old.one sound plain (now.before first) _ position g new.generator at' rfl rfl touch (Recovers.expires (old.whole side) at' single named (counted g mem) step)
        · obtain ⟨_, kind, _, _, _, _, _, _, _, kept, _⟩ := step
          exact old.other side plain (now.before first) single _ position g new.generator at' rfl rfl kept touch fun r' is => by
            obtain ⟨_, _, is⟩ := fixed_pair fixed is; cases kind.symm.trans is
        · obtain ⟨_, kind, _, _, _, _, _, _, rfl⟩ := step
          exact old.other side plain (now.before first) single _ position g _ at' rfl rfl rfl touch fun r' is => by cases is
    · rw [call.result]
      exact old.expires call.does
  | HostRemoteArrival =>
    obtain ⟨⟨p, q, busy, marks, _, _, plan, timer, call⟩, _⟩ := call
    rw [call.result]
    have does : hostReplies r.HPCC _ _ _ _ _ _ _ := call.does
    exact old.replies now one joined all (told call.remote) separate first call.remote (by rw [phase, call.remote]; rfl) side does
  | HostPacingTimer =>
    obtain ⟨p, q, busy, marks, _, _, plan, call⟩ := call
    rw [call.result]
    have does : Paces r.HPCC _ _ _ _ _ _ := call.does
    exact old.paces now one joined staffed first flowed side does
  | SwitchRemoteArrival =>
    obtain ⟨_, _, _, _, _, call⟩ := call
    exact absurd call.switch (by simp)

end

end LinkSide

/-! ## The whole run -/

/-- **The link of the LP is in a good state.** A switch has its ports instead. -/
def HostLinks (net : image.SimulationImage) : ∀ n : NodeDescriptor, RoleState Rows n.kind → Prop
  | ⟨_, .host, slot⟩, st => ∀ s₀, net.host_states.val[slot]? = some s₀ → LinkSide net s₀ st.privateState.rest
  | ⟨_, .switch, _⟩, _ => True

section
variable {HeapT M A Y : Type} {r : Setting HeapT M A Y} {c : Containers HeapT M A} {d : Driver A Rust Y} {im : image.SimulationImage}
  {via : Wiring.Choices} {mode : scalar.ObservationMode} {q last : Queue HeapT M} {before after : MachineState Rows} {x final : Rust} {y : Y}
  {log : List (Visit HeapT M Rust)} {frames : List (Frame Rows)}

/-- **The link of each host is in a good state at the start**: the image has it so. -/
theorem HostLinks.start (p : Start.Passed im via) (bound : Start.Bound im) (recovery : Recovery im) {B : model.TransitionHandler → Body Rows}
    (start : Start.Starts im mode x)
    (run : Execution c d r.image (pinned (Dispatched B) origin) r.shape q before x y last final log frames after) :
    ∀ n ∈ r.image.nodes, HostLinks im n (before.localState n) := by
  rintro ⟨id, role, slot⟩ mem
  cases role with
  | switch => trivial
  | host =>
    intro s₀ first
    have inH := List.mem_of_getElem? first
    obtain ⟨h, host, state, _⟩ := host_at run.began mem
    have copy := (List.forall₂_iff_get.mp start.hosts).2 slot
      (List.getElem?_eq_some_iff.mp first).1 (List.getElem?_eq_some_iff.mp host).1
    simp only [List.get_eq_getElem, (List.getElem?_eq_some_iff.mp first).2, (List.getElem?_eq_some_iff.mp host).2] at copy
    have link : ∀ l', (before.localState ⟨id, .host, slot⟩).privateState.rest.state.pfc = some l' → ∃ l, s₀.pfc = some l ∧
        l'.paused_by_controller = l.paused_by_controller ∧ l'.pause_parked = l.pause_parked := by
      intro l' is
      rw [state, copy.1] at is
      rcases link : s₀.pfc with _ | ⟨_, _, _ | (_ | _ | _)⟩ <;> rw [link] at is <;> cases is <;> exact ⟨_, rfl, rfl, rfl⟩
    have ⟨gens, stages, records⟩ : (before.localState ⟨id, .host, slot⟩).privateState.rest.state.generators = s₀.generators ∧
        (before.localState ⟨id, .host, slot⟩).privateState.rest.state.stages = s₀.stages ∧
        (before.localState ⟨id, .host, slot⟩).privateState.rest.state.roce_selective = s₀.roce_selective := by
      rw [state, copy.1]; exact ⟨rfl, rfl, rfl⟩
    refine ⟨fun l' is => ?_, ?_⟩
    · obtain ⟨l, was, sets, parked⟩ := link l' is
      rw [gens, stages]
      exact LinkSound.quiet (bound.waits s₀ inH l was) sets parked (.refl _)
    · rw [gens, stages, records]
      exact ((recovery.started (HPCC := false) p bound inH).held rfl).carry (.refl _) (fun _ => rfl) fun l' is => by
        obtain ⟨l, was, _, parked⟩ := link l' is; exact ⟨l, was, parked⟩

/-- **The link of each host is in a good state in every state of a run**, if each call at a host keeps it so. `sided` is the state of the
    senders (`shipped_sided` or `swift_sided`). -/
theorem host_links (p : Start.Passed im via) (bound : Start.Bound im) (recovery : Recovery im) (own : r.net = im)
    {B : model.TransitionHandler → Body Rows}
    (sided : ∀ {id slot : Nat} {e : DaysExecutor.Event} {input : RoleState Rows .host} {res : TransitionResult Rows .host},
      (⟨⟨id, .host, slot⟩, e, input, res⟩ : Frame Rows) ∈ frames → ∃ s₀, im.host_states.val[slot]? = some s₀ ∧ Sided im s₀ input.privateState.rest)
    (start : Start.Starts im mode x)
    (run : Execution c d r.image (pinned (Dispatched B) origin) r.shape q before x y last final log frames after)
    (fits : r.fits = Edges.Fits r.net)
    (step : ∀ {h : model.TransitionHandler} {id slot : Nat} {a : Raw} {mark : Bool} {input : RoleState Rows .host} {seq : U64} {rows : List Recorded}
      {req : Option scalar.SupersededTimer} {res : TransitionResult Rows .host} {s₀ : image.HostState}, OccursAt im slot input.privateState.rest →
        im.host_states.val[slot]? = some s₀ → a.key.phase.val = eventPhase (EventProof.kind a.kind) →
        B h h (⟨id, .host, slot⟩ : NodeDescriptor) a mark input seq rows req res → (a.kind = .RemoteArrival → Told im r.values.content a) →
        Sided im s₀ input.privateState.rest → LinkSide im s₀ input.privateState.rest → LinkSide im s₀ res.nextState.privateState.rest) :
    ∀ f ∈ frames, HostLinks im f.node f.input := by
  subst own
  refine (run.loop.always (HostLinks r.net) (HostLinks.start p bound recovery start run) ?_).1
  intro f mem old
  obtain ⟨member, h, a, mark, seq, rows, req, parent, _, called, _⟩ := run.loop.called f mem
  obtain ⟨x, s, sync, pending, eq⟩ := run.shown f mem
  obtain ⟨⟨id, role, slot⟩, e, input, res⟩ := f
  simp only at member parent called pending eq
  subst parent
  cases role with
  | switch => trivial
  | host =>
    obtain ⟨s₀, first, side⟩ := sided mem
    subst eq
    intro s₁ first'
    cases first.symm.trans first'
    exact step (occurs sync member) first (phased sync pending) called
      (fun kind => told fits sync pending (.inl (by simp only [wire, kind]; rfl))) side (old s₀ first)

/-- **The link of each host is in a good state in every state of a run without Swift**, with stages. -/
theorem linking (p : Start.Passed im via) (bound : Start.Bound im) (recovery : Recovery im) (separate : Edges.Separate im)
    (stages : Startable im) (own : r.net = im) (fits : r.fits = Edges.Fits r.net)
    (sided : ∀ {id slot : Nat} {e : DaysExecutor.Event} {input : RoleState Rows .host} {res : TransitionResult Rows .host},
      (⟨⟨id, .host, slot⟩, e, input, res⟩ : Frame Rows) ∈ frames → ∃ s₀, im.host_states.val[slot]? = some s₀ ∧ Sided im s₀ input.privateState.rest)
    (start : Start.Starts im mode x)
    (run : Execution c d r.image (pinned (Dispatched (bodies r)) origin) r.shape q before x y last final log frames after) :
    ∀ f ∈ frames, HostLinks im f.node f.input :=
  host_links p bound recovery own sided start run fits fun now first phase called told side =>
    LinkSide.step now p.single stages.joined bound.controlled stages.staffed separate first phase called told (Start.Passed.flow_of p) side

end

end DispatchProof.OnSpec
