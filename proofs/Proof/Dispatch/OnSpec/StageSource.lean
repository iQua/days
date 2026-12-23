import Proof.Dispatch.OnSpec.StageRun
import Proof.Dispatch.OnSpec.SourceStep

/-! # The constant sources of a host with stages

The host also stores a compute interval and a message inside a server as a constant source. The place tells them apart: they have a
stage, and a real constant source has none (`Sourced`). The stage of a place never changes in a run, so the image decides it. A stage
starts and ends only senders at places with a stage. So a constant source without a stage keeps to its specification as in a run
without stages. The witness is in `StageSourceWitness`. -/

namespace DispatchProof.OnSpec

open Aeneas Aeneas.Std Result RustTime DaysExecutor DispatchSpec EventProof FelProof FelProof.Live
open Model Completion SwitchArm HostArm Assembly
open Start (Approved Driven)

/-- **The sender at the place `i` belongs to no stage.** -/
def Sourced (stages : Records) (i : Nat) : Prop := ∀ w, stages[i]? ≠ some (some w)

/-- **The checks of the validator for all constant sources of the image.** `Constants` has them only for hosts without stages, but
    `validate_generators` makes them for each constant source without a stage. It checks a compute interval and a message by other
    rules, and a compute interval does not meet `constant_shape`. `whole` is as in `Constants`. -/
structure ConstantsAll (im : image.SimulationImage) : Prop where
  checked : ∀ s ∈ im.host_states.val, ∀ (i : Nat) g, s.generators.val[i]? = some g → Sourced s.stages.val i → ∀ c, g.kind = .Constant c →
    validate.source.constant_shape c = ok (.Ok ()) ∧ ∃ left, validate.source.constant_remaining g c = ok (.Ok left) ∧
      ∃ (P T : Type) (read : core.ops.function.Fn P event.PayloadId (Option image.PacketDescriptor))
        (count : core.ops.function.Fn T (event.PayloadId × U64) Usize) (packets : P) (arrivals : T) (active : Bool),
        validate.source.constant_emission read count g c left im.stop_time_ns packets arrivals = ok (.Ok active)
  whole : ∀ q ∈ im.initial_packets.val, kindOf q.kind = .data → ∀ s ∈ im.host_states.val, ∀ (i : Nat) g, s.generators.val[i]? = some g →
    Sourced s.stages.val i → ∀ c, g.kind = .Constant c → g.flow = q.flow → q.size_bytes = c.packet_size_bytes

theorem ConstantsAll.constants {im : image.SimulationImage} (all : ConstantsAll im) : Constants im where
  checked s inS flat g inG c kind := by
    obtain ⟨i, at'⟩ := List.mem_iff_getElem?.mp inG
    exact all.checked s inS i g at' (fun w is => flat ⟨w, List.mem_of_getElem? is⟩) c kind
  whole q inQ data s inS flat g inG c kind flow := by
    obtain ⟨i, at'⟩ := List.mem_iff_getElem?.mp inG
    exact all.whole q inQ data s inS i g at' (fun w is => flat ⟨w, List.mem_of_getElem? is⟩) c kind flow

/-- On a host with stages, each constant sender has one. A computation, for an image with known lists. -/
def stagesOnly (im : image.SimulationImage) : Bool :=
  im.host_states.val.all fun h => h.stages.val.all (·.isNone) || h.generators.val.zipIdx.all fun x =>
    match x.1.kind, h.stages.val[x.2]? with
    | .Constant _, some (some _) => true
    | .Constant _, _ => false
    | _, _ => true

/-- `ConstantsAll` from `Constants`, if no host has both a stage and a constant source without one. -/
theorem ConstantsAll.of {im : image.SimulationImage} (flat : Constants im) (alike : stagesOnly im = true) : ConstantsAll im := by
  have alone : ∀ s ∈ im.host_states.val, ∀ (i : Nat) g, s.generators.val[i]? = some g → Sourced s.stages.val i → ∀ c, g.kind = .Constant c →
      ¬Staged s.stages.val := by
    rintro s inS i g at' free c kind ⟨w, mem⟩
    rcases Bool.or_eq_true_iff.mp (List.all_eq_true.mp alike s inS) with none' | all
    · cases List.all_eq_true.mp none' _ mem
    · have here := List.all_eq_true.mp all (g, i) (List.mem_zipIdx_iff_getElem?.mpr at')
      simp only [kind] at here
      cases stage : s.stages.val[i]? with
      | none => simp [stage] at here
      | some o => cases o with
        | none => simp [stage] at here
        | some w => exact free w stage
  exact ⟨fun s inS i g at' free c kind => flat.checked s inS (alone s inS i g at' free c kind) g (List.mem_of_getElem? at') c kind,
    fun q inQ data s inS i g at' free c kind => flat.whole q inQ data s inS (alone s inS i g at' free c kind) g (List.mem_of_getElem? at') c kind⟩

variable {net : image.SimulationImage} {slot : Nat} {k : HostArm.Kept} {s₀ : image.HostState}

/-- A place has a stage now if it has one in the image. -/
theorem Sourced.planned {l l' : Records} (same' : HostArm.planned l' = HostArm.planned l) {i : Nat} (free : Sourced l i) : Sourced l' i := by
  intro w is
  obtain ⟨w₀, was, _⟩ := planned_back same' is
  exact free w₀ was

theorem OccursAt.planned (now : OccursAt net slot k) (first : net.host_states.val[slot]? = some s₀) :
    HostArm.planned k.state.stages.val = HostArm.planned s₀.stages.val := by
  obtain ⟨x, s, still, host, state, _⟩ := now
  obtain ⟨h0, first', _, plan⟩ := still.host_at host
  cases first.symm.trans first'
  rw [state]; exact plan.symm

/-- **A packet that arrives at a constant source without a stage has the size of the source.** -/
theorem ConstantsAll.size (check : ConstantsAll net) (one : OneSender net) (now : OccursAt net slot k)
    (first : net.host_states.val[slot]? = some s₀) {i : Nat} (free : Sourced s₀.stages.val i) {g : image.FlowGeneratorState}
    {c : image.ConstantGenerator} (at' : k.state.generators.val[i]? = some g) (kind : g.kind = .Constant c)
    {packet : image.PacketDescriptor} (told : Given net (factsOf packet) ∨ Edges.Fits net (factsOf packet))
    (data : kindOf packet.kind = .data) (flow : g.flow = packet.flow) : packet.size_bytes = c.packet_size_bytes := by
  have inS := List.mem_of_getElem? first
  have eq := congrArg (·[i]?) (now.fixed first)
  simp only [List.getElem?_map, at', Option.map_some] at eq
  obtain ⟨g₀, at₀, eq⟩ := Option.map_eq_some_iff.mp eq.symm
  have own : g₀.flow = packet.flow := (congrArg Prod.fst eq).trans flow
  have eq := congrArg Prod.snd eq
  simp only [fixedOf, kind] at eq
  cases old : g₀.kind <;> rw [old] at eq <;> try cases eq
  rename_i c₀
  have same : c₀.packet_size_bytes = c.packet_size_bytes := by simp only [Transport.constant.injEq] at eq; exact eq.1
  rw [← same]
  rcases told with ⟨⟨q, inQ, facts⟩, _⟩ | fits
  · rw [← show q.size_bytes = packet.size_bytes from congrArg Facts.size facts]
    exact check.whole q inQ ((congrArg Facts.kind facts).trans data) s₀ inS i g₀ at₀ free c₀ old (own.trans (congrArg Facts.flow facts).symm)
  · have sends := fits.2
    simp only [factsOf, data] at sends
    obtain ⟨s₁, inS₁, g₁, inG₁, flow₁, _, _, whole⟩ := sends
    obtain rfl := one.single s₁ inS₁ g₁ inG₁ s₀ inS g₀ (List.mem_of_getElem? at₀) (flow₁.trans own.symm)
    exact whole c₀.packet_size_bytes c₀.first_departure_ns (by simp [fixedOf, old])
      (SourceProof.shape_ok c₀ (check.checked s₀ inS i g₁ at₀ free c₀ old).1).2.1

/-- The checks of the validator are about each constant source without a stage. -/
theorem ConstantsAll.start (check : ConstantsAll net) {s : image.HostState} (inS : s ∈ net.host_states.val) {i : Nat}
    {g : image.FlowGeneratorState} (at' : s.generators.val[i]? = some g) (free : Sourced s.stages.val i) : Steady net.stop_time_ns g g := by
  intro c kind
  obtain ⟨shape, left, remains, _, _, _, _, _, _, _, emission⟩ := check.checked s inS i g at' free c kind
  exact ⟨kind, (SourceProof.constant_admitted _ _ _ _ g c left net.stop_time_ns _ shape remains emission).1⟩

/-! ## The senders of one host -/

/-- **Each constant source without a stage in `l` keeps to its specification.** `s₀` is the host in the image. -/
def Steadies (stop : U64) (s₀ : image.HostState) (l : List image.FlowGeneratorState) : Prop :=
  ∀ (i : Nat) g₀ g, s₀.generators.val[i]? = some g₀ → l[i]? = some g → Sourced s₀.stages.val i → Steady stop g₀ g

variable {stop : U64} {l m : List image.FlowGeneratorState}

/-- A step of the sender at the place `p`. If the place has a stage, then nothing has to hold. -/
theorem Steadies.set (old : Steadies stop s₀ l) {p : Nat} {g g' : image.FlowGeneratorState} (at' : l[p]? = some g)
    (step : Sourced s₀.stages.val p → ∀ g₀, Steady stop g₀ g → Steady stop g₀ g') : Steadies stop s₀ (l.set p g') := by
  intro i g₀ h at₀ there free
  by_cases here : p = i
  · subst here
    rw [List.getElem?_set_self (List.getElem?_eq_some_iff.mp at').1] at there
    cases there
    exact step free g₀ (old p g₀ g at₀ at' free)
  · rw [List.getElem?_set_ne here] at there
    exact old i g₀ h at₀ there free

theorem Steadies.path {R : image.FlowGeneratorState → image.FlowGeneratorState → Prop} (old : Steadies stop s₀ l) (path : Path R l m)
    (step : ∀ {g g'}, R g g' → ∀ g₀, Steady stop g₀ g → Steady stop g₀ g') : Steadies stop s₀ m := by
  intro i g₀ g at₀ there free
  obtain ⟨inside, rfl⟩ := List.getElem?_eq_some_iff.mp there
  have inside' : i < l.length := List.Forall₂.length_eq path ▸ inside
  have one := (List.forall₂_iff_get.mp path).2 i inside' inside
  simp only [List.get_eq_getElem] at one
  have steps : ∀ {g g'}, Relation.ReflTransGen R g g' → Steady stop g₀ g → Steady stop g₀ g' := fun all good => by
    induction all with
    | refl => exact good
    | tail _ last ih => exact step last g₀ ih
  exact steps one (old i g₀ _ at₀ (List.getElem?_eq_getElem inside') free)

/-- **The counts and the starts of an event keep the constant sources without a stage.** -/
theorem Steadies.feeds {node : event.NodeId} {now : U64} {sel} {side flow step} {t t' : Tables} {ms : List Begun}
    (plan : HostArm.planned t.stages = HostArm.planned s₀.stages.val) (all : Feeds net node now sel side flow step t ms t')
    (old : Steadies stop s₀ t.senders) : Steadies stop s₀ t'.senders := by
  have loop : ∀ {t t' : Tables} {ms}, Launched net node now sel t ms t' → HostArm.planned t.stages = HostArm.planned s₀.stages.val →
      Steadies stop s₀ t.senders → Steadies stop s₀ t'.senders := by
    intro t t' ms all
    induction all with
    | done => exact fun _ old => old
    | @more t t' m ms p g s port first sender stage launch rest ih =>
      refine fun plan old => ih ?_ (old.set sender fun free => absurd stage (free.planned plan s))
      rw [← plan]
      refine List.ext_getElem? fun j => ?_
      simp only [HostArm.planned, List.getElem?_map]
      by_cases here : p = j
      · subst here; rw [List.getElem?_set_self (List.getElem?_eq_some_iff.mp stage).1, stage]; rfl
      · rw [List.getElem?_set_ne here]
  obtain ⟨stages, counts, starts⟩ := all
  rcases starts with ⟨_, _, rfl⟩ | starts
  · exact old
  · exact loop starts (counts.planned.trans plan) old

section
variable {HPCC : Bool} {content : Sent} {carried : Carried} {input : RoleState Rows .host} {plan : Plan HostArm.Kept} {timer : Option ArmedTimer} {a : Raw}

/-- **A packet from a link keeps the constant sources without a stage.** -/
theorem Steadies.replies (now : OccursAt net slot input.privateState.rest) (one : OneSender net) (joined : Joined net) (all : Controlled net)
    (first : net.host_states.val[slot]? = some s₀) (within : Within input.privateState.rest.state.stages.val) (remote : a.kind = .RemoteArrival)
    (old : Steadies stop s₀ input.privateState.rest.state.generators.val) (does : hostReplies HPCC content carried .host input a plan timer) :
    Steadies stop s₀ plan.rest.state.generators.val := by
  have own' := now.occurs.image
  have moves : ∀ {g g' : image.FlowGeneratorState}, Moved HPCC (flattened input.privateState.rest) a g g' → ∀ g₀, Steady stop g₀ g → Steady stop g₀ g' :=
    fun move _ => Steady.moved move (flattened_alone _) (by rw [remote]; simp) (by rw [remote]; simp)
  have fed : ∀ {first' : Plan HostArm.Kept} {i : stage_index.HostStageSlot} {c : Board} {ms : List Begun} {sel side flow step},
      first'.rest.state.stages = input.privateState.rest.state.stages → Steadies stop s₀ first'.rest.state.generators.val →
      (ms = [] ∧ c = boardAfter input first' i ∨
        Feeds net a.target a.key.time_ns sel side flow step (tablesOf (boardAfter input first' i)) ms (tablesOf c)) →
      Steadies stop s₀ (withStarts first' i c ms).rest.state.generators.val := by
    intro first' i c ms sel side flow step stages mid starts
    change Steadies stop s₀ c.senders.val
    rcases starts with ⟨_, rfl⟩ | feeds
    · exact mid
    · exact Steadies.feeds (t := tablesOf (boardAfter input first' i))
        (by change HostArm.planned first'.rest.state.stages.val = _; rw [stages]; exact now.planned first) feeds mid
  have resent : ∀ {position : Usize} {g g' : image.FlowGeneratorState}, input.privateState.rest.state.generators.val[position.val]? = some g →
      Moved HPCC (flattened input.privateState.rest) a g g' → Steadies stop s₀ (input.privateState.rest.state.generators.set position g').val := by
    intro position g g' at' move
    rw [alloc.vec.Vec.set_val_eq]
    exact old.set at' fun _ => moves move
  obtain ⟨kind, does⟩ := does
  cases kind with
  | plain => obtain ⟨_, _, _, _, _, _, rfl, _⟩ := does; exact old
  | dcqcn => obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, rfl, _⟩ := does; exact old
  | tcpData =>
    obtain ⟨packet, header, i, advance, first', ms, c, takes, arrived, rfl⟩ := does
    rw [own'] at arrived
    cases takes with
    | takes _ _ _ index => exact fed rfl old (.inr (arrived.feeds (hosted_after now one joined index rfl rfl) rfl))
  | tcpAck =>
    obtain ⟨packet, header, i, gs, note, first', b, ms, c, credits, counts, starts, rfl⟩ := does
    obtain ⟨mid, stages, index, later⟩ : Steadies stop s₀ first'.rest.state.generators.val ∧
        first'.rest.state.stages = input.privateState.rest.state.stages ∧ first'.rest.index = some i ∧ first'.join.later = [] := by
      cases credits with
      | rests hears _ => exact ⟨resent hears.sender (.tcpAck hears.route hears.step), rfl, hears.index, rfl⟩
      | sends hears _ _ _ prepares =>
        refine ⟨?_, rfl, hears.index, rfl⟩
        have mid := resent hears.sender (.tcpAck hears.route hears.step)
        change Steadies stop s₀ ((input.privateState.rest.state.generators.set _ _).set _ _).val
        rw [alloc.vec.Vec.set_val_eq]
        refine mid.set (g := _) ?_ fun _ => moves (.tcpSend prepares)
        rw [alloc.vec.Vec.set_val_eq]; exact List.getElem?_set_self (List.getElem?_eq_some_iff.mp hears.sender).1
    by_cases last : lastAck note header = none
    · obtain rfl := unstaged_step (.inl last) counts
      have quiet : withStarts first' i c ms = first' := by
        obtain ⟨rfl, rfl⟩ := unstaged_ensues rfl starts
        refine Eq.trans ?_ (withStarts_quiet (input := input) index later)
        simp only [boardAfter, stages]
      rw [quiet]; exact mid
    · exact fed stages mid (.inr (ack_feeds now one joined all within credits counts starts last))
  | roceData =>
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, i, ms, c, _, _, _, _, _, _, _, _, _, _, _, _, _, _, index, rfl, starts, rfl, _⟩ := does
    rw [own'] at starts
    exact fed rfl old (.inr (starts.feeds (hosted_after now one joined index rfl rfl) rfl))
  | plainFeedback =>
    obtain ⟨_, _, count, _, _, brings, tallied, index, how, rfl, _⟩ := does
    rcases how with ⟨_, g, found, at', one', rfl, _⟩ | ⟨_, _, rfl, _⟩
    · exact resent at' (.tallied one')
    · exact old
  | cnp =>
    obtain ⟨_, _, _, _, _, _, _, brings, kind, index, found, at', step, rfl, _⟩ := does
    exact resent at' (.cnp step)
  | roceFeedback =>
    obtain ⟨packet, header, nack, _, position, i, g, out, c, ms, first', brings, what, index, found, at', class', step, rfl, starts, rfl, _⟩ := does
    rw [own'] at starts
    have K := HostArm.Reacts.fixed step
    exact fed rfl (resent at' (.roceAck what step))
      ((follows_feeds now one joined index found at' K.1 (fun t is => by cases K.2.symm.trans is) rfl within rfl starts).imp And.right And.right)
  | selectiveData =>
    obtain ⟨_, _, sel, position, _, r', _, _, _, _, _, _, _, _, _, _, i, ms, c, _, _, data, some', chosen, _, _, arrive, _, _, index, rfl, starts, rfl, _⟩ := does
    rw [own'] at starts
    exact fed rfl old (.inr (starts.feeds (hosted_after now one joined index rfl rfl) rfl))
  | selectiveFeedback =>
    obtain ⟨packet, said, position, i, g, out, c, ms, _, brings, spoken, index, found, at', step, rfl, starts, rfl, _⟩ := does
    rw [own'] at starts
    have own := now.occurs.named index found at'
    have K := SelectiveReacts.keeps own step
    have other : ∀ t, out.generator.kind ≠ .Tcp t := by
      intro t is
      obtain ⟨r, kind, _⟩ := K.token
      have := congrArg Prod.snd K.fixed
      simp only [fixedOf, is, kind] at this
      cases this
    exact fed rfl (resent at' (.selectiveAck own step))
      ((follows_feeds now one joined index found at' K.flow other rfl within rfl starts).imp And.right And.right)
  | hpccData =>
    obtain ⟨on, _, _, _, _, _, _, _, _, _, _, _, _, _, _, i, ms, c, _, _, _, _, _, _, _, _, _, _, index, rfl, starts, rfl, _⟩ := does
    rw [own'] at starts
    exact fed rfl old (.inr (starts.feeds (hosted_after now one joined index rfl rfl) rfl))
  | hpccFeedback =>
    obtain ⟨on, packet, header, nack, hops, position, i, g, out, c, ms, _, brings, what, _, index, found, at', step, rfl, starts, rfl, _⟩ := does
    rw [own'] at starts
    obtain ⟨q, K⟩ := step.keeps
    exact fed rfl (resent at' (.hpccAck on step))
      ((follows_feeds now one joined index found at' K.flow (fun t is => by cases K.after.symm.trans is) rfl within rfl starts).imp And.right And.right)
  | pause =>
    obtain ⟨_, header, link, change, sets, _, _, _, left, after, _, _, _, port, _, _, _, resumed, rfl, _⟩ := does
    unfold Resumed at resumed
    split at resumed
    · obtain ⟨_, class', positions, _, _, _, _, at', members', starts, _, is⟩ := resumed
      exact old.path (restarted_each starts Path.refl fun at' one rest => (Path.set at' (.restart one)).trans rest) moves
    · obtain ⟨_, _, _, rfl, _⟩ := resumed; exact old
  | credit =>
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, starts, rfl, _⟩ := does
    exact old.path (restarted_each starts Path.refl fun at' one rest => (Path.set at' (.restart one)).trans rest) moves
  | notice =>
    obtain ⟨packet, i, stages, index, causes, c, ms, brings, kind, has, counts, starts, rfl, _⟩ := does
    rw [own'] at starts
    exact Steadies.feeds (t := tablesOf (boardOn input.privateState.rest i (portIn input))) (now.planned first)
      (Arrived.feeds (now.hosted one joined has (portIn input)) rfl ⟨stages, index, causes, counts, starts⟩) old


/-- **A pacing timer keeps the constant sources without a stage.** `noticed` says that the timer of a message is for a stage of a collective. -/
theorem Steadies.paces {model : SimulationImage Rows} {timed : Nat → Option Content} (now : OccursAt net slot input.privateState.rest) (one : OneSender net)
    (joined : Joined net) (staffed : Staffed net) (first : net.host_states.val[slot]? = some s₀) (within : Within input.privateState.rest.state.stages.val)
    (noticed : Deferred (model.packetIdentity a.payload.val).kind → ∀ u, timed a.payload.val = some u → u.2.kind = .StageNotify → Edges.Noticed net u.2.flow)
    (old : Steadies stop s₀ input.privateState.rest.state.generators.val) (does : Paces HPCC model timed .host input a plan) :
    Steadies stop s₀ plan.rest.state.generators.val := by
  obtain ⟨own, b, marked, does, rfl⟩ := does
  change Steadies stop s₀ b.state.generators.val
  -- The end of a timer writes a place with a stage.
  have ticks : ∀ {message flow}, (∀ (i : Nat) g, input.privateState.rest.state.generators.val[i]? = some g → g.flow = flow →
        (message = true ∨ ∃ w, input.privateState.rest.state.stages.val[i]? = some (some w)) → ¬Sourced s₀.stages.val i) →
      StageTicks message flow input.privateState.rest (portIn input) a b marked → Steadies stop s₀ b.state.generators.val := by
    intro message flow staged does
    have ends : message = true ∨ ∃ (i : Usize) (g : image.FlowGeneratorState) (w : image.CollectiveStage),
        input.privateState.rest.state.generators.val[i.val]? = some g ∧ g.flow = flow ∧ input.privateState.rest.state.stages.val[i.val]? = some (some w) := by
      cases message with
      | true => exact .inl rfl
      | false =>
        obtain ⟨_, i, g, _, _, _, _, _, _, _, _, _, has, find, at', ends, _⟩ := does
        obtain ⟨w, _, is, _⟩ := ends.computes
        exact .inr ⟨i, g, w, at', now.occurs.named has find at', Option.join_eq_some_iff.mp is⟩
    obtain ⟨i, position, g, g', op, c, ms, _, at', own, _, _, feeds, rfl, _⟩ := timer_feeds now one joined staffed within does
    refine Steadies.feeds (now.planned first) feeds (old.set at' fun free => absurd free (staged _ g at' own (ends.imp_right ?_)))
    rintro ⟨j, h, w, there, flow', stage⟩
    rw [now.single one _ _ g h at' there (own.trans flow'.symm)]
    exact ⟨w, stage⟩
  cases does with
  | pair _ _ does =>
    obtain ⟨_, _, _, _, _, _, _, _, _, _, finds, at', which, size, step, rfl⟩ := does
    rw [show ∀ (l : alloc.vec.Vec image.FlowGeneratorState) i g, (l.set i g).val = l.val.set i.val g from fun _ _ _ => by simp]
    exact old.set at' fun _ g₀ steady c is => (constant_unticked (steady c is).1 step).elim
  | source _ _ _ does =>
    obtain ⟨_, _, _, _, _, _, _, _, at', step, _, rfl⟩ := does
    rw [show ∀ (l : alloc.vec.Vec image.FlowGeneratorState) i g, (l.set i g).val = l.val.set i.val g from fun _ _ _ => by simp]
    exact old.set at' fun _ g₀ steady c is => (constant_untimed (steady c is).1 step).elim
  | compute _ _ _ _ does =>
    refine ticks (fun i g at' _ stage free => ?_) does
    obtain ⟨w, is⟩ := stage.resolve_left (by simp)
    exact free.planned (now.planned first) w is
  | @message u _ _ carries known notice does =>
    refine ticks (fun i g at' flow _ free => ?_) does
    obtain ⟨h, inS, j, g₁, w, _, there, stage, _, flow'⟩ := noticed carries u known notice
    obtain ⟨slot', host⟩ := List.mem_iff_getElem?.mp inS
    obtain ⟨g₀, at₀, same'⟩ := now.before first at'
    obtain ⟨rfl, rfl⟩ := one first host at₀ there (same'.trans (flow.trans flow'.symm))
    cases first.symm.trans host
    exact free w stage

variable {HeapT M A Y : Type} {r : Setting HeapT M A Y}

/-- **Each step of a host with stages keeps its constant sources to their specification.** -/
theorem Steadies.step {id : Nat} {mark : Bool} {seq : U64} {rows : List Recorded} {req : Option scalar.SupersededTimer}
    {res : TransitionResult Rows .host} {h : model.TransitionHandler} (check : ConstantsAll r.net) (one : OneSender r.net) (joined : Joined r.net)
    (all : Controlled r.net) (staffed : Staffed r.net) (now : OccursAt r.net slot input.privateState.rest)
    (first : r.net.host_states.val[slot]? = some s₀) (within : Within input.privateState.rest.state.stages.val)
    (sized : a.kind = .PacketArrival → ∀ packet, Brings r.values.content a packet →
      kindOf packet.kind = .data ∧ (Given r.net (factsOf packet) ∨ Edges.Fits r.net (factsOf packet)))
    (noticed : a.kind = .PacingTimer → Deferred (r.image.packetIdentity a.payload.val).kind → ∀ u, r.values.timed a.payload.val = some u →
      u.2.kind = .StageNotify → Edges.Noticed r.net u.2.flow)
    (branch : handler h = (.host, EventProof.kind a.kind))
    (call : bodies r h h (⟨id, .host, slot⟩ : NodeDescriptor) a mark input seq rows req res)
    (old : Steadies r.net.stop_time_ns s₀ input.privateState.rest.state.generators.val) :
    Steadies r.net.stop_time_ns s₀ res.nextState.privateState.rest.state.generators.val := by
  have same := now.occurs.image
  by_cases arrives : a.kind = .PacketArrival
  · cases h <;> simp only [handler, arrives, EventProof.kind] at branch <;> cases branch
    obtain ⟨p, q, busy, marks, _, _, plan, call⟩ := call
    rw [call.result]
    obtain ⟨t, d, b, came, source, rfl⟩ := call.does
    change Steadies _ _ b.state.generators.val
    cases source with
    | preloaded => exact old
    | @constant position g g' _ _ _ _ next found plain at' size step _ stored =>
      simp only [stored]
      refine old.set at' fun free g₀ steady c is => ?_
      obtain ⟨kind, good⟩ := steady c is
      obtain ⟨time, packet, brought, rfl⟩ : ∃ time packet, r.values.content a.payload.val a.target.val = some (time, packet) ∧ d = unmarked packet := by
        obtain ⟨u, is, eq⟩ := Option.map_eq_some_iff.mp came
        cases eq; exact ⟨_, _, is, rfl⟩
      obtain ⟨data, told⟩ := sized arrives packet ⟨time, brought⟩
      have length := check.size one now first free at' kind told data (now.occurs.named found.choose_spec.1 found.choose_spec.2 at')
      rw [same] at step
      exact (constant_emits step kind length good).2
    | tcp _ _ at' step _ _ _ _ stored =>
      simp only [stored]
      refine old.set at' fun _ g₀ steady c is => ?_
      have kind := (steady c is).1
      unfold scalar.tcp.initial at step; simp [kind] at step
  by_cases timer : a.kind = .PacingTimer
  · cases h <;> simp only [handler, timer, EventProof.kind] at branch <;> cases branch
    obtain ⟨p, q, busy, marks, _, _, plan, call⟩ := call
    rw [call.result]
    exact old.paces now one joined staffed first within (noticed timer) call.does
  have moves : ∀ {g g' : image.FlowGeneratorState}, Moved r.HPCC (flattened input.privateState.rest) a g g' → ∀ g₀,
      Steady r.net.stop_time_ns g₀ g → Steady r.net.stop_time_ns g₀ g' := fun move _ => Steady.moved move (flattened_alone _) arrives timer
  have serve : Serves r.image r.port h (⟨id, .host, slot⟩ : NodeDescriptor) a mark input seq rows req res →
      res.nextState.privateState.rest.state.generators = input.privateState.rest.state.generators := by
    rintro ⟨p, q, marks, _, _, _, _, _, _, rfl, _, _, _, pick⟩
    split at pick
    · obtain ⟨_, rfl⟩ := pick; rfl
    · obtain ⟨_, _, _, _, _, _, _, rfl⟩ := pick; rfl
  have complete : Completes r.image (ports (finishing r.HPCC)) h (⟨id, .host, slot⟩ : NodeDescriptor) a mark input seq rows req res →
      res.nextState.privateState.rest.state.generators = input.privateState.rest.state.generators := by
    rintro ⟨p, q, marks, next, reserve, _, _, _, _, _, _, rfl, _, _, _, _, _, _, rfl⟩; rfl
  cases h with
  | HostTxReady => rw [serve call]; exact old
  | SwitchTxReady => rw [serve call]; exact old
  | HostTxComplete => rw [complete call]; exact old
  | SwitchTxComplete => rw [complete call]; exact old
  | HostPacketArrival => cases is : a.kind <;> simp_all [handler, EventProof.kind]
  | HostPacingTimer => cases is : a.kind <;> simp_all [handler, EventProof.kind]
  | HostRetransmissionTimeout =>
    rcases call with ⟨_, _, _, _, _, _, _, _, _, _, rest, ops, _, _, renews, _, _, _, _, rfl⟩ | ⟨_, p, q, busy, marks, _, _, plan, call⟩
    · obtain ⟨_, _, _, _, out, _, index, find, at', step, how⟩ := renews
      cases out with
      | none => obtain ⟨rfl, _⟩ := how; exact old
      | some new =>
        obtain ⟨_, rfl⟩ := how
        change Steadies _ _ (input.privateState.rest.state.generators.set _ _).val
        rw [alloc.vec.Vec.set_val_eq]
        exact old.set at' fun _ => moves (.pairTimeout (now.occurs.named index find at') step)
    · rw [call.result]
      cases call.does with
      | stale => exact old
      | due R =>
        have sends := Path.set (R := Moved r.HPCC (flattened input.privateState.rest) a) R.sender (.tcpSend R.prepares)
        rw [← R.stores] at sends
        exact old.path ((Path.expired_loop .tcpExpire _ _ R.expires).trans sends) moves
  | HostRemoteArrival =>
    obtain ⟨⟨p, q, busy, marks, _, _, plan, timer', call⟩, _⟩ := call
    rw [call.result]
    exact old.replies now one joined all first within call.remote call.does
  | SwitchRemoteArrival =>
    obtain ⟨_, _, _, _, _, call⟩ := call
    exact absurd call.switch (by simp)

end

/-- **The timer of a message in a server is for a stage of a collective.** -/
theorem noticed_timer {HeapT M A Y : Type} {r : Setting HeapT M A Y} (fits : r.fits = Edges.Fits r.net) (silent : Silent r.net) {x : Rust} {s : MachineState Rows}
    (sync : Synced r.image r.shape x s) {a : Raw} {mark : Bool} (pending : wire a mark ∈ s.pending) (kind : a.kind = .PacingTimer)
    (carries : Deferred (r.image.packetIdentity a.payload.val).kind) {u : Content} (known : r.values.timed a.payload.val = some u)
    (is : u.2.kind = .StageNotify) : Edges.Noticed r.net u.2.flow := by
  rcases told_timed fits sync pending kind carries known with ⟨⟨q, inQ, facts⟩, _⟩ | fits
  · rw [← show q.flow = u.2.flow from congrArg Facts.flow facts]
    exact silent q inQ (notice_kind.mp ((congrArg Facts.kind facts).trans (notice_kind.mpr is)))
  · exact fits.noticed (notice_kind.mpr is)

/-- **Each constant source without a stage of the LP keeps to its specification.** A switch has none. -/
def EmittersAll (net : image.SimulationImage) : ∀ n : NodeDescriptor, RoleState Rows n.kind → Prop
  | ⟨_, .host, slot⟩, st => ∀ s₀, net.host_states.val[slot]? = some s₀ → Steadies net.stop_time_ns s₀ st.privateState.rest.state.generators.val
  | ⟨_, .switch, _⟩, _ => True

/-- **In each state of a shipped run, each constant source without a stage is where its specification says.** The image may have
    stages. -/
theorem shipped_emitters {HPCC SPRAY : Bool} {HeapT M A Y : Type} [Ord M] {c : Containers HeapT M A} {d : Driver A Rust Y} {sides : Start.Sides} {im : image.SimulationImage}
    {x final : Rust} {log : List (Visit HeapT M Rust)} (p : Approved HPCC SPRAY im) (recovery : Recovery im) (stages : Startable im)
    (check : ConstantsAll im) (silent : Silent im) {mode : scalar.ObservationMode} (start : Start.Starts im mode x)
    {t : DispatchProof.Tables d (Start.first HPCC SPRAY c d sides im x log).setting.image}
    (o : Driven (Start.first HPCC SPRAY c d sides im x log).setting t) {q last : Queue HeapT M} {before after : MachineState Rows} {y : Y}
    {frames : List (Frame Rows)}
    (run : let r := (Start.first HPCC SPRAY c d sides im x log).setting
      Execution c d r.image (pinned (Dispatched (bodies r)) origin) r.shape q before x y last final log frames after) :
    ∀ f ∈ frames, EmittersAll im f.node f.input := by
  have listed : Listed (Start.first HPCC SPRAY c d sides im x log).setting.image (Start.first HPCC SPRAY c d sides im x log).setting.values.identity :=
    Start.Launch.listed
  refine (run.loop.always (EmittersAll im) ?_ ?_).1
  · rintro ⟨id, role, slot⟩ mem
    cases role with
    | switch => trivial
    | host =>
      intro s₀ first
      obtain ⟨h, host, state, _⟩ := host_at run.began mem
      have copy := (List.forall₂_iff_get.mp start.hosts).2 slot
        (List.getElem?_eq_some_iff.mp first).1 (List.getElem?_eq_some_iff.mp host).1
      simp only [List.get_eq_getElem, (List.getElem?_eq_some_iff.mp first).2, (List.getElem?_eq_some_iff.mp host).2] at copy
      have same : (before.localState ⟨id, .host, slot⟩).privateState.rest.state.generators = s₀.generators := by
        rw [state, copy.1]; rfl
      rw [same]
      intro i g₀ g at₀ at' free
      cases at₀.symm.trans at'
      exact check.start (List.mem_of_getElem? first) at₀ free
  · intro f mem old
    obtain ⟨member, h, a, mark, seq, rows, req, parent, branch, called⟩ := run.loop.called f mem
    obtain ⟨x', s, sync, pending, eq⟩ := run.shown f mem
    obtain ⟨⟨id, role, slot⟩, e, input, res⟩ := f
    simp only at member parent branch called eq pending
    subst parent
    cases role with
    | switch => trivial
    | host =>
      intro s₀ first
      obtain ⟨s₁, first₁, sided⟩ := shipped_sided p recovery stages start o run mem
      exact Steadies.step (r := (Start.first HPCC SPRAY c d sides im x log).setting) check p.single stages.joined p.bound.controlled stages.staffed
        (eq ▸ occurs sync member) first sided.within
        (fun kind packet brings => ⟨brought_data listed sync pending kind brings, told rfl sync pending (.inr (congrArg EventProof.kind kind)) packet brings⟩)
        (fun kind carries u known is => noticed_timer rfl silent sync pending kind carries known is) branch called.1 (old s₀ first)

/-! ## The row -/

/-- **Each packet of a constant source is a step of the specification, also on a host with stages.** The premises are those of the
    constructor `constant` of `Sources`, as in `constant_sends`. `free` says that the packet comes from a constant source, and not
    from a stage. A host without stages has it for each place. -/
theorem staged_sends {brings : Raw → Seen} {marks : Mark} {carried : Nat → Nat → Option Hops} {a : Raw} {seq : Nat} {id : Nat}
    {input : RoleState Rows .host} {plan : Plan HostArm.Kept} {res : TransitionResult Rows .host} {time : Option Nat} {d : image.PacketDescriptor}
    {b : Born} {position : Usize} (check : ConstantsAll net) (one : OneSender net) (now : OccursAt net slot input.privateState.rest)
    (first : net.host_states.val[slot]? = some s₀) (free : Sourced s₀.stages.val position.val) (all : EmittersAll net ⟨id, .host, slot⟩ input)
    (came : brings a = some (time, d)) (sized : kindOf d.kind = .data ∧ (Given net (factsOf d) ∨ Edges.Fits net (factsOf d)))
    (does : Sources input a { d with ecn_marked := marks a } b) (found : input.privateState.rest.finds d.flow (some position))
    (plain : ∀ header, d.kind ≠ .TcpData header)
    (is : plan = inject input a { d with ecn_marked := marks a } (carried a.payload.val a.target.val) b)
    (follows : Follows a seq plan res) : ConstantSends net brings marks carried a seq input res := by
  subst is
  cases does with
  | preloaded alone =>
    obtain ⟨i, at', ran⟩ := alone
    obtain ⟨i', at2, ran'⟩ := found
    obtain rfl := Option.some.inj (at'.symm.trans at2)
    cases (Prod.mk.inj (Completion.same (ran.symm.trans ran'))).1
  | tcp _ kind => exact absurd kind (plain _)
  | @constant place g g' nodes next count generators out finds _ at' size step counted stored =>
    obtain rfl : place = position := by
      obtain ⟨i, at₁, ran⟩ := finds
      obtain ⟨i', at₂, ran'⟩ := found
      obtain rfl := Option.some.inj (at₁.symm.trans at₂)
      exact Option.some.inj (Prod.mk.inj (Completion.same (ran.symm.trans ran'))).1
    have flow := now.occurs.named finds.choose_spec.1 finds.choose_spec.2 at'
    obtain ⟨c, kind, status, due, token⟩ := constant_due step
    have length := check.size one now first free at' kind sized.2 sized.1 flow
    have good : (SourceProof.spec c).Consistent net.stop_time_ns.val g.packets_emitted.val g.bytes_emitted.val (SourceProof.next g.next_emission) := by
      obtain ⟨g₀, at₀, same'⟩ := now.before first at'
      obtain ⟨c₀, old⟩ : ∃ c₀, g₀.kind = .Constant c₀ := by
        have eq := now.fixed first
        have eq := congrArg (·[place.val]?) eq
        simp only [List.getElem?_map, at', at₀, Option.map_some, Option.some.injEq] at eq
        have eq := congrArg Prod.snd eq
        simp only [fixedOf, kind] at eq
        cases old : g₀.kind <;> rw [old] at eq <;> try cases eq
        exact ⟨_, rfl⟩
      obtain ⟨kind', good⟩ := all s₀ first _ g₀ g at₀ at' free c₀ old
      cases kind.symm.trans kind'
      exact good
    rw [now.occurs.image] at size step
    have timely := good.2
    simp only [SourceProof.next, status, SourceProof.status] at timely
    exact ⟨time, d, place, g, g', c, nodes, next, count, out, generators, came, length, at', flow, kind, token, timely.1, due ▸ timely.2, size,
      (constant_emits step kind length good).1, counted, stored, follows⟩

end DispatchProof.OnSpec
