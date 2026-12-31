import Proof.Dispatch.CompletionArm
import Proof.Dispatch.StageAnswer
import Proof.Dispatch.StageTurn
import Proof.Dispatch.BbrTickArm
import Proof.Dispatch.TickArm

/-! # The pacing timers of a host

The token of a queue pair dispatches to `queue_pair_ticks`. A data packet ends a compute interval
and a stage message ends its lead. `Paces` describes these two stage timers. `pacing_arm` handles
all three cases when Swift is off. -/

namespace DispatchProof.HostArm

open Aeneas Aeneas.Std Result RustTime DaysExecutor DispatchSpec EventProof FelProof.Live
open Model Completion SwitchArm Alarm
open SourceTick hiding Children

variable {sentBits : SentBits}

/-- **One tick of a stage.** `timed` is what the run fixes for a packet that a timer
    carries for later. Each case names the shipped step. -/
inductive Paced (image : SimulationImage (family (Role Kept))) (timed : Nat → Option Content) (st : Source) (a : Raw) :
    Option RustTime.image.PacketDescriptor → Born → Option stage_index.HostStageSlot → Prop
  /-- The end of a compute interval. -/
  | compute {u b mark} (carries : Deferred (image.packetIdentity a.payload.val).kind)
      (known : timed a.payload.val = some u) (data : u.2.kind = .Data)
      (does : StageTicks false u.2.flow st.privateState.rest (portIn st) a b mark) : Paced image timed st a none b mark
  /-- The end of the lead of a stage message. -/
  | message {u b mark} (carries : Deferred (image.packetIdentity a.payload.val).kind)
      (known : timed a.payload.val = some u) (notice : u.2.kind = .StageNotify)
      (does : StageTicks true u.2.flow st.privateState.rest (portIn st) a b mark) : Paced image timed st a none b mark

theorem Paced.once {image : SimulationImage (family (Role Kept))} {timed : Nat → Option Content} {st : Source} {a : Raw}
    {own own' : Option RustTime.image.PacketDescriptor} {b b' : Born} {mark mark' : Option stage_index.HostStageSlot}
    (one : Paced image timed st a own b mark) (two : Paced image timed st a own' b' mark') : own = own' ∧ b = b' ∧ mark = mark' := by
  cases one with
  | compute carries known data does =>
    cases two with
    | compute _ known' _ does' => cases known.symm.trans known'; exact ⟨rfl, does.once does'⟩
    | message _ known' notice => cases known.symm.trans known'; cases data.symm.trans notice
  | message carries known notice does =>
    cases two with
    | compute _ known' data => cases known.symm.trans known'; cases data.symm.trans notice
    | message _ known' _ does' => cases known.symm.trans known'; exact ⟨rfl, does.once does'⟩

/-- **The plan of the pacing timers.** -/
def Paces (image : SimulationImage (family (Role Kept))) (timed : Nat → Option Content) : Plans (Role Kept)
  | .switch, _, _, _ => False
  | .host, st, a, plan => ∃ own b mark, Paced image timed st a own b mark ∧ plan = tickPlan st a own b mark

theorem Paces.once {image : SimulationImage (family (Role Kept))} {timed : Nat → Option Content} {k : NodeKind}
    {st : RoleState (family (Role Kept)) k} {a : Raw} {plan plan' : Plan (Role Kept k)}
    (one : Paces image timed k st a plan) (two : Paces image timed k st a plan') : plan = plan' := by
  cases k with
  | switch => exact one.elim
  | host =>
    obtain ⟨own, b, mark, does, rfl⟩ := one
    obtain ⟨own', b', mark', does', rfl⟩ := two
    obtain ⟨rfl, rfl, rfl⟩ := does.once does'
    rfl

attribute [local simp] core.result.Result.Insts.CoreOpsTry.branch
  core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual

/-- **The shipped dispatcher**: the packet of the timer chooses the handler. -/
theorem paced {SPRAY : Bool} {x y : Rust} {node : RustTime.image.NodeDescriptor} {a : Raw} {before out : Children}
    {e : StoreSpec.Entry RustTime.image.PacketDescriptor} (real : Real (hostStorage sentBits) x)
    (stored : packets x a.payload.val = some e)
    (run : scalar.host.TransitionState.dispatch_host_pacing_timer SPRAY x node a before = ok (.Ok (), y, out)) :
    (e.descriptor.kind = .RocePacingTimer ∨ e.descriptor.kind = .HpccPacingTimer →
      scalar.host.pair.TransitionState.host_pair_tick x node a e.descriptor.flow before = ok (.Ok (), y, out)) ∧
    (e.descriptor.kind = .Data → StageHandler SPRAY false x node a e.descriptor.flow before y out) ∧
    (e.descriptor.kind = .StageNotify → StageHandler SPRAY true x node a e.descriptor.flow before y out) := by
  unfold scalar.host.TransitionState.dispatch_host_pacing_timer at run
  obtain ⟨r, read, run⟩ := bound run
  cases r with
  | Err e => simp at run
  | Ok d =>
  have at' : d = e.descriptor := by
    unfold scalar.TransitionState.packet at read
    obtain ⟨e', stored', eq⟩ := packet_read real.store read
    rw [← eq, Option.some.inj (stored'.symm.trans stored)]
  subst at'
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at run
  refine ⟨fun token => ?_, fun kind => ?_, fun kind => ?_⟩
  · rcases token with kind | kind <;> simp only [kind, bind_ok, uncurry, ite_true] at run <;> exact run
  · simp only [kind, bind_ok, Bool.false_eq_true, ite_false, uncurry] at run
    exact run
  · simp only [kind, bind_ok, Bool.false_eq_true, ite_false, ite_true, uncurry] at run
    exact run

/-- A fact about the senders of each host, at one host. -/
private theorem at_slot {P} {x : Rust} (each : Each P x) {slot : Nat} {s : RustTime.image.HostState}
    (host : (states x.hosts)[slot]? = some s) : P s.generators.val
      ⟨s.roce_selective, (indices x.hosts)[slot]?.map fun i => i.index.generators_by_flow, receiversOf s, s.stages.val,
        (indices x.hosts)[slot]?.map fun i => i.index.stage_views,
        (indices x.hosts)[slot]?.map fun i => i.index.receivers_by_flow, s.next_payload_seq.val, waitingOf s.pfc,
        turnsOf s.generators.val.length s.pfc, scores s.tcp_receivers⟩ :=
  each.at' (slot := slot) (by unfold senders; rw [List.getElem?_map, host]; rfl)
    (by unfold others; rw [List.getElem?_mapIdx, host]; rfl)

/-- **Who runs a compute stage**, as the validator checks it in the image: a constant source. -/
structure Staffed (net : RustTime.image.SimulationImage) : Prop where
  constant : ∀ h ∈ net.host_states.val, ∀ {p : Nat} {g : RustTime.image.FlowGeneratorState} {r w}, h.generators.val[p]? = some g →
    h.stages.val[p]? = some (some r) → r.role = .Compute w → ∃ c, g.kind = .Constant c

/-- A stage of a reached state and its sender are at the same place in the image, with the same fixed parts. -/
theorem Still.staged {net : RustTime.image.SimulationImage} {x : Rust} (still : Still net x) {h : RustTime.image.HostState}
    (host : h ∈ states x.hosts) {p : Nat} {g : RustTime.image.FlowGeneratorState} {r : RustTime.image.CollectiveStage}
    (sender : h.generators.val[p]? = some g) (stage : h.stages.val[p]? = some (some r)) :
    ∃ h0 ∈ net.host_states.val, ∃ g0 r0, h0.generators.val[p]? = some g0 ∧ h0.stages.val[p]? = some (some r0) ∧
      fixedOf g0 = fixedOf g ∧ plannedOf r0 = plannedOf r := by
  obtain ⟨slot, at'⟩ := List.mem_iff_getElem?.mp host
  obtain ⟨h0, first, gens, stages⟩ := still.host_at at'
  have gens := congrArg (·[p]?) gens
  have stages := congrArg (·[p]?) stages
  simp only [HostArm.planned, List.getElem?_map, sender, stage, Option.map_some] at gens stages
  obtain ⟨g0, there, one⟩ := Option.map_eq_some_iff.mp gens
  obtain ⟨o, there', two⟩ := Option.map_eq_some_iff.mp stages
  obtain ⟨r0, rfl, two⟩ := Option.map_eq_some_iff.mp two
  exact ⟨h0, List.mem_of_getElem? first, g0, r0, there, there', one, Option.some.inj two⟩

/-- No call changes the kind of a sender or the role of a stage. -/
theorem Staffed.constant_here {net : RustTime.image.SimulationImage} {x : Rust} (staffed : Staffed net) (still : Still net x)
    {h : RustTime.image.HostState} (host : h ∈ states x.hosts) {p : Nat} {g : RustTime.image.FlowGeneratorState}
    {r : RustTime.image.CollectiveStage} {w} (sender : h.generators.val[p]? = some g) (stage : h.stages.val[p]? = some (some r))
    (role : r.role = .Compute w) : ∃ c, g.kind = .Constant c := by
  obtain ⟨h0, first, g0, r0, at', stage', fixed, same'⟩ := still.staged host sender stage
  obtain ⟨c, kind⟩ := staffed.constant h0 first at' stage' ((congrArg (·.role) same').trans role)
  have fixed := congrArg Prod.snd fixed
  simp only [fixedOf, kind] at fixed
  split at fixed <;> first | cases fixed | exact ⟨_, ‹_›⟩

/-- **The way of a stage message** `p` from the host `m`: its target is another LP of its course, over a
    channel of its own with this delay. -/
structure MessageWay (image : SimulationImage (family (Role Kept))) (course : Course) (m : NodeDescriptor) (p target delay : Nat) :
    Prop where
  away : target ≠ m.id
  peer : ∃ m' ∈ image.nodes, target = m'.id
  course : target ∈ course p
  channel : ∃ c ∈ image.channels, c.source = m.id ∧ c.target = target ∧ c.eventKind = .remoteArrival ∧
    c.lane = .stageNotify ∧ c.minDelayNs = delay

/-- **The ways of the stage messages of an image.** A constant source keeps the time that its message takes. -/
def Ways (image : SimulationImage (family (Role Kept))) (course : Course) (net : RustTime.image.SimulationImage) : Prop :=
  ∀ m ∈ image.nodes, m.kind = .host → ∀ h, net.host_states.val[m.stateSlot]? = some h → ∀ g ∈ h.generators.val, ∀ c,
    g.kind = .Constant c → ∀ p, (image.packetIdentity p).kind = .stageNotify → (image.packetIdentity p).flow = g.flow.val →
      ∀ f, flowOf net g.flow = some f → MessageWay image course m p f.target.val c.first_departure_ns.val

/-- No call changes this time, so the ways hold in a reached state. -/
theorem Ways.here {image : SimulationImage (family (Role Kept))} {course : Course} {net : RustTime.image.SimulationImage}
    {x : Rust} (ways : Ways image course net) (still : Still net x) {m : NodeDescriptor} (mem : m ∈ image.nodes)
    (host : m.kind = .host) {h : RustTime.image.HostState} (at' : (states x.hosts)[m.stateSlot]? = some h)
    {g : RustTime.image.FlowGeneratorState} (sender : g ∈ h.generators.val) {c} (constant : g.kind = .Constant c) {p : Nat}
    (kind : (image.packetIdentity p).kind = .stageNotify) (flow : (image.packetIdentity p).flow = g.flow.val)
    {f} (found : flowOf net g.flow = some f) : MessageWay image course m p f.target.val c.first_departure_ns.val := by
  obtain ⟨h0, first, gens, _⟩ := still.host_at at'
  have inside : fixedOf g ∈ h0.generators.val.map fixedOf := gens ▸ List.mem_map_of_mem sender
  obtain ⟨g0, there, eq⟩ := List.mem_map.mp inside
  have same : g0.flow = g.flow := congrArg Prod.fst eq
  have eq := congrArg Prod.snd eq
  simp only [fixedOf, constant] at eq
  split at eq <;> try cases eq
  rename_i c0 kind0
  rw [← (Transport.constant.inj eq).2]
  exact ways m mem host h0 first g0 there c0 kind0 p kind (same ▸ flow) f (same ▸ found)

/-- **The stage timers**, with and without spraying. `bare` says that no call of the driver has the token of a
    queue pair. About the image it takes that the timer of a queue pair carries its token (`steady`), who runs the stages
    (`staffed`), and the ways of the stage messages (`ways`). With spraying it also takes the choices of the image (`charted`).
    About the states it takes that a host has one sender for a flow (`alone`), and that a packet starts at the host with the
    flow's sender (`starts`). -/
theorem source_pacing {image : SimulationImage (family (Role Kept))} {SPRAY : Bool} {A Y : Type} {d : Driver A Rust Y}
    {net : RustTime.image.SimulationImage} {fits : SwitchArm.Facts → Prop}
    {fix : Fixed SwitchArm.Facts SideRecords (Option spray.DecodedPath)}
    {course : Course} {good : SwitchArm.Kept → Prop} {reached : Reached Kept}
    (owned : ExactStateOwnership image) (ids : UniqueNodeIds image)
    (oracle : DescriptorOracleWellFormed image) (distinct : ∀ p, (course p).Nodup)
    (listed : Listed image fix.identity)
    (nodes : net.nodes.val.length = image.nodes.length) (small : ∀ m ∈ image.nodes, m.id < image.nodes.length)
    (routes : Routes d .HostPacingTimer (scalar.host.TransitionState.dispatch_host_pacing_timer SPRAY))
    (bare : ∀ {x y s n a old out}, reached x s → project fix.marks a ∈ s.pending → a.kind = .PacingTimer →
      (descriptor n).kind = .host → d.ops.dispatch_into x n .HostPacingTimer a old = ok (.Ok (), y, out) → ¬Ticks image a)
    (alone : ∀ {x s} {slot p q : Nat} {h : RustTime.image.HostState} {g g' : RustTime.image.FlowGeneratorState}, reached x s →
      (states x.hosts)[slot]? = some h → h.generators.val[p]? = some g → h.generators.val[q]? = some g' →
      g.flow = g'.flow → p = q)
    (moded : SPRAY = true → net.spray.isSome = true)
    (charted : SPRAY = true → ∀ plan, net.spray = some plan → Charted plan)
    (steady : Tokens image net)
    (staffed : Staffed net)
    (ways : Ways image course net)
    (starts : ∀ {x s h} {m : NodeDescriptor} {p f}, reached x s → m ∈ image.nodes → m.kind = .host →
      (states x.hosts)[m.stateSlot]? = some h → fix.identity p = some f → Deferred f.kind →
      TcpTimeout.sends h f.flow = true → m.id ∈ course p)
    (filled : ∀ {x s}, reached x s → Filled sentBits image x)
    (lone : OneSender net) (timers : EmptyTimers net) (sized : ∀ t, Edges.Fits net t → fits t)
    (run : InRun d image (reads SPRAY net fits payloads) course fix .HostPacingTimer
      (Queues image (Paces image fix.timed)) reached)
    (buf : TimerBuffer d (view (hostStorage sentBits) image (SwitchArm.Inv sentBits image (hosts sentBits) good course payloads reached)))
    (held : buf.held = (hostStorage sentBits).timers)
    (rest' : buf.rest = Rest (hostStorage sentBits) image (SwitchArm.Inv sentBits image (hosts sentBits) good course payloads reached)) :
    Arm buf image (Queues image (Paces image fix.timed)) fix.marks .HostPacingTimer := by
  refine turn_arm (SPRAY := SPRAY) owned ids oracle distinct listed nodes lone starts ?_ filled sized run buf held rest'
  intro x y s n a old out h there called kindA real owner stateAt older apart news unissued
  obtain ⟨blank, empty, ran⟩ := routes called.ran
  have still := run.still there
  obtain ⟨e, stored, which⟩ : ∃ e, packets x a.payload.val = some e ∧
      (e.descriptor.kind = .Data ∨ e.descriptor.kind = .StageNotify) := by
    have ticks : (project fix.marks a).kind = .pacingTimer := congrArg EventProof.kind kindA
    rcases (run.begins there _ called.least.1).timer ticks with token | later
    · exact absurd token (bare there called.least.1 kindA (Prod.mk.inj called.role).1.symm called.ran)
    · obtain ⟨u, now, _, kind⟩ := run.carried there _ called.least.1 ⟨ticks, later⟩
      obtain ⟨e, stored, is⟩ := Option.bind_eq_some_iff.mp now
      split at is <;> cases is
      exact ⟨e, stored, kind⟩
  have low : a.target.val < x.image.nodes.val.length := by
    rw [still.image, nodes, ← owner]; exact small _ called.node
  have named : image.packetIdentity a.payload.val =
      ⟨a.payload.val, e.descriptor.flow.val, e.descriptor.size_bytes.val, kindOf e.descriptor.kind⟩ :=
    listed.packet (t := factsOf e.descriptor) (run.known there a.payload.val _
      (identity_whole stored (by rcases which with k | k <;> rw [k] <;> decide)))
  have counted := at_slot still.counted stateAt
  have steers : Steers SPRAY x := ⟨still.choosing, fun on => still.sprays.trans (moded on), fun on plan is => charted on plan (still.image ▸ is)⟩
  obtain ⟨_, data, notice⟩ := paced real stored ran
  have carried : Deferred (kindOf e.descriptor.kind) → ∃ u, fix.timed a.payload.val = some u ∧ u.2 = e.descriptor := by
    intro deferred
    have due : Books image (project fix.marks a) := by
      change Books image (EventProof.wire a (fix.marks a))
      rw [run.quiet a (by simp [kindA]) (by simp [kindA]) (by simp [kindA])]
      exact ⟨by simp [EventProof.wire, kindA, EventProof.kind], by
        change Deferred (image.packetIdentity a.payload.val).kind; rw [named]; exact deferred⟩
    obtain ⟨u, now, known, _⟩ := run.carries there _ called.least.1 due
    refine ⟨u, known, ?_⟩
    obtain ⟨e', stored', is⟩ := Option.bind_eq_some_iff.mp now
    obtain rfl := Option.some.inj (stored'.symm.trans stored)
    split at is <;> cases is
    rfl
  have single := OneSender.single lone
  -- The two ticks of a stage.
  have staged : ∀ message, (message = true → e.descriptor.kind = .StageNotify) → Deferred (kindOf e.descriptor.kind) →
      StageHandler SPRAY message x n a e.descriptor.flow blank y out →
      ∃ h' b mark, (∀ p ∈ b.ids, ∀ e, packets y p = some e → Edges.Fits net (factsOf e.descriptor)) ∧ Turn SPRAY x y n.state_slot.val a h h' none b blank out mark
          (fun p => (image.packetIdentity p).kind = .rocePacingTimer) (TickLeaves image course a) ∧
        StageTicks message e.descriptor.flow (rowOf sentBits x n.state_slot.val h).rest (portIn (hostOf sentBits x n.state_slot.val h)) a b mark ∧
        Renewed (rowOf sentBits x n.state_slot.val h).rest (tickPlan (hostOf sentBits x n.state_slot.val h) a none b mark).rest := by
    intro message leads' deferred handled
    have inside := List.mem_of_getElem? stateAt
    have books : Books image (EventProof.wire a false) := ⟨by simp [EventProof.wire, kindA, EventProof.kind], by
      change Deferred (image.packetIdentity a.payload.val).kind; rw [named]; exact deferred⟩
    obtain ⟨i, index⟩ : ∃ i, (indices x.hosts)[n.state_slot.val]? = some i := by
      cases message with
      | false => obtain ⟨_, _, _, _, _, _, _, _, _, _, _, E, _⟩ := compute_ticked real.whole real.store handled; exact ⟨_, E.slot⟩
      | true => obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, E, _⟩ := notify_ticked real.whole handled; exact ⟨_, E.slot⟩
    have supplied : Supplied x n.id h i noCauses :=
      { whole := real.whole, store := real.store, low := owner ▸ low, sorted := still.sent.order, older := owner ▸ older
        counted := counted, unreleased := at_slot still.unreleased stateAt, agrees := at_slot still.boarded stateAt, sound := {
        keyed := keyed_none
        finds := fun is => at_slot still.finds stateAt (by rw [index]; exact is)
        sole := fun one two flow => alone there stateAt one two flow } }
    obtain ⟨apart', booked⟩ := apart books
    obtain ⟨z, op, c, ms, q, last, T⟩ := stage_ticked supplied owner apart' stateAt index
      (fun one two role => staffed.constant_here still inside one two role) handled
    have numbered := T.numbered owner low
    have entered := T.stored.entered.perm (made_perm ms)
    -- With spraying each segment of the starts gets its path.
    have drawn : DrawnAll SPRAY x y (ms.flatMap Begun.burst) :=
      steers.injected T.row.injects (fun q new => by
        obtain ⟨⟨home, above, _⟩, _⟩ := T.fresh owner low q (List.mem_append_left _ new)
        exact unissued home above) (by
        have := entered.distinct
        rw [List.map_append, List.nodup_append] at this
        exact this.1)
    have meets : ∀ q ∈ ms.filterMap Begun.packet, Edges.Fits net (factsOf q) := fun q new =>
      start_fits timers still stateAt (T.begets q new)
    refine ⟨_, _, _, fun p inside f now => ?_, stage_turn (SPRAY := SPRAY) (sentBits := sentBits) T owner low older apart' booked stored deferred ?_ drawn ?_,
      by rw [show portIn (hostOf sentBits x n.state_slot.val h) = _ from port_in]; exact T.does index rfl rfl rfl rfl rfl, T.renewed rfl⟩
    · obtain ⟨q, new, rfl⟩ := List.mem_map.mp (show p ∈ (ms.flatMap Begun.burst ++ ms.filterMap Begun.packet).map (·.id.val) by
        rw [List.map_append]; exact inside)
      obtain rfl := Option.some.inj ((entered.fresh q new).2.symm.trans now)
      rcases List.mem_append.mp new with new | new
      · exact T.begins.windows_fit still single stateAt (fun _ g at' idle => ⟨g, at', rfl, idle⟩) rfl q new
      · exact meets q new
    · intro t own
      have bare := steady.ticks still inside own
      refine ⟨bare, fun eq => not_deferred bare (by rw [eq, named]; exact deferred), fun isNew => ?_⟩
      obtain ⟨p, new, eq⟩ := List.mem_map.mp isNew
      obtain ⟨home, above, _, which, _⟩ := numbered p new
      have fixed := listed.packet (news home above (entered.fresh p (List.mem_append_right _ new)).2 (meets p new))
      rw [eq] at fixed
      refine not_deferred bare (fixed ▸ ?_)
      change Deferred (kindOf p.kind)
      rcases which with k | k <;> rw [k]
      · exact .inl rfl
      · exact .inr rfl
    · intro child rows r is mem remote unmarked target payload time only'
      obtain ⟨way, g, departs, sender, flow, leads⟩ := T.leaves
      cases message with
      | false => cases (show op = none from departs).symm.trans is
      | true =>
        obtain ⟨f, child', look, run', eq⟩ := departs
        obtain rfl := Option.some.inj (eq.symm.trans is)
        obtain ⟨d, constant', rfl⟩ := leads rfl
        obtain ⟨aim, _, _, later⟩ := message_leaves run'
        have notice' := leads' rfl
        have W := ways.here (p := a.payload.val) still called.node (Prod.mk.inj called.role).1.symm stateAt sender constant'
          (by rw [named]; change kindOf _ = _; rw [notice']; rfl) (by rw [named, flow]) (by rw [flow, ← still.image]; exact look)
        have target' : r.event.target.val = f.target.val := by rw [target, aim]
        have here : (descriptor n).id = a.target.val := congrArg (fun i : event.NodeId => i.val) owner
        refine ⟨by rw [named]; change kindOf _ = _; rw [notice']; rfl, ?_, ?_, ?_, ?_, only'⟩
        · rw [target', ← here]; exact W.away
        · rw [target']; exact W.peer
        · obtain ⟨ch, declared, source, aims, sort, lane, delay⟩ := W.channel
          refine ⟨ch, declared, ⟨source.trans here, aims.trans target'.symm, sort.trans ?_, ?_⟩, ?_⟩
          · simp [Recorded.wire, EventProof.wire, remote, EventProof.kind]
          · change some ch.lane = (image.packetIdentity r.event.payload.val).kind.deliveryLane
            rw [lane, payload, named]
            change _ = (kindOf e.descriptor.kind).deliveryLane
            rw [notice']; rfl
          · unfold ChannelAdvance
            rw [lane]
            change r.event.key.time_ns.val = a.key.time_ns.val + ch.minDelayNs
            rw [time, later, delay]
        · rw [target']; exact W.course
  refine ⟨blank, ?_⟩
  rcases which with kind | kind
  · have run' := data kind
    have deferred : Deferred (image.packetIdentity a.payload.val).kind := by rw [named]; exact .inl (by rw [kind]; rfl)
    obtain ⟨u, known, desc⟩ := carried (.inl (by rw [kind]; rfl))
    obtain ⟨h', b, mark, meets, turn, does, renewed⟩ := staged false nofun (.inl (by rw [kind]; rfl)) run'
    exact ⟨h', none, b, mark, false, none, empty, meets, turn, nofun, ⟨none, b, mark, .compute deferred known (by rw [desc]; exact kind)
      (by rw [desc]; exact does), rfl⟩, renewed⟩
  · obtain ⟨u, known, desc⟩ := carried (.inr (by rw [kind]; rfl))
    obtain ⟨h', b, mark, meets, turn, does, renewed⟩ := staged true (fun _ => kind) (.inr (by rw [kind]; rfl)) (notice kind)
    exact ⟨h', none, b, mark, false, none, empty, meets, turn, nofun, ⟨none, b, mark, .message (by rw [named, kind]; exact .inr rfl) known (by rw [desc]; exact kind)
      (by rw [desc]; exact does), rfl⟩, renewed⟩

/-- What the scheduling results need of this arm. -/
theorem source_pacing_lawful {image : SimulationImage (family (Role Kept))} {choice : Choice (family (Role Kept))}
    {timed : Nat → Option Content} (machine : MachineState (family (Role Kept))) :
    Lawful image choice (Queues image (Paces image timed)) :=
  Queues.lawful Paces.once machine

/-! ## The whole arm -/

/-- **What a pacing timer does at a host**: the departure of a sender with BBR for its packet, the tick of a queue pair for a token, and
    the plan `Paces` for any other timer. -/
abbrev Pacing (image : SimulationImage (family (Role Kept))) (loaded timed : Nat → Option Content) : Body (family (Role Kept)) :=
  Split (fun _ a _ => TimedBy image loaded .TcpPacingTimer a) (Retimes image (SenderTicks image))
    (Split (fun _ a _ => Ticks image a) (Alarms image (Renews (tokenFlow image) tickQp)) (Queues image (Paces image timed)))

/-- **The arm of `HostPacingTimer`** in runs without Swift, with and without spraying, on the shipped dispatcher. The
    premises are those of `source_pacing`. `tokens` says that a pending token is stored. -/
theorem pacing_arm {image : SimulationImage (family (Role Kept))} {HPCC SPRAY : Bool} {A Y : Type} {d : Driver A Rust Y}
    {net : RustTime.image.SimulationImage} {fits : SwitchArm.Facts → Prop}
    {fix : Fixed SwitchArm.Facts SideRecords (Option spray.DecodedPath)}
    {course : Course} {good : SwitchArm.Kept → Prop} {reached : Reached Kept}
    (owned : ExactStateOwnership image) (ids : UniqueNodeIds image)
    (oracle : DescriptorOracleWellFormed image) (distinct : ∀ p, (course p).Nodup)
    (listed : Listed image fix.identity)
    (nodes : net.nodes.val.length = image.nodes.length) (small : ∀ m ∈ image.nodes, m.id < image.nodes.length)
    (routes : Routes d .HostPacingTimer (scalar.host.TransitionState.dispatch_host_pacing_timer SPRAY))
    (ordinary : ∀ h ∈ net.host_states.val, ∀ g ∈ h.generators.val, ∀ handle, g.kind ≠ .Falcon handle)
    (tokens : ∀ {x s} {a : Raw}, reached x s → project fix.marks a ∈ s.pending → a.kind = .PacingTimer →
      Ticks image a → ∃ u e, fix.loaded a.payload.val = some u ∧ packets x a.payload.val = some e ∧ e.descriptor = u.2 ∧
        (Token HPCC u.2.kind ∨ u.2.kind = .TcpPacingTimer))
    (departing : Departing image net fix.loaded fix.identity) (away : ∀ p, (image.packetIdentity p).kind = .rocePacingTimer → course p = [])
    (sprayer : Sprayer SPRAY net)
    (alone : ∀ {x s} {slot p q : Nat} {h : RustTime.image.HostState} {g g' : RustTime.image.FlowGeneratorState}, reached x s →
      (states x.hosts)[slot]? = some h → h.generators.val[p]? = some g → h.generators.val[q]? = some g' →
      g.flow = g'.flow → p = q)
    (steady : Tokens image net)
    (staffed : Staffed net)
    (ways : Ways image course net)
    (starts : ∀ {x s h} {m : NodeDescriptor} {p f}, reached x s → m ∈ image.nodes → m.kind = .host →
      (states x.hosts)[m.stateSlot]? = some h → fix.identity p = some f → Deferred f.kind →
      TcpTimeout.sends h f.flow = true → m.id ∈ course p)
    (segments : ∀ {x s h} {m : NodeDescriptor} {p f}, reached x s → m ∈ image.nodes → m.kind = .host →
      (states x.hosts)[m.stateSlot]? = some h → fix.identity p = some f → f.kind = .data →
      TcpTimeout.sends h f.flow = true → m.id ∈ course p)
    (filled : ∀ {x s}, reached x s → Filled sentBits image x)
    (lone : OneSender net) (timers : EmptyTimers net) (sized : ∀ t, Edges.Fits net t → fits t)
    (run : InRun d image (reads SPRAY net fits payloads) course fix .HostPacingTimer (Pacing image fix.loaded fix.timed) reached)
    (buf : TimerBuffer d (view (hostStorage sentBits) image (SwitchArm.Inv sentBits image (hosts sentBits) good course payloads reached)))
    (held : buf.held = (hostStorage sentBits).timers)
    (rest' : buf.rest = Rest (hostStorage sentBits) image (SwitchArm.Inv sentBits image (hosts sentBits) good course payloads reached)) :
    Arm buf image (Pacing image fix.loaded fix.timed) fix.marks .HostPacingTimer := by
  refine Arm.split (on := fun _ _ a => TimedBy image fix.loaded .TcpPacingTimer a) (fun _ _ _ _ => .rfl) ?_ ?_
  · exact departures owned ids oracle distinct listed steady nodes departing away (fun ran => (Driver.only_ran ran).1)
      (fun _ _ _ _ _ ran => routes (Driver.only_ran ran).2) sprayer lone small filled segments sized
      (run.only fun _ _ on call => .inl ⟨on, call⟩) (buf.only _) held rest'
  have run := run.only (part := Split (fun _ a _ => Ticks image a) (Alarms image (Renews (tokenFlow image) tickQp)) (Queues image (Paces image fix.timed)))
    (on := fun _ _ a => ¬TimedBy image fix.loaded .TcpPacingTimer a) fun _ _ off call => .inr ⟨off, call⟩
  refine Arm.split (on := fun _ _ a => Ticks image a) (fun _ _ _ _ => .rfl) ?_ ?_
  · refine queue_pair_ticks owned ids oracle distinct steady (fun {x _ _ _ a _ _} there live due real _ ran => ?_) listed
      (run.only fun _ _ on call => .inl ⟨on, call⟩) ((buf.only _).only _) held rest'
    obtain ⟨on, ran⟩ := Driver.only_ran ran
    obtain ⟨other, ran⟩ := Driver.only_ran ran
    obtain ⟨blank, empty, ran⟩ := routes ran
    obtain ⟨u, e, loaded, stored, eq, token⟩ := tokens there live.1 due on
    have token : Token HPCC e.descriptor.kind := eq ▸ token.resolve_right fun is => other ⟨on, u, loaded, is⟩
    exact ⟨blank, e, empty, stored, by rcases token with kind | ⟨_, kind⟩ <;> simp [kind, kindOf],
      (fun h host g sender _ handle kind _ => ordinary h host g sender handle kind), (paced real stored ran).1 (token.imp_right And.right)⟩
  · exact source_pacing owned ids oracle distinct listed nodes small (fun ran => routes (Driver.only_ran (Driver.only_ran ran).2).2)
      (fun _ _ _ _ ran => (Driver.only_ran ran).1) alone sprayer.on sprayer.charted steady staffed ways starts filled lone timers sized
      (run.only fun _ _ off call => .inr ⟨off, call⟩) ((buf.only _).only _) held rest'

/-- What the scheduling results need of this arm. -/
theorem pacing_lawful {image : SimulationImage (family (Role Kept))} {choice : Choice (family (Role Kept))}
    {loaded timed : Nat → Option Content} (machine : MachineState (family (Role Kept))) :
    Lawful image choice (Pacing image loaded timed) :=
  (departures_lawful machine).split ((ticks_lawful machine).split (source_pacing_lawful machine))

end DispatchProof.HostArm
