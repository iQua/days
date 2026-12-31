import Proof.Dispatch.SwiftPaces
import Proof.Dispatch.SwiftTimeoutArm

/-! # The pacing timers in a run with Swift

The Swift dispatcher takes the timer of a Swift pair and the drain timer of a Swift receiver, and sends every other pacing
timer to the common dispatcher. `queue_pair_ticks` covers the timers of all queue pairs, `source_pacing` those of the
stages, and `drain_step` the drain timer. `swift_pacing_arm` is the arm of all of them. -/

namespace DispatchProof.HostArm

open Aeneas Aeneas.Std Result RustTime DaysExecutor DispatchSpec EventProof FelProof.Live
open Model Completion SwitchArm Alarm

variable {sentBits : SentBits}

/-- The packet of the timer is that of a drain timer. -/
def DrainTimed (x : Rust) (a : Raw) : Prop :=
  ∃ e, packets x a.payload.val = some e ∧ e.descriptor.kind = .SwiftDrainTimer

/-- **What a pacing timer does at a host in a run with Swift.** -/
abbrev SwiftPacing (image : SimulationImage (family (Role Kept))) (loaded timed : Nat → Option Content) : Body (family (Role Kept)) :=
  Split (fun _ a _ => Paired image loaded a) (Alarms image (Renews (tokenFlow image) tickQp)) (Queues image (SwiftPaces image timed))

/-- **The arm of `HostPacingTimer` in a run with Swift**, which may also have RoCE, constant sources and
    stages, and flows with PLB. It excludes HPCC. `d` is the driver of the run, and `e` its calls for these timers. -/
theorem swift_pacing_arm {image : SimulationImage (family (Role Kept))} {SPRAY TRIM : Bool} {A Y : Type} {d e : Driver A Rust Y}
    {net : RustTime.image.SimulationImage} {fits : SwitchArm.Facts → Prop}
    {fix : Fixed SwitchArm.Facts SideRecords (Option spray.DecodedPath)}
    {course : Course} {good : SwitchArm.Kept → Prop} {reached : Reached Kept}
    (owned : ExactStateOwnership image) (ids : UniqueNodeIds image)
    (oracle : DescriptorOracleWellFormed image) (distinct : ∀ p, (course p).Nodup)
    (listed : Listed image fix.identity)
    (nodes : net.nodes.val.length = image.nodes.length) (small : ∀ m ∈ image.nodes, m.id < image.nodes.length)
    (enters : Into.Enters d (Into.swiftly SPRAY TRIM))
    (outer : ∀ {x y n a old out}, e.ops.dispatch_into x n .HostPacingTimer a old = ok (.Ok (), y, out) →
      ¬FalconTimed image fix.loaded a ∧ ¬TimedBy image fix.loaded .TcpPacingTimer a ∧ d.ops.dispatch_into x n .HostPacingTimer a old = ok (.Ok (), y, out))
    (start : SwiftLoaded image fix.loaded) (pins : FalconPins net fix.loaded)
    (away : ∀ p, (image.packetIdentity p).kind = .rocePacingTimer → course p = [])
    (alone : ∀ {x s} {slot p q : Nat} {h : RustTime.image.HostState} {g g' : RustTime.image.FlowGeneratorState}, reached x s →
      (states x.hosts)[slot]? = some h → h.generators.val[p]? = some g → h.generators.val[q]? = some g' →
      g.flow = g'.flow → p = q)
    (sprayer : Sprayer SPRAY net)
    (steady : Tokens image net)
    (staffed : Staffed net)
    (ways : Ways image course net)
    (starts : ∀ {x s h} {m : NodeDescriptor} {p f}, reached x s → m ∈ image.nodes → m.kind = .host →
      (states x.hosts)[m.stateSlot]? = some h → fix.identity p = some f → Deferred f.kind →
      TcpTimeout.sends h f.flow = true → m.id ∈ course p)
    (filled : ∀ {x s}, reached x s → Filled sentBits image x)
    (lone : OneSender net) (timers : EmptyTimers net) (sized : ∀ t, Edges.Fits net t → fits t)
    (run : InRun e image (reads SPRAY net fits payloads) course fix .HostPacingTimer (SwiftPacing image fix.loaded fix.timed) reached)
    (buf : TimerBuffer e (view (hostStorage sentBits) image (SwitchArm.Inv sentBits image (hosts sentBits) good course payloads reached)))
    (held : buf.held = (hostStorage sentBits).timers)
    (rest' : buf.rest = Rest (hostStorage sentBits) image (SwitchArm.Inv sentBits image (hosts sentBits) good course payloads reached)) :
    Arm buf image (SwiftPacing image fix.loaded fix.timed) fix.marks .HostPacingTimer := by
  -- The packet of a timer with a token.
  have token : ∀ {x s} {a : Raw}, reached x s → Ticks image a →
      ∃ u e, fix.loaded a.payload.val = some u ∧ packets x a.payload.val = some e ∧ e.descriptor = u.2 ∧ SwiftToken u.2.kind :=
    fun there ticks => start.token away run there ticks
  refine Arm.split (on := fun _ _ a => Paired image fix.loaded a) (fun _ _ _ _ => .rfl) ?_ ?_
  · -- The queue pairs.
    refine queue_pair_ticks owned ids oracle distinct steady (fun {x _ _ n a _ _} there live due real host ran => ?_) listed
      (run.only fun _ _ on call => .inl ⟨on, call⟩) (buf.only _) held rest'
    obtain ⟨⟨ticks, u, loaded, kind⟩, ran⟩ := Driver.only_ran ran
    obtain ⟨outside, _, ran⟩ := outer ran
    obtain ⟨u', e, loaded', stored, eq, _⟩ := token there ticks
    obtain rfl := Option.some.inj (loaded.symm.trans loaded')
    rw [← eq] at kind
    have hostly : n.kind = .Host := hosted_by host.symm
    have ordinary : ∀ s ∈ net.host_states.val, ∀ g ∈ s.generators.val, g.flow = e.descriptor.flow →
        ∀ h, g.kind = .Falcon h → h.pacing_timer_payload ≠ a.payload := by
      intro s host g gen _ h is same
      obtain ⟨u, pin, k⟩ := pins _ host _ gen _ is
      exact outside (.inl ⟨ticks, u, same ▸ pin, k⟩)
    rcases kind with swift | kind
    · exact ⟨_, e, rfl, stored, by simp [swift, kindOf], ordinary, Into.swift_pacing enters hostly due real.store stored swift ran⟩
    · obtain ⟨blank, empty, ran⟩ := Into.commonly enters Into.pacing (.timer due ⟨real.store, e, stored, by
        rcases kind with kind | ⟨_, kind⟩ <;> rw [kind] <;> trivial⟩) ran
      exact ⟨blank, e, empty, stored, by rcases kind with kind | ⟨_, kind⟩ <;> simp [kind, kindOf],
        ordinary, (paced real stored ran).1 (kind.imp_right And.right)⟩
  -- A token without a queue pair is that of a drain timer.
  have drains : ∀ {x s} {a : Raw}, reached x s → ¬Paired image fix.loaded a → ¬FalconTimed image fix.loaded a →
      ¬TimedBy image fix.loaded .TcpPacingTimer a → Ticks image a → DrainTimed x a := by
    intro x s a there off outside other ticks
    obtain ⟨u, e, loaded, stored, eq, kind⟩ := token there ticks
    rcases kind with kind | kind | kind | kind | kind | kind
    · exact absurd ⟨ticks, u, loaded, .inl kind⟩ off
    · exact ⟨e, stored, eq ▸ kind⟩
    · exact absurd ⟨ticks, u, loaded, .inr kind⟩ off
    · exact False.elim <| outside (.inl ⟨ticks, u, loaded, kind⟩)
    · exact False.elim <| outside (.inr ⟨ticks, u, loaded, kind⟩)
    · exact False.elim <| other ⟨ticks, u, loaded, kind⟩
  let d' := e.only fun _ _ a => ¬Paired image fix.loaded a
  let buf' := buf.only fun _ _ a => ¬Paired image fix.loaded a
  have run' : InRun d' image (reads SPRAY net fits payloads) course fix .HostPacingTimer (Queues image (SwiftPaces image fix.timed)) reached :=
    run.only fun _ _ off call => .inr ⟨off, call⟩
  refine ⟨Queues.protocol ids oracle, ?_⟩
  -- The timers of the common dispatcher.
  have others : HandlesCase buf' image (Queues image (SwiftPaces image fix.timed)) fix.marks .HostPacingTimer Into.Common := by
    refine HandlesAt.part (Arm.handles (source_pacing owned ids oracle distinct listed nodes small (SPRAY := SPRAY)
      (fun ran => ?_) (fun {x _ _ n a _ _} there _ due host ran ticks => ?_) alone sprayer.on sprayer.charted
      steady staffed ways starts filled lone timers sized (run'.only fun _ _ _ => Queues.widen Paces.swift) (buf'.only _) held rest'))
        fun _ _ _ _ => Queues.widen Paces.swift
    · obtain ⟨is, ran⟩ := Driver.only_ran ran
      exact Into.commonly enters Into.pacing is (outer (Driver.only_ran ran).2).2.2
    · obtain ⟨is, ran⟩ := Driver.only_ran ran
      obtain ⟨e, stored, kind⟩ := drains there (Driver.only_ran ran).1 (outer (Driver.only_ran ran).2).1 (outer (Driver.only_ran ran).2).2.1 ticks
      have hostly : n.kind = .Host := hosted_by host.symm
      cases is with
      | switch here => rw [here] at hostly; cases hostly
      | timer _ carries =>
        obtain ⟨_, e', stored', free⟩ := carries
        obtain rfl := Option.some.inj (stored.symm.trans stored')
        rw [kind] at free; exact free
      | source due' | done due' | arrival due' | timeout due' => rw [due] at due'; cases due'
  -- The drain timer.
  have drained : HandlesCase buf' image (Queues image (SwiftPaces image fix.timed)) fix.marks .HostPacingTimer fun x _ a => DrainTimed x a := by
    intro x shown before n h a old children slot
    refine HandlesAt.part (on := fun x _ a => DrainTimed x a) (Arm.handles (turn_arm (SPRAY := SPRAY) owned ids oracle distinct listed nodes lone starts
      (fun {x y s n a old out h} there called kindA real owner stateAt _ _ _ _ => ?_) filled sized
      (run'.only fun _ _ _ call => call) (buf'.only _) held rest')) fun _ _ _ _ call => call
    obtain ⟨⟨e, stored, kind⟩, ran⟩ := Driver.only_ran called.ran
    have named : image.packetIdentity a.payload.val =
        ⟨a.payload.val, e.descriptor.flow.val, e.descriptor.size_bytes.val, kindOf e.descriptor.kind⟩ :=
      listed.packet (t := factsOf e.descriptor) (run.known there a.payload.val _ (identity_whole stored (by rw [kind]; decide)))
    obtain ⟨h', b, fit, turn, does, renewed⟩ := drain_step real owner stateAt stored named kind
      (Into.swift_drain enters (hosted_by (Prod.mk.inj called.role).1) kindA real.store stored kind (outer (Driver.only_ran ran).2).2.2)
    exact ⟨_, h', none, b, none, false, none, rfl, fit, turn.stays, nofun, ⟨none, b, none, does, rfl⟩, renewed⟩
  intro x shown before n h a old children slot eq sync wf live mem owner role call read ran
  subst eq
  have there := sync.valid.2.2.2.2.2.2.2.2.2
  have real := sync.valid.2.2.1
  have kindA : a.kind = .PacingTimer := by
    have := (Prod.mk.inj (show (NodeKind.host, EventKind.pacingTimer) = _ from role)).2
    cases k : a.kind <;> simp [k, EventProof.kind] at this ⊢
  refine HandlesCase.or others drained rfl ?_ sync wf live mem owner role call read ran
  by_cases drain : DrainTimed x a
  · exact .inr drain
  refine .inl (.timer kindA ⟨real.store, ?_⟩)
  have ticks : (project fix.marks a).kind = .pacingTimer := congrArg EventProof.kind kindA
  rcases (run.begins there _ live.1).timer ticks with token | later
  · exact absurd (drains there (Driver.only_ran ran).1 (outer (Driver.only_ran ran).2).1 (outer (Driver.only_ran ran).2).2.1 token) drain
  · obtain ⟨u, now, _, kind⟩ := run.carried there _ live.1 ⟨ticks, later⟩
    obtain ⟨e, stored, is⟩ := Option.bind_eq_some_iff.mp now
    split at is <;> cases is
    exact ⟨e, stored, by rcases kind with kind | kind <;> rw [kind] <;> trivial⟩

/-- What the scheduling results need of this arm. -/
theorem swift_pacing_lawful {image : SimulationImage (family (Role Kept))} {choice : Choice (family (Role Kept))}
    {loaded timed : Nat → Option Content} (machine : MachineState (family (Role Kept))) :
    Lawful image choice (SwiftPacing image loaded timed) :=
  (ticks_lawful machine).split (Queues.lawful SwiftPaces.once machine)

end DispatchProof.HostArm
