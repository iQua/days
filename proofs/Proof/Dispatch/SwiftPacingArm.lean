import Proof.Dispatch.SwiftPaces
import Proof.Dispatch.SwiftTokens

/-! # The pacing timers in a run with Swift

The Swift dispatcher takes the timer of a Swift pair and the drain timer of a Swift receiver, and
sends every other pacing timer to the common dispatcher. `swift_turn` covers the first two, and
`pacing_arm` the others. `swift_pacing_arm` is the arm of both, with the plan `SwiftPaces`. -/

namespace DispatchProof.HostArm

open Aeneas Aeneas.Std Result RustTime DaysExecutor DispatchSpec EventProof FelProof.Live
open Model Completion SwitchArm
open SourceTick hiding Children

variable {sentBits : SentBits}

/-- The packet of the timer is one of the two that Swift takes. -/
def SwiftTimed (x : Rust) (a : Raw) : Prop :=
  ∃ e, packets x a.payload.val = some e ∧ ¬Into.Unclocked e.descriptor.kind

theorem Paces.swift {image : SimulationImage (family (Role Kept))} {timed : Nat → Option Content} {k : NodeKind}
    {st : RoleState (family (Role Kept)) k} {a : Raw} {plan : Plan (Role Kept k)} (one : Paces false image timed k st a plan) :
    SwiftPaces image timed k st a plan := by
  cases k with
  | switch => exact one
  | host =>
    obtain ⟨own, b, mark, does, eq⟩ := one
    exact ⟨own, b, mark, .sender does, eq⟩

/-- **The arm of `HostPacingTimer` in a run with Swift**, which may also have RoCE, DCQCN, rate sources and
    stages. It admits neither HPCC nor spraying. -/
theorem swift_pacing_arm {image : SimulationImage (family (Role Kept))} {A Y : Type} {d : Driver A Rust Y}
    {net : RustTime.image.SimulationImage} {fits : SwitchArm.Facts → Prop}
    {fix : Fixed SwitchArm.Facts (Option Hops) (Option spray.DecodedPath)}
    {course : Course} {good : SwitchArm.Kept → Prop} {reached : Reached Kept}
    (owned : ExactStateOwnership image) (ids : UniqueNodeIds image)
    (oracle : DescriptorOracleWellFormed image) (distinct : ∀ p, (course p).Nodup)
    (listed : Listed image fix.identity)
    (nodes : net.nodes.val.length = image.nodes.length) (small : ∀ m ∈ image.nodes, m.id < image.nodes.length)
    (enters : Into.Enters d Into.swiftly)
    (start : SwiftLoaded image fix.loaded)
    (away : ∀ p, (image.packetIdentity p).kind = .rocePacingTimer → course p = [])
    (apart : OneSided net)
    (alone : ∀ {x s} {slot p q : Nat} {h : RustTime.image.HostState} {g g' : RustTime.image.FlowGeneratorState}, reached x s →
      (states x.hosts)[slot]? = some h → h.generators.val[p]? = some g → h.generators.val[q]? = some g' →
      g.flow = g'.flow → p = q)
    (steady : Tokens image net)
    (staffed : Staffed net)
    (ways : Ways image course net)
    (starts : ∀ {x s h} {m : NodeDescriptor} {p f}, reached x s → m ∈ image.nodes → m.kind = .host →
      (states x.hosts)[m.stateSlot]? = some h → fix.identity p = some f → Deferred f.kind →
      TcpTimeout.sends h f.flow = true → m.id ∈ course p)
    (filled : ∀ {x s}, reached x s → Filled sentBits image x)
    (lone : OneSender net) (timers : EmptyTimers net) (sized : ∀ t, Edges.Fits net t → fits t)
    (run : InRun d image (reads false net fits payloads) course fix .HostPacingTimer (Queues image (SwiftPaces image fix.timed)) reached)
    (buf : TimerBuffer d (view (hostStorage sentBits) image (SwitchArm.Inv sentBits image (hosts sentBits) good course payloads reached)))
    (held : buf.held = (hostStorage sentBits).timers)
    (rest' : buf.rest = Rest (hostStorage sentBits) image (SwitchArm.Inv sentBits image (hosts sentBits) good course payloads reached)) :
    Arm buf image (Queues image (SwiftPaces image fix.timed)) fix.marks .HostPacingTimer := by
  refine ⟨Queues.protocol ids oracle, ?_⟩
  -- The timers of the common dispatcher.
  have others : HandlesCase buf image (Queues image (SwiftPaces image fix.timed)) fix.marks .HostPacingTimer Into.Common := by
    refine HandlesAt.part (Arm.handles (pacing_arm owned ids oracle distinct listed nodes small (Into.common_routes enters Into.pacing) nofun
      (fun there => has_table (run.still there).form) (fun {x _ _ n a _ _} there _ due host ran ticks => ?_) alone steady staffed ways starts filled lone
      timers sized (run.only fun _ _ _ => Queues.widen Paces.swift) (buf.only _) held rest'))
        fun _ _ _ _ => Queues.widen Paces.swift
    obtain ⟨is, ran⟩ := Driver.only_ran ran
    obtain ⟨u, e, _, stored, eq, kind⟩ := start.token away run there ticks
    refine ⟨e, stored, ?_⟩
    rw [← eq] at kind
    have hostly : n.kind = .Host := hosted_by host.symm
    have free : Into.Unclocked e.descriptor.kind := by
      cases is with
      | switch here => rw [here] at hostly; cases hostly
      | timer _ carries =>
        obtain ⟨_, e', stored', free⟩ := carries
        obtain rfl := Option.some.inj (stored.symm.trans stored')
        exact free
      | source due' | done due' | arrival due' | timeout due' => rw [due] at due'; cases due'
    rcases kind with kind | kind | kind
    · rw [kind] at free; exact free.elim
    · rw [kind] at free; exact free.elim
    · exact kind
  -- The two timers of Swift.
  have clocked : HandlesCase buf image (Queues image (SwiftPaces image fix.timed)) fix.marks .HostPacingTimer fun x _ a => SwiftTimed x a := by
    intro x shown before n h a old children slot
    refine HandlesAt.part (on := fun x _ a => SwiftTimed x a) (Arm.handles (turn_arm (SPRAY := false) owned ids oracle distinct listed nodes lone starts
      (fun {x y s n a old out h} there called kindA real owner stateAt older _ _ unissued => ?_) filled sized
      (run.only fun _ _ _ call => call) (buf.only _) held rest')) fun _ _ _ _ call => call
    obtain ⟨⟨e, stored, clock⟩, called⟩ := called.whole
    have still := run.still there
    have low : a.target.val < x.image.nodes.val.length := by rw [still.image, nodes, ← owner]; exact small _ called.node
    have named : image.packetIdentity a.payload.val =
        ⟨a.payload.val, e.descriptor.flow.val, e.descriptor.size_bytes.val, kindOf e.descriptor.kind⟩ :=
      listed.packet (t := factsOf e.descriptor) (run.known there a.payload.val _ (by simp [reads, stored]))
    have hostly : n.kind = .Host := hosted_by (Prod.mk.inj called.role).1
    have ran : SwiftRuns x y n a e.descriptor (alloc.vec.Vec.new _) out := by
      cases kind : e.descriptor.kind <;> rw [kind] at clock <;> first
        | exact absurd trivial clock
        | exact .inl ⟨kind, Into.swift_pacing enters hostly kindA real.store stored kind called.ran⟩
        | exact .inr ⟨kind, Into.swift_drain enters hostly kindA real.store stored kind called.ran⟩
    obtain ⟨h', b, fit, turn, does, renewed⟩ := swift_turn real still (OneSender.single lone) apart owner low stateAt older stored named
      (alone there stateAt) unissued ran
    exact ⟨_, h', none, b, none, rfl, fit, turn.stays, ⟨none, b, none, does, rfl⟩, renewed⟩
  intro x shown before n h a old children slot
  refine HandlesCase.all (HandlesCase.or others clocked) fun {x before n a} sync pending mem role => ?_
  have there := sync.valid.2.2.2.2.2.2.2.2.2
  have real := sync.valid.2.2.1
  have kindA : a.kind = .PacingTimer := by
    have := (Prod.mk.inj role).2; cases k : a.kind <;> simp [k, kind] at this ⊢
  have ticks : (project fix.marks a).kind = .pacingTimer := congrArg EventProof.kind kindA
  obtain ⟨e, stored⟩ : ∃ e, packets x a.payload.val = some e := by
    rcases (run.begins there _ pending).timer ticks with token | later
    · obtain ⟨_, e, _, stored, _⟩ := start.token away run there token
      exact ⟨e, stored⟩
    · obtain ⟨u, now, _⟩ := run.carried there _ pending ⟨ticks, later⟩
      obtain ⟨e, stored, _⟩ := Option.bind_eq_some_iff.mp now
      exact ⟨e, stored⟩
  by_cases free : Into.Unclocked e.descriptor.kind
  · exact .inl (.timer kindA ⟨real.store, e, stored, free⟩)
  · exact .inr ⟨e, stored, free⟩

end DispatchProof.HostArm
