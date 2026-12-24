import Proof.Dispatch.OnSpec.StageSwift
import Proof.Dispatch.WholeRun

/-! # The hosts of a shipped run

`shipped_resting` and `swift_resting` are `resting` for the runs of the shipped driver, without and with Swift: its premises about the
tables follow from `Driven`. `shipped_stands` and `swift_stands` are the part of it that the rows of a host use: before each of its steps
the senders, the stages and the receivers of the host are in a state that their specifications allow, and a packet that arrives at its
source is not the one of a stage. `StageWitness` and
`StageSwiftWitness` have compiled images that meet the premises. -/

namespace DispatchProof.OnSpec

open Aeneas Aeneas.Std Result RustTime DaysExecutor DispatchSpec EventProof FelProof FelProof.Live
open Model Completion SwitchArm HostArm Assembly
open Start (Approved SwiftApproved Driven)

variable {HeapT M A Y : Type} [Ord M] {HPCC SPRAY : Bool} {c : Containers HeapT M A} {d : Driver A Rust Y} {sides : Start.Sides}
  {im : image.SimulationImage} {x final : Rust} {log : List (Visit HeapT M Rust)} {mode : scalar.ObservationMode} {q last : Queue HeapT M}
  {before after : MachineState Rows} {y : Y} {frames : List (Frame Rows)}

/-- **No state of a shipped run has a packet of a pair whose stage has not started**, in a queue or on a link. -/
theorem shipped_resting (p : Approved HPCC SPRAY im) (first : HostsStart im) (start : Start.Starts im mode x)
    {t : DispatchProof.Tables d (Start.first HPCC SPRAY c d sides im x log).setting.image}
    (init : InitialMachine (Start.first HPCC SPRAY c d sides im x log).setting.image before)
    (o : Driven (Start.first HPCC SPRAY c d sides im x log).setting t)
    (run : let r := (Start.first HPCC SPRAY c d sides im x log).setting
      Execution c d r.image (pinned (Dispatched (bodies r)) origin) r.shape q before x y last final log frames after) :
    ∀ f ∈ frames, ∃ s, Resting (Start.first HPCC SPRAY c d sides im x log).setting s ∧
      f.node ∈ (Start.first HPCC SPRAY c d sides im x log).setting.image.nodes ∧ f.parent ∈ s.pending ∧ f.input = s.localState f.node := by
  have inner := p.toScreened.decoding start o
  have machine := Start.Passed.machine (l := Start.first HPCC SPRAY c d sides im x log) (p.toScreened.passed start o) start inner
  exact resting (walks _) (r := (Start.first HPCC SPRAY c d sides im x log).setting) p.toPassed p.bound first rfl rfl rfl rfl rfl machine
    Start.Launch.listed (Start.Decoding.mapped (l := Start.first HPCC SPRAY c d sides im x log) inner p.toPassed.placed) start run init

/-- **Each step of a host starts from a valid state of its senders, stages and receivers.** -/
theorem shipped_stands (p : Approved HPCC SPRAY im) (first : HostsStart im) (start : Start.Starts im mode x)
    {t : DispatchProof.Tables d (Start.first HPCC SPRAY c d sides im x log).setting.image}
    (init : InitialMachine (Start.first HPCC SPRAY c d sides im x log).setting.image before)
    (o : Driven (Start.first HPCC SPRAY c d sides im x log).setting t)
    (run : let r := (Start.first HPCC SPRAY c d sides im x log).setting
      Execution c d r.image (pinned (Dispatched (bodies r)) origin) r.shape q before x y last final log frames after) :
    ∀ {id slot : Nat} {e : DaysExecutor.Event} {input : RoleState Rows .host} {res : TransitionResult Rows .host},
      (⟨⟨id, .host, slot⟩, e, input, res⟩ : Frame Rows) ∈ frames → HostStands im input.privateState.rest ∧
        (e.kind = .packetArrival → ¬OnTimer input.privateState.rest.state.generators.val input.privateState.rest.state.stages.val e.payload) := by
  intro id slot e input res mem
  obtain ⟨s, rests, member, live, eq⟩ := shipped_resting p first start init o run _ mem
  obtain ⟨_, _, sync, _, _⟩ := run.shown _ mem
  simp only at eq member
  obtain ⟨s₀, there⟩ := (occurs (r := (Start.first HPCC SPRAY c d sides im x log).setting) sync member).host
  obtain ⟨stands, _, _, numbers⟩ := rests.hosts member there
  obtain ⟨_, _, _, _, _, _, _, parent, _, called, _⟩ := run.loop.called _ mem
  exact eq ▸ ⟨stands, fun arrives => (numbers.comes _ live arrives (parent ▸ (owned called).symm)).2⟩

/-- **No state of a shipped run with Swift has a packet of a pair whose stage has not started**, in a queue or on a link. -/
theorem swift_resting (p : SwiftApproved im) (first : HostsStart im) (start : Start.Starts im mode x)
    {t : DispatchProof.Tables d (Start.first false false c d sides im x log).setting.image}
    (init : InitialMachine (Start.first false false c d sides im x log).setting.image before)
    (o : Driven (Start.first false false c d sides im x log).setting t)
    (run : let r := (Start.first false false c d sides im x log).setting
      Execution c d r.image (pinned (Dispatched (swiftBodies r)) origin) r.shape q before x y last final log frames after) :
    ∀ f ∈ frames, ∃ s, Resting (Start.first false false c d sides im x log).setting s ∧
      f.node ∈ (Start.first false false c d sides im x log).setting.image.nodes ∧ f.parent ∈ s.pending ∧ f.input = s.localState f.node := by
  have inner := p.toScreened.decoding start o
  have machine := Start.Passed.machine (l := Start.first false false c d sides im x log) (p.toScreened.passed start o) start inner
  exact resting (swift_walks _) (r := (Start.first false false c d sides im x log).setting) p.toPassed p.bound first rfl rfl rfl rfl rfl
    machine Start.Launch.listed (Start.Decoding.mapped (l := Start.first false false c d sides im x log) inner p.toPassed.placed) start run init

/-- **Each step of a host starts from a valid state of its senders, stages and receivers**, with Swift. -/
theorem swift_stands (p : SwiftApproved im) (first : HostsStart im) (start : Start.Starts im mode x)
    {t : DispatchProof.Tables d (Start.first false false c d sides im x log).setting.image}
    (init : InitialMachine (Start.first false false c d sides im x log).setting.image before)
    (o : Driven (Start.first false false c d sides im x log).setting t)
    (run : let r := (Start.first false false c d sides im x log).setting
      Execution c d r.image (pinned (Dispatched (swiftBodies r)) origin) r.shape q before x y last final log frames after) :
    ∀ {id slot : Nat} {e : DaysExecutor.Event} {input : RoleState Rows .host} {res : TransitionResult Rows .host},
      (⟨⟨id, .host, slot⟩, e, input, res⟩ : Frame Rows) ∈ frames → HostStands im input.privateState.rest ∧
        (e.kind = .packetArrival → ¬OnTimer input.privateState.rest.state.generators.val input.privateState.rest.state.stages.val e.payload) := by
  intro id slot e input res mem
  obtain ⟨s, rests, member, live, eq⟩ := swift_resting p first start init o run _ mem
  obtain ⟨_, _, sync, _, _⟩ := run.shown _ mem
  simp only at eq member
  obtain ⟨s₀, there⟩ := (occurs (r := (Start.first false false c d sides im x log).setting) sync member).host
  obtain ⟨stands, _, _, numbers⟩ := rests.hosts member there
  obtain ⟨_, _, _, _, _, _, _, parent, _, called, _⟩ := run.loop.called _ mem
  exact eq ▸ ⟨stands, fun arrives => (numbers.comes _ live arrives (parent ▸ (swift_owned called).symm)).2⟩

end DispatchProof.OnSpec
