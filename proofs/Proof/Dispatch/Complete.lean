import Proof.Dispatch.StartArms
import Proof.Dispatch.StartStages
import Proof.Dispatch.StartLanes
import Proof.Dispatch.StartPorts

/-! # A run of the shipped Scalar engine without HPCC, spraying and Swift

`first_run` is the first theorem about a whole run. The validator accepted the image, `new`
returned the state `x`, and the driver returned from its loop. Then the run is an execution of
the model with the bodies of the nine arms, and these bodies are lawful, so F1 to F5
([Lawful.lean](Lawful.lean)) hold for it.

The premises are in four groups. `Approved` has the checks of the validator, `Driven` the
driver and its tables, `Owed` what the arms do not prove yet, and the rest is the contract of the event
queue and of the memory. -/

namespace DispatchProof.Start

open Aeneas Aeneas.Std Result RustTime DaysExecutor DispatchSpec EventProof FelProof FelProof.Live
open Model Completion SwitchArm Assembly
open HostArm (kindOf pathsOf)

variable {HeapT M A Y : Type} [Ord M]

/-- **The run of the first theorem**: both flags are off, a new packet meets the channel check of
    the validator, and each switch port keeps `Ported`. -/
noncomputable def first (c : Containers HeapT M A) (d : Driver A State Y) (sides : Sides) (im : Image) (x : State)
    (log : List (Visit HeapT M State)) : Launch HeapT M A Y where
  c := c
  d := d
  sides := sides
  HPCC := false
  SPRAY := false
  fits := Edges.Fits im
  good := SwitchReady.Ported (imageAt sides false (Edges.Fits im) im x log) im
  im := im
  x := x
  log := log

/-- **What the validator checked**, beside `Passed`. The last four fields are the limits of the
    first theorem: no Swift, no spraying, no HPCC token, and no stage with a TCP sender. -/
structure Approved (im : Image) : Prop extends Passed im fun _ => none where
  bound : Bound im
  paced : Paced im
  flowing : Flowing im
  swift : HostArm.Swiftless im
  unsprayed : im.spray = none
  ticks : ∀ d ∈ im.initial_packets.val, kindOf d.kind = .rocePacingTimer → d.kind = .RocePacingTimer
  tcpless : ∀ h ∈ im.host_states.val, ∀ {k : Nat} {g : image.FlowGeneratorState} {r t}, h.generators.val[k]? = some g →
    h.stages.val[k]? = some (some r) → g.kind ≠ .Tcp t

section

open HostArm

/-- **What the arms do not prove yet.** Each field is a premise of one arm in
    [Open.lean](Open.lean), and goes away with the proof that it names. -/
structure Owed (r : Setting HeapT M A Y) : Prop where
  /-- `Remote`: no host has a stage. This is a limit of the theorem: it holds for a run without
      collective stages, and for no other. -/
  unstaged : ∀ {x s}, r.During x s → ∀ h ∈ states x.hosts, ∀ o ∈ h.stages.val, o = none
  /-- `Remote`: Go-back-N feedback reaches a pair without a selective record. -/
  bare : ∀ {x s}, r.During x s → ∀ b ∈ s.pending, Arrives b → ∀ {e header nack}, packets x b.payload = some e →
    Says e.descriptor.kind header nack → ∀ n ∈ r.image.nodes, n.id = b.target →
      ∀ {h}, (states x.hosts)[n.stateSlot]? = some h → Bare h.roce_selective e.descriptor.flow
  /-- `Remote`: a new packet meets the channel check of the validator. -/
  sized : ∀ {x y s n a old out}, r.During x s →
    Call r.d r.image r.values.marks r.facts.timers x y s n .HostRemoteArrival a old out →
    ∀ p t, r.facts.identity y p = some t → ¬Below r.image r.facts.counter s p → r.fits t
  /-- `Clocking`: the same for the packets of a pacing timer. -/
  paced : ∀ {x y s n a old out}, r.During x s →
    Call r.d r.image r.values.marks r.facts.timers x y s n .HostPacingTimer a old out →
    ∀ p t, r.facts.identity y p = some t → ¬Below r.image r.facts.counter s p → r.fits t
  /-- `Clocking`: a new stage notice belongs to a stage of a collective. -/
  noticed : ∀ u, r.fits u → u.kind = .stageNotify → Noticed r.net u.flow

end

variable {c : Containers HeapT M A} {d : Driver A State Y} {sides : Sides} {im : Image} {x : State}
  {log : List (Visit HeapT M State)} {mode : scalar.ObservationMode}

/-- The validator's tables of links and channels, read as facts about the image of the run. -/
theorem Passed.facts {l : Launch HeapT M A Y} {t : Tables l.setting.d l.setting.image}
    (p : Passed l.im (pathsOf l.setting.values.chosen)) (start : Starts l.im mode l.x) (o : Driven l.setting t) :
    Facts l.setting.image t.links.val t.channels.channels.val t.channels.control t.channels.notify := by
  have formed := (p.formed start o).1.1
  have nodes := o.tabled.nodes
  have same := o.tabled.links
  obtain ⟨links, linked, ids, ends, table⟩ := t
  dsimp only at same ⊢
  subst same
  refine table.facts nodes formed linked fun k mem => ?_
  obtain ⟨j, low, rfl⟩ := List.getElem_of_mem mem
  exact links_loop_facts l.d.nodes _ _ 0#usize rfl ends j low (by simp)

/-- The checks of the validator, for the paths of a run without spraying. -/
theorem Approved.passed (p : Approved im) : Passed im (pathsOf (first c d sides im x log).setting.values.chosen) := by
  rw [show pathsOf (first c d sides im x log).setting.values.chosen = fun _ => none from
    funext (Launch.unsprayed (l := first c d sides im x log) rfl)]
  exact p.toPassed

/-- **The premises of the nine arms**, for the run of the first theorem. -/
theorem Approved.arms (p : Approved im)
    (start : Starts im mode x) {t : Tables d (first c d sides im x log).setting.image}
    (o : Driven (first c d sides im x log).setting t) {T : Type} {n : Wiring.Notebook T} {last : T}
    (ledger : Wiring.Used t.channels (n.limit last) (n.needed last)) (walks : Wiring.Walks n last im)
    (linking : Linking im t.channels.controls.owners) (channels : t.channels.channels = im.channels.deref)
    (staging : Staging im t.channels.notifies.marked) (owed : Owed (first c d sides im x log).setting) :
    Open (Passed.machine (l := first c d sides im x log) p.passed start o) t :=
  have plain : First (first c d sides im x log).setting := ⟨rfl, rfl, p.swift⟩
  have passed := p.passed (c := c) (d := d) (sides := sides) (x := x) (log := log)
  { declared := Launch.declared
    mapped := Driven.mapped (l := first c d sides im x log) o p.toPassed.placed
    covered := Launch.covered (l := first c d sides im x log) rfl rfl o.tabled ledger walks
    listed := Launch.listed
    accepted := Passed.accepted (l := first c d sides im x log) p.toPassed start p.toPassed.single
    tokens := fun q token => Launch.tokens (l := first c d sides im x log) start rfl p.ticks q token
    staffed := staging.staffed p.tcpless
    packetArrival := ⟨plain, p.toPassed.nonempty p.toPassed.single p.bound, fun _ fits => fits⟩
    remoteArrival := ⟨plain, runImage_armed, p.bound.controlled, owed.unstaged, Edges.bounded, owed.bare, owed.sized,
      fun _ fits => fits⟩
    switchReady := ⟨rfl, by change im.spray.isSome = false; rw [p.unsprayed]; rfl, rfl, frame_fits im⟩
    switchArrival := ⟨rfl, p.flowing.classed, Launch.rooted (l := first c d sides im x log) linking⟩
    timeout := ⟨plain, fun _ fits => fits⟩
    pacing := ⟨plain, Launch.ways (l := first c d sides im x log) passed o.tabled channels
      (Passed.formed (l := first c d sides im x log) passed start o).1.1
      (Passed.facts (l := first c d sides im x log) passed start o) staging start owed.noticed, owed.paced⟩ }

/-- **The run of the shipped driver**, for an accepted image without HPCC, spraying and Swift. -/
theorem first_run (p : Approved im)
    (start : Starts im mode x) {t : Tables d (first c d sides im x log).setting.image}
    (o : Driven (first c d sides im x log).setting t) {T : Type} {n : Wiring.Notebook T} {notes : T}
    (ledger : Wiring.Used t.channels (n.limit notes) (n.needed notes)) (walks : Wiring.Walks n notes im)
    (linking : Linking im t.channels.controls.owners) (channels : t.channels.channels = im.channels.deref)
    (staging : Staging im t.channels.notifies.marked) (owed : Owed (first c d sides im x log).setting)
    (fallback : (n : NodeDescriptor) → RoleState Assembly.Rows n.kind) {q last : Queue HeapT M} {y : Y} {final : State}
    (startup : Startup c (first c d sides im x log).setting.image q)
    (calls : Calls c d q x y (alloc.vec.Vec.new Raw) (alloc.vec.Vec.new scalar.SupersededTimer) log last final)
    (memory : ∀ visit ∈ log, StorageOK c visit) :
    let r := (first c d sides im x log).setting
    ∃ before, InitialMachine r.image before ∧ Lawful r.image r.port.choice (Dispatched (bodies r)) ∧
      ∃ frames after, Execution c d r.image (pinned (Dispatched (bodies r)) origin) r.shape q before x y last final log
        frames after := by
  intro r
  obtain ⟨init, whole⟩ := Passed.whole (l := first c d sides im x log) p.passed start o p.paced p.flowing
    (Passed.ported (l := first c d sides im x log) p.passed start o linking channels) fallback startup calls memory
  exact ⟨_, init, (p.arms start o ledger walks linking channels staging owed).assembled whole⟩

end DispatchProof.Start
