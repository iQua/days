import Proof.Dispatch.HighBytes
import Proof.Dispatch.StartArms
import Proof.Dispatch.StartStages
import Proof.Dispatch.StartLanes
import Proof.Dispatch.StartPorts
import Proof.Dispatch.StartRecords
import Proof.Dispatch.StartTuned

/-! # A run of the shipped Scalar engine without Swift

`first_run` is the first theorem about a whole run. The validator accepted the image, `new`
returned the state `x`, and the driver returned from its loop. Then the run is an execution of
the model with the bodies of the nine arms, and these bodies are lawful, so F1 to F5
([Lawful.lean](Lawful.lean)) hold for it. `HPCC` and `SPRAY` are the flags of the driver
(`image_has_hpcc`, and whether the image has a spray plan), and `TRIM` says whether a port trims, marks at
departure or carries SACK (`port_options`). `HPCC` and `SPRAY` may be on or off, but not both on:
the pacing timer and the HPCC arrivals do not cover a run with both.

The theorem does not say that a step is the one of its protocol's specification. It applies to
all transports except Swift, TCP with SACK included, collectives whose stages use any of them,
the five disciplines, PFC, credits, packet trimming and the mark at departure. It does not cover a driver that returns an error,
and termination. `first_swift_run` ([SwiftComplete.lean](SwiftComplete.lean)) is the same theorem
for a run with Swift.

The premises are in three groups. `Approved` has the checks of the validator, `Driven` and `ops` the
driver and its tables, and the rest is the contract of the event queue and of the memory. -/

namespace DispatchProof.Start

open Aeneas Aeneas.Std Result RustTime DaysExecutor DispatchSpec EventProof FelProof FelProof.Live
open Model Completion SwitchArm Assembly
open HostArm (kindOf pathsOf)

variable {HeapT M A Y : Type} [Ord M]

/-- **The run of the theorem**: a new packet meets the channel check of
    the validator, and each switch port keeps `Ported`. -/
noncomputable def first (HPCC SPRAY TRIM : Bool) (c : Containers HeapT M A) (d : Driver A State Y) (sides : Sides) (im : Image) (x : State)
    (log : List (Visit HeapT M State)) : Launch HeapT M A Y where
  c := c
  d := d
  sides := sides
  HPCC := HPCC
  SPRAY := SPRAY
  TRIM := TRIM
  fits := Edges.Fits im
  good := SwitchReady.Ported HPCC TRIM (imageAt sides SPRAY (Edges.Fits im) im x log) im
  im := im
  x := x
  log := log

/-- **What the validator checked**, beside `Passed`, which here is about the paths that the image stores,
    for a run with or without Swift. `separate` is about the pairs with selective records. A run with HPCC has
    no selective records (`apart`). The driver sprays exactly the images with a spray plan (`moded`). `alone` is a
    limit of the theorem: it leaves out HPCC with spraying. `flag` says that `HPCC` is the flag of the driver. -/
structure Screened (HPCC SPRAY : Bool) (im : Image) : Prop extends Passed im (imagePath im) where
  finite : im.stop_time_ns.val < U64.max
  bound : Bound im
  paced : Paced im
  ranked : Ranked im
  flag : scalar.image_has_hpcc im = ok HPCC
  separate : Edges.Separate im
  separatePackets : HostArm.SeparatePackets im
  apart : HPCC = true → im.host_states.val.any (·.roce_selective.isSome) = false
  moded : SPRAY = im.spray.isSome
  spraying : Sprayable im
  uncontrolled : Routing.Uncontrolled im
  tallied : Routing.adaptive im = true → Tallied im
  /-- A DRILL plan has the checked switch memory and no Falcon feedback. -/
  adaptive : ∀ plan, im.spray = some plan → plan.config.mode = .Adaptive →
    AdaptiveProof.Initial.Passed im plan ∧ OrdinaryImage im
  alone : HPCC = true → SPRAY = false

/-- **The checks for a run without Swift**: each timer token is one of RoCE, or of HPCC in a run with HPCC
    (`ticks`), or the packet of a departure event of BBR. This leaves out Swift, whose pairs have timer tokens of their own. -/
structure Approved (HPCC SPRAY : Bool) (im : Image) : Prop extends Screened HPCC SPRAY im where
  plainPackets : ∀ d ∈ im.initial_packets.val, SwitchArm.falconPacket d.kind = false
  ticks : ∀ d ∈ im.initial_packets.val, kindOf d.kind = .rocePacingTimer → HostArm.Token HPCC d.kind ∨ d.kind = .TcpPacingTimer

/-- **The validator checks the port options** for trimming, marking at departure and SACK on switches and hosts.
    The driver chooses `TRIM` from the image. `cutting` is about the packets that a port has cut before the start, and `pairs` and `given`
    say that each data packet of a RoCE pair is a whole attempt of its sender, so a switch need not keep its size. -/
structure Optioned (TRIM : Bool) (im : Image) : Prop where
  choosing : Choosing TRIM im
  cutting : Cutting im (imagePath im)
  /-- A run with trimming has a pair with selective recovery (`TrimRefusal::NoSelectivePair`). -/
  selecting : 0 < headerSize im → im.host_states.val.any (·.roce_selective.isSome) = true
  pairs : ∀ flow, ¬Edges.Cumulative im flow → ∃ s ∈ im.host_states.val, ∃ g ∈ s.generators.val, g.flow = flow ∧
    ∃ token mtu total, (HostArm.fixedOf g).2 = .roce token mtu total ∧ 0 < mtu.val ∧ mtu.val < 2 ^ 32
  given : ∀ q ∈ im.initial_packets.val, HostArm.forward q.kind = true → ∀ s ∈ im.host_states.val, ∀ g ∈ s.generators.val,
    g.flow = q.flow → ∀ n, ((factsOf q).original im).edge = some n → (HostArm.fixedOf g).2.Attempt ((factsOf q).original im).size.val n

/-- **An image without a spray plan** needs only what the theorem asked before it covered spraying. -/
theorem Approved.unsprayed {HPCC : Bool} {im : Image} (finite : im.stop_time_ns.val < U64.max) (passed : Passed im fun _ => none) (off : im.spray = none)
    (bound : Bound im) (paced : Paced im) (ranked : Ranked im) (flag : scalar.image_has_hpcc im = ok HPCC) (separate : Edges.Separate im)
    (apart : HPCC = true → im.host_states.val.any (·.roce_selective.isSome) = false)
    (plainPackets : ∀ d ∈ im.initial_packets.val, SwitchArm.falconPacket d.kind = false)
    (ticks : ∀ d ∈ im.initial_packets.val, kindOf d.kind = .rocePacingTimer → HostArm.Token HPCC d.kind ∨ d.kind = .TcpPacingTimer) : Approved HPCC false im :=
  { imagePath_off off ▸ passed with
    uncontrolled := by
      intro on
      obtain ⟨plan, has, _⟩ := Routing.adaptive_iff.mp on
      cases off.symm.trans has
    tallied := by
      intro on
      obtain ⟨_, has, _⟩ := Routing.adaptive_iff.mp on
      cases off.symm.trans has
    adaptive := fun _ has => nomatch off.symm.trans has
    separatePackets := by
      intro _ _ _ s host g gen _ h kind
      obtain ⟨d, given, _, _, pacing, falcon⟩ :=
        passed.tokens s host g gen h.pacing_timer_payload (by simp [tokenOf, kind])
      have tok := ticks d given pacing
      rw [falcon h kind] at tok
      rcases tok with (is | ⟨_, is⟩) | is <;> cases is
    finite, bound, paced, ranked, flag, separate, apart, plainPackets, ticks, moded := by simp [off], spraying := .off off, alone := fun _ => rfl }

variable {HPCC SPRAY TRIM : Bool} {c : Containers HeapT M A} {d : Driver A State Y} {sides : Sides} {im : Image} {x : State}
  {log : List (Visit HeapT M State)} {mode : scalar.ObservationMode}

/-- **Each packet has a flow and each flow has two valid classes**: `packets::check` and `flows::check` say so. -/
theorem Screened.flowing (p : Screened HPCC SPRAY im) : Flowing im where
  classed := p.routed.classed
  known := p.toPassed.known
  ranked := p.ranked

/-- **The link of each port starts at its LP, and a run without HPCC has no telemetry**: `ports::check` and
    `image_has_hpcc` say so. -/
theorem Screened.linking (p : Screened HPCC SPRAY im) {claimed : List (Nat × Nat × Nat)} (watching : Watching im claimed) :
    Linking HPCC im claimed :=
  { watching with plain := flag_telemetric p.flag, homed := p.homed.homed }

/-- The validator's tables of links and channels, read as facts about the image of the run. -/
theorem Passed.facts {l : Launch HeapT M A Y} {t : Tables l.setting.d l.setting.image}
    (p : Passed l.im (pathsOf l.setting.values.chosen)) (start : Starts l.im mode l.x) (o : Decoding l.setting t)
    (whole : ∀ t : SwitchArm.Facts, l.fits t → t.kind ≠ .roceTrimmed) :
    Facts l.setting.image t.links.val t.channels.channels.val t.channels.control t.channels.notify := by
  have formed := (p.formed start o whole).1.1
  have nodes := o.tabled.nodes
  have same := o.tabled.links
  obtain ⟨links, linked, ids, ends, table⟩ := t
  dsimp only at same ⊢
  subst same
  refine table.facts nodes formed linked fun k mem => ?_
  obtain ⟨j, low, rfl⟩ := List.getElem_of_mem mem
  exact links_loop_facts l.d.nodes _ _ 0#usize rfl ends j low (by simp)

/-- **The checks of the validator, for the paths of the run.** -/
theorem Screened.passed (p : Screened HPCC SPRAY im) (start : Starts im mode x)
    {t : Tables d (first HPCC SPRAY TRIM c d sides im x log).setting.image} (o : Driven (first HPCC SPRAY TRIM c d sides im x log).setting t) :
    Passed im (pathsOf (first HPCC SPRAY TRIM c d sides im x log).setting.values.chosen) :=
  Passed.along (l := first HPCC SPRAY TRIM c d sides im x log) p.moded p.spraying p.toPassed start o.tabled o.nodes

theorem Screened.decoding (p : Screened HPCC SPRAY im) (start : Starts im mode x)
    {t : Tables d (first HPCC SPRAY TRIM c d sides im x log).setting.image} (o : Driven (first HPCC SPRAY TRIM c d sides im x log).setting t) :
    Decoding (first HPCC SPRAY TRIM c d sides im x log).setting t :=
  Launch.decoding (l := first HPCC SPRAY TRIM c d sides im x log) p.moded p.spraying p.toPassed start o

omit [Ord M] in
/-- No packet that a handler makes is a cut one. -/
theorem first_whole : ∀ t : SwitchArm.Facts, (first HPCC SPRAY TRIM c d sides im x log).fits t → t.kind ≠ .roceTrimmed :=
  fun _ fits => fits.original

omit [Ord M] in
theorem Screened.once (p : Screened HPCC SPRAY im) : Edges.Single im := HostArm.OneSender.single p.toPassed.single

/-- The paths that the hosts choose go over switches. -/
theorem Screened.steers (p : Screened HPCC SPRAY im) : HostArm.ChosenRelayed (first HPCC SPRAY TRIM c d sides im x log).setting.image im
    (pathsOf (first HPCC SPRAY TRIM c d sides im x log).setting.values.chosen) :=
  Launch.steers (l := first HPCC SPRAY TRIM c d sides im x log) p.spraying p.toPassed.placing

/-- **The packets that are cut before the start are the stored headers.** -/
theorem Screened.loaded (p : Screened HPCC SPRAY im) (options : Optioned TRIM im) (start : Starts im mode x)
    {t : Tables d (first HPCC SPRAY TRIM c d sides im x log).setting.image} (o : Driven (first HPCC SPRAY TRIM c d sides im x log).setting t) (q : Nat) :
    (first HPCC SPRAY TRIM c d sides im x log).setting.image.cut q = some .imported ↔ IsHeader x q :=
  (p.passed start o).loaded_run start o.nodes o.valid.some o.tabled (p.decoding start o).decoded first_whole rfl
    (options.cutting.along (l := first HPCC SPRAY TRIM c d sides im x log) p.moded p.spraying p.toPassed start
      first_whole (Wiring.wired o.tabled (p.decoding start o).decoded).distinct) p.steers q

/-- **The premises that the arms share**, with and without Swift. -/
theorem Screened.shared (p : Screened HPCC SPRAY im)
    (start : Starts im mode x) {t : Tables d (first HPCC SPRAY TRIM c d sides im x log).setting.image}
    (o : Driven (first HPCC SPRAY TRIM c d sides im x log).setting t) {T : Type} {n : Wiring.Notebook T} {last : T}
    (ledger : Wiring.Used t.channels (n.limit last) (n.needed last)) (walks : Wiring.Walks n last im)
    (options : Optioned TRIM im) (short : 0 < headerSize im → Wiring.Shortened n last im (headerSize im))
    (linking : Linking HPCC im t.channels.controls.owners) (channels : t.channels.channels = im.channels.deref)
    (staging : Staging im t.channels.notifies.marked) (m : Machine (first HPCC SPRAY TRIM c d sides im x log).setting) : Shared m t :=
  have passed := p.passed start o
  have inner := p.decoding start o
  have sprayer : Sprayer SPRAY im := ⟨fun on => p.moded ▸ on, fun _ plan is => (p.spraying.woven plan is).charted⟩
  have woven := fun (on : SPRAY = true) => Option.isSome_iff_exists.mp (show im.spray.isSome = true from p.moded ▸ on)
  { ordinaryPorts := fun on => Routing.adaptive_off fun plan has _ => by
      have off : im.spray.isSome = false := p.moded.symm.trans (p.alone on)
      change im.spray = some plan at has
      rw [has] at off
      cases off
    declared := Launch.declared
    mapped := Decoding.mapped (l := first HPCC SPRAY TRIM c d sides im x log) inner p.toPassed.placed
    first := fun declared host next => by
      have mapped := Decoding.mapped (l := first HPCC SPRAY TRIM c d sides im x log) inner p.toPassed.placed
      rw [mapped.course] at next ⊢
      exact (p.toPassed.routed.relayed p.toPassed.nodeIds rfl).first p.steers declared host next
    covered := Launch.covered (l := first HPCC SPRAY TRIM c d sides im x log) p.moded p.spraying p.toPassed start rfl o.tabled ledger walks short m.ids options.cutting p.once
      (p.loaded options start o)
    listed := Launch.listed
    accepted := Passed.accepted (l := first HPCC SPRAY TRIM c d sides im x log) p.toPassed start first_whole p.toPassed.single
    staffed := staging.staffed
    packetArrival := ⟨sprayer, p.toPassed.nonempty p.toPassed.single p.bound options.cutting, fun _ fits => fits⟩
    remoteArrival := ⟨options.choosing.hosts, p.finite, p.alone, fun _ => p.spraying.selecting, sprayer, runImage_armed,
      HostArm.timer_owners runImage_ticks p.once p.separatePackets, p.bound.controlled, p.bound.aims rfl,
      p.bound.segments_positive (p.toPassed.nonempty p.toPassed.single p.bound options.cutting), p.bound.positive, fun trims => options.selecting (Nat.pos_of_ne_zero fun none' => trims (if_pos none')), p.toPassed.pinned (l := first HPCC SPRAY TRIM c d sides im x log), p.separate, staging.timers,
      fun _ => Iff.rfl⟩
    switchReady := ⟨p.uncontrolled, p.alone, p.moded.symm, rfl, options.choosing.tuned p.toPassed.ids p.homed, frame_fits im⟩
    switchArrival := ⟨p.flowing.classed, Launch.rooted (l := first HPCC SPRAY TRIM c d sides im x log) linking,
      Edges.attempts p.once options.pairs options.given,
      ⟨p.toPassed.placing, p.toPassed.exact.2,
        Launch.joining (l := first HPCC SPRAY TRIM c d sides im x log) o.tabled o.nodes,
        fun plan has mode => ⟨(p.adaptive _ has mode).1, p.spraying.woven _ has,
          fun _ known kind => (p.adaptive _ has mode).2.ordinary known (.inr kind)⟩⟩⟩
    timeout := ⟨p.apart, sprayer, fun _ fits => fits⟩
    pacing := ⟨sprayer, Launch.ways (l := first HPCC SPRAY TRIM c d sides im x log) passed o.tabled channels
      (Passed.formed (l := first HPCC SPRAY TRIM c d sides im x log) passed start inner first_whole).1.1
      (Passed.facts (l := first HPCC SPRAY TRIM c d sides im x log) passed start inner first_whole) staging start (fun _ fits => fits.noticed), staging.timers,
      Launch.departing (l := first HPCC SPRAY TRIM c d sides im x log) p.toPassed start, fun _ fits => fits⟩ }

/-- **The premises of the nine arms**, for the run of the theorem. -/
theorem Approved.arms (p : Approved HPCC SPRAY im)
    (start : Starts im mode x) {t : Tables d (first HPCC SPRAY TRIM c d sides im x log).setting.image}
    (o : Driven (first HPCC SPRAY TRIM c d sides im x log).setting t)
    (ops : d.ops = scalar.ScalarRun.Insts.Days_executorScalarScalarDispatch HPCC SPRAY false TRIM)
    {T : Type} {n : Wiring.Notebook T} {last : T}
    (ledger : Wiring.Used t.channels (n.limit last) (n.needed last)) (walks : Wiring.Walks n last im)
    (options : Optioned TRIM im) (short : 0 < headerSize im → Wiring.Shortened n last im (headerSize im))
    (linking : Linking HPCC im t.channels.controls.owners) (channels : t.channels.channels = im.channels.deref)
    (staging : Staging im t.channels.notifies.marked) (m : Machine (first HPCC SPRAY TRIM c d sides im x log).setting) : Open m t :=
  { p.toScreened.shared start o ledger walks options short linking channels staging m with
    enters := Into.enters ops
    tokens := Launch.loaded (l := first HPCC SPRAY TRIM c d sides im x log) start rfl p.ticks p.plainPackets p.tokens }

/-- **The run of the shipped driver**, for an accepted image without Swift.

It is about the events, the state (hosts, switches, queues, packets) and the records: when the loop
returns, the engine has recorded what the model has (`Ledger.Sees`). These are the summary
counters in every mode and, in Full observation, the recorded packets, the departures and the arrivals.
The step from the final state to the `RunResult` is not part of the theorem, and the
model has no rows of the schedulers, the ECN queues and the transports ([ASSUMPTIONS.md](ASSUMPTIONS.md)). -/
theorem first_run (p : Approved HPCC SPRAY im)
    (start : Starts im mode x) {t : Tables d (first HPCC SPRAY TRIM c d sides im x log).setting.image}
    (o : Driven (first HPCC SPRAY TRIM c d sides im x log).setting t)
    (ops : d.ops = scalar.ScalarRun.Insts.Days_executorScalarScalarDispatch HPCC SPRAY false TRIM) {T : Type} {n : Wiring.Notebook T} {notes : T}
    (ledger : Wiring.Used t.channels (n.limit notes) (n.needed notes)) (walks : Wiring.Walks n notes im)
    (options : Optioned TRIM im) (short : 0 < headerSize im → Wiring.Shortened n notes im (headerSize im))
    (watching : Watching im t.channels.controls.owners) (channels : t.channels.channels = im.channels.deref)
    (staging : Staging im t.channels.notifies.marked)
    (fallback : (n : NodeDescriptor) → RoleState Assembly.Rows n.kind) {q last : Queue HeapT M} {y : Y} {final : State}
    (startup : Startup c (first HPCC SPRAY TRIM c d sides im x log).setting.image q)
    (calls : Calls c d q x y (alloc.vec.Vec.new Raw) (alloc.vec.Vec.new scalar.SupersededTimer) log last final)
    (memory : ∀ visit ∈ log, StorageOK c visit) :
    let r := (first HPCC SPRAY TRIM c d sides im x log).setting
    ∃ before, InitialMachine r.image before ∧ Lawful r.image (HostArm.wakeChoice r.port) (Dispatched (bodies r)) ∧
      ∃ frames after, Execution c d r.image (pinned (Dispatched (bodies r)) origin) r.shape q before x y last final log
        frames after ∧
      Ledger.Sees HostArm.kindOf (Completion.ledger final) (observe after) := by
  intro r
  have linking := p.toScreened.linking watching
  have passed := p.passed start o
  have inner := p.decoding start o
  have machine := Passed.machine (l := first HPCC SPRAY TRIM c d sides im x log) passed start inner first_whole
  obtain ⟨init, whole⟩ := Passed.whole (l := first HPCC SPRAY TRIM c d sides im x log) passed start inner first_whole
    (options.cutting.along (l := first HPCC SPRAY TRIM c d sides im x log) p.moded p.spraying p.toPassed start
      first_whole (Wiring.wired o.tabled (p.decoding start o).decoded).distinct) p.once p.toScreened.steers options.choosing.mix p.paced p.flowing
    (Passed.ported (l := first HPCC SPRAY TRIM c d sides im x log) passed start inner first_whole options.choosing linking channels) fallback startup calls memory
  obtain ⟨lawful, frames, after, run⟩ := (p.arms start o ops ledger walks options short linking channels staging machine).assembled whole
  exact ⟨_, init, lawful, frames, after, run, Passed.recorded (l := first HPCC SPRAY TRIM c d sides im x log) p.toPassed start first_whole init run⟩

end DispatchProof.Start
