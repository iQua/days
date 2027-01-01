import Proof.Dispatch.Initial
import Proof.Dispatch.Lawful
import Proof.Dispatch.Routed
import Proof.Dispatch.HostArm
import Proof.Dispatch.SwitchArm

/-! # The nine arms of one run

One run fixes the values that its arms need (`valuesOf`), and `Stage` is the one
fact about a state that all arms keep. `Proves` is what each arm supplies for that
run. `assembled` takes the nine arms and gives the whole run of the shipped driver,
with what F1 to F5 of `Lawful.lean` need.

[Open.lean](Open.lean) has the arms that are proved, and what is still missing.
-/

namespace DispatchProof.Assembly

open Aeneas Aeneas.Std Result RustTime DaysExecutor DispatchSpec EventProof FelProof FelProof.Live
open Model Completion SwitchArm HostArm

variable {HeapT M A Y : Type}

/-- The states of the model machine, read from the shipped state. -/
abbrev Rows : StateFamily := family (Role HostArm.Kept)

/-- The values that a run fixes. -/
abbrev Values := Fixed SwitchArm.Facts SideRecords (Option spray.DecodedPath)

/-- **One run of the driver**: what it starts from, and its log. `good` is what the
    arms assume of each switch queue. -/
structure Setting (HeapT M A Y : Type) where
  c : Containers HeapT M A
  d : Driver A Rust Y
  image : SimulationImage Rows
  net : RustTime.image.SimulationImage
  HPCC : Bool
  SPRAY : Bool
  /-- The image has a port that trims, marks at departure or carries SACK options. -/
  TRIM : Bool
  fits : SwitchArm.Facts → Prop
  good : SwitchArm.Kept → Prop
  course : Course
  x₀ : Rust
  events : List Raw
  log : List (Visit HeapT M Rust)

namespace Setting

variable (r : Setting HeapT M A Y)

abbrev facts : Reads Rows Rust SwitchArm.Facts SideRecords (Option spray.DecodedPath) :=
  reads r.SPRAY r.net r.fits payloads

noncomputable abbrev values : Values := valuesOf r.facts r.image r.x₀ r.events r.log

/-- The states between two calls of this run. -/
abbrev During : Reached HostArm.Kept := Stage r.c r.d r.image Into.emptied r.facts r.course r.x₀ r.events r.log

/-- The one invariant of all nine arms, for this run. -/
abbrev Keeps : Rust → MachineState Rows → Prop :=
  Inv r.values.sent r.image (hosts r.values.sent) r.good r.course payloads r.During

noncomputable abbrev shape : View Rows Rust := view (hostStorage r.values.sent) r.image r.Keeps

end Setting

variable {r : Setting HeapT M A Y}

/-- **What the driver and the image owe**, apart from the arms and the start.
    `Open` says which dispatcher the driver enters. -/
structure Machine (r : Setting HeapT M A Y) : Prop where
  enters : ∃ selected, Into.Enters r.d selected
  takes : Into.Takes r.d
  nodes : r.d.nodes.val.map descriptor = r.image.nodes
  stop : r.d.stop.val = r.image.stopTimeNs
  static : StaticImageWellFormed r.image
  oracle : DescriptorOracleWellFormed r.image
  /-- No packet visits an LP twice. -/
  distinct : ∀ p, (r.course p).Nodup
  /-- The marks of the events are those of the log. -/
  marks : r.c.marks = r.values.marks
  mode : r.facts.mode

namespace Machine

theorem ids (m : Machine r) : UniqueNodeIds r.image := m.static.1

theorem owned (m : Machine r) : ExactStateOwnership r.image := m.static.2.1

theorem reuse (m : Machine r) : Reuses r.d r.facts.timers Into.emptied := have ⟨_, enters⟩ := m.enters; Into.reuses enters m.takes

/-- Taking the timers out changes nothing that the invariant reads. -/
theorem keeps_emptied (m : Machine r) (y : Rust) (s : MachineState Rows) :
    r.Keeps (Into.emptied y) s ↔ r.Keeps y s := by
  have real : Real (hostStorage r.values.sent) (Into.emptied y) ↔ Real (hostStorage r.values.sent) y :=
    ⟨fun h => ⟨h.whole, h.single, h.store, h.counted, h.idle, h.leaves⟩,
      fun h => ⟨h.whole, h.single, h.store, h.counted, h.idle, h.leaves⟩⟩
  have still : Still r.net (Into.emptied y) ↔ Still r.net y := by
    constructor <;> rintro ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, sacks, h12, h13, h14, h15, h16, h17, h18, h19, h20, h21, h22, h23⟩ <;>
      exact ⟨h1, ⟨h2.table, h2.steered, h2.memory⟩, h3, h4, ⟨h5.at'⟩, ⟨h6.at'⟩, h7, h8, h9, h10, h11, sacks, ⟨h12.at'⟩, ⟨h13.at'⟩, ⟨h14.at'⟩, ⟨h15.at'⟩, h16, h17, h18, h19, h20, ⟨h21.at'⟩, ⟨h22.at'⟩, ⟨h23.at'⟩⟩
  have stage := Stage.clear_iff (c := r.c) (d := r.d) (image := r.image) (course := r.course) (x₀ := r.x₀)
    (events := r.events) (log := r.log) (x := y) (s := s) m.reuse (fun _ => rfl) (fun _ => Iff.rfl) rfl (fun _ => rfl) still
    (fun _ _ => rfl) (fun _ => rfl) (fun _ => Iff.rfl) (fun _ => Iff.rfl)
    ⟨fun h => ⟨h.own, h.one, h.stored⟩, fun h => ⟨h.own, h.one, h.stored⟩⟩ (fun _ => Iff.rfl)
  have copies : SavedCopies r.image (Into.emptied y) s ↔ SavedCopies r.image y s :=
    ⟨fun h => ⟨h.single, h.serving, h.origin, h.header⟩, fun h => ⟨h.single, h.serving, h.origin, h.header⟩⟩
  exact and_congr real (and_congr Iff.rfl (and_congr Iff.rfl (and_congr Iff.rfl (and_congr Iff.rfl
    (and_congr Iff.rfl (and_congr (and_congr Iff.rfl copies) stage))))))

/-- The timer buffer, the same for all arms. -/
noncomputable def buffer (m : Machine r) : TimerBuffer r.d r.shape :=
  Model.buffer r.d fun {y prev out z} run => by
    rw [m.takes] at run
    obtain ⟨rfl, handed⟩ := Into.take run
    exact ⟨handed, rfl, rfl, rfl, m.keeps_emptied y,
      fun _ => ⟨fun h => ⟨h.same, h.marks, h.serves⟩, fun h => ⟨h.same, h.marks, h.serves⟩⟩, fun _ _ _ told => told.after rfl rfl⟩

end Machine

/-- **What one arm supplies**: its body meets the protocol and the scheduling rules,
    and it handles its calls in every state of this run. An arm may use `InRun`, and
    has the common buffer. `choice` is the packet that a port serves next, the same
    function for all arms. -/
structure Proves (m : Machine r) (choice : Choice Rows) (arm : model.TransitionHandler) (body : Body Rows) :
    Prop where
  protocol : Protocol r.image body
  lawful : Lawful r.image choice body
  handles : InRun r.d r.image r.facts r.course r.values arm body r.During →
    HandlesAt m.buffer r.image body r.values.marks arm

/-- An arm that is stated with `Arm`. -/
theorem Proves.of_arm {m : Machine r} {choice : Choice Rows} {arm : model.TransitionHandler} {body : Body Rows}
    (protocol : Protocol r.image body) (lawful : Lawful r.image choice body)
    (arm' : InRun r.d r.image r.facts r.course r.values arm body r.During →
      Arm m.buffer r.image body r.values.marks arm) : Proves m choice arm body :=
  ⟨protocol, lawful, fun run => (arm' run).handles⟩

/-- An image for the common dispatcher has no Falcon endpoints sending
    packets, and no Falcon traffic at the cut. -/
structure OrdinaryImage (net : RustTime.image.SimulationImage) : Prop where
  senders : ∀ h ∈ net.host_states.val, ∀ g ∈ h.generators.val, ∀ handle, g.kind ≠ .Falcon handle
  initial : ∀ d ∈ net.initial_packets.val, falconPacket d.kind = false

/-- **A driver that runs the common handlers of this run**, with the timer buffer of the run. The
    driver of a run without Swift is one, and so is the driver of a run with Swift on the calls that
    Swift leaves alone. -/
structure Worker (r : Setting HeapT M A Y) where
  d : Driver A Rust Y
  routed : Into.Routed d r.HPCC r.SPRAY r.TRIM
  common : OrdinaryImage r.net ∨ ∀ {x n a old y out} {e : StoreSpec.Entry RustTime.image.PacketDescriptor},
    handler .HostRemoteArrival = ((descriptor n).kind, kind a.kind) →
    d.ops.dispatch_into x n .HostRemoteArrival a old = ok (.Ok (), y, out) → packets x a.payload.val = some e →
    falconPacket e.descriptor.kind = false ∨ kindOf e.descriptor.kind = .rocePacingTimer
  buffer : TimerBuffer d r.shape
  held : buffer.held = (hostStorage r.values.sent).timers
  rest : buffer.rest = Rest (hostStorage r.values.sent) r.image r.Keeps

/-- **What an arm of the common dispatcher supplies**, for each `Worker`. -/
structure Shares (r : Setting HeapT M A Y) (choice : Choice Rows) (arm : model.TransitionHandler) (body : Body Rows) :
    Prop where
  protocol : Protocol r.image body
  lawful : Lawful r.image choice body
  handles : ∀ w : Worker r, InRun w.d r.image r.facts r.course r.values arm body r.During →
    HandlesAt w.buffer r.image body r.values.marks arm

/-- An arm that is stated with `Arm`. -/
theorem Shares.of_arm {choice : Choice Rows} {arm : model.TransitionHandler} {body : Body Rows}
    (protocol : Protocol r.image body) (lawful : Lawful r.image choice body)
    (arm' : ∀ w : Worker r, InRun w.d r.image r.facts r.course r.values arm body r.During →
      Arm w.buffer r.image body r.values.marks arm) : Shares r choice arm body :=
  ⟨protocol, lawful, fun w run => (arm' w run).handles⟩

/-- **In a run without Swift** the driver itself is the worker. -/
theorem Shares.proves {m : Machine r} {choice : Choice Rows} {arm : model.TransitionHandler} {body : Body Rows}
    (one : Shares r choice arm body) (enters : Into.Enters r.d (Into.shipped r.HPCC r.SPRAY r.TRIM))
    (ordinary : OrdinaryImage r.net) : Proves m choice arm body :=
  ⟨one.protocol, one.lawful, one.handles ⟨r.d, fun without => without enters, .inl ordinary, m.buffer, rfl, rfl⟩⟩

/-- What holds at the start, and for the containers of the queue. -/
structure Whole (r : Setting HeapT M A Y) (q last : Queue HeapT M) (y : Y) (final : Rust)
    (s : MachineState Rows) : Prop where
  calls : Calls r.c r.d q r.x₀ y (alloc.vec.Vec.new Raw) (alloc.vec.Vec.new scalar.SupersededTimer) r.log last final
  memory : ∀ visit ∈ r.log, StorageOK r.c visit
  start : Represents r.c r.image q s
  sync : Synced r.image r.shape r.x₀ s

/-- Only a start puts data on a link. -/
theorem sent_ready {image : SimulationImage Rows} {choice : Choice Rows} {body : Body Rows} (lawful : Lawful image choice body)
    {h : model.TransitionHandler} {n : NodeDescriptor} {a : Raw} {mark : Bool} {input : RoleState Rows n.kind} {seq : U64}
    {rows : List Recorded} {req : Option scalar.SupersededTimer} {after : TransitionResult Rows n.kind}
    (does : body h n a mark input seq rows req after) :
    ∀ b ∈ after.children, b.kind = .remoteArrival → (image.packetIdentity b.payload).kind = .data →
      (wire a mark).kind = .txReady := by
  intro b mem arrives data
  have ready : a.kind = .TxReady := by
    by_contra other
    have none' := (lawful.starts does).quiet other
    simp only [carried, List.map_eq_nil_iff, List.filter_eq_nil_iff, decide_eq_true_eq] at none'
    exact none' b mem ⟨arrives, by rw [data]; rfl⟩
  simp only [wire, project, ready]; rfl

/-- **The run of the shipped driver, from its nine arms.** Each arm keeps the one
    invariant, so the union of their bodies does. -/
theorem assembled (m : Machine r) {choice : Choice Rows} {arms : model.TransitionHandler → Body Rows}
    (each : ∀ h, Proves m choice h (arms h)) {q last : Queue HeapT M} {y : Y} {final : Rust}
    {s : MachineState Rows} (w : Whole r q last y final s) :
    Lawful r.image choice (Dispatched arms) ∧
      ∃ frames after, Execution r.c r.d r.image (pinned (Dispatched arms) origin) r.shape q s r.x₀ y last final
        r.log frames after := by
  refine ⟨.dispatched fun h => (each h).lawful, ?_⟩
  have arm : ∀ h, Arm m.buffer r.image (arms h) r.c.marks h := fun h => by
    rw [m.marks]
    exact ⟨(each h).protocol, (each h).handles (Stage.inRun m.reuse m.nodes m.stop (each h).protocol m.owned
      m.distinct (sent_ready (each h).lawful) m.marks m.mode h)⟩
  have binding := Arms.binding_decoded m.buffer arm m.nodes m.stop m.static (valid_decoded m.ids)
  obtain ⟨frames, after, loop, same, related, sees, told, shown⟩ := assemble binding w.calls w.memory w.start w.sync
  obtain ⟨serial, pending⟩ := run binding.protocol.laws w.start loop
  exact ⟨frames, after, w.start, w.sync, binding.protocol, w.calls, w.calls.observed, same, loop, serial, pending, related, sees, told, shown⟩

/-- **The log of a run comes first.** It is the same for any marks, so `Machine.marks`
    can be met: the marks are read from this log. -/
theorem logged {c : Containers HeapT M A} {d : Driver A Rust Y} (empty : ∀ marks, Allocates c.store marks c.alloc c.env)
    {q last : Queue HeapT M} {x final : Rust} {y : Y} (ran : execute c d q x y = ok (.Ok (), last, final)) :
    ∃ log, ∀ marks, Calls (c.remark marks (empty marks)) d q x y (alloc.vec.Vec.new Raw)
      (alloc.vec.Vec.new scalar.SupersededTimer) log last final :=
  have ⟨log, calls⟩ := recover c d ran
  ⟨log, fun _ => calls.remark⟩

end DispatchProof.Assembly
