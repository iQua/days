import Proof.Dispatch.Initial
import Proof.Dispatch.Lawful
import Proof.Dispatch.Into
import Proof.Dispatch.HostArm
import Proof.Dispatch.HostComplete
import Proof.Dispatch.SwitchArm
import Proof.Dispatch.Wired

/-! # The nine arms of one run

One run fixes the values that its arms need (`valuesOf`), and `Stage` is the one
fact about a state that all arms keep. `Proves` is what each arm supplies for that
run. `assembled` takes the nine arms and gives the whole run of the shipped driver,
with what F1 to F5 of `Lawful.lean` need.

`bodies` lists the arms that this file already has. `rest` is the body of each other
arm. `Open` has one field for each arm that is still a premise. So the fields of
`Open`, `Machine` and `Whole` are together everything that the final theorem needs.
-/

namespace DispatchProof.Assembly

open Aeneas Aeneas.Std Result RustTime DaysExecutor DispatchSpec EventProof FelProof FelProof.Live
open Model Completion SwitchArm HostArm

variable {HeapT M A Y : Type}

/-- The states of the model machine, read from the shipped state. -/
abbrev Rows : StateFamily := family (Role HostArm.Kept)

/-- The values that a run fixes. -/
abbrev Values := Fixed SwitchArm.Facts (Option Hops) (Option spray.DecodedPath)

/-- **One run of the driver**: what it starts from, and its log. `good` is what the
    arms assume of each switch queue. -/
structure Setting (HeapT M A Y : Type) where
  c : Containers HeapT M A
  d : Driver A Rust Y
  image : SimulationImage Rows
  net : RustTime.image.SimulationImage
  HPCC : Bool
  SPRAY : Bool
  fits : SwitchArm.Facts → Prop
  good : SwitchArm.Kept → Prop
  course : Course
  x₀ : Rust
  events : List Raw
  log : List (Visit HeapT M Rust)

namespace Setting

variable (r : Setting HeapT M A Y)

abbrev facts : Reads Rows Rust SwitchArm.Facts (Option Hops) (Option spray.DecodedPath) :=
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
    `selected` is the shipped `dispatch_selected`. -/
structure Machine (r : Setting HeapT M A Y) (selected : Into.Selected) : Prop where
  enters : Into.Enters r.d selected
  takes : Into.Takes r.d
  nodes : r.d.nodes.val.map descriptor = r.image.nodes
  stop : r.d.stop.val = r.image.stopTimeNs
  static : StaticImageWellFormed r.image
  oracle : DescriptorOracleWellFormed r.image
  /-- No packet visits an LP twice. -/
  distinct : ∀ p, (r.course p).Nodup
  /-- The marks of the events are those of the log. -/
  marks : r.c.marks = r.values.marks

variable {selected : Into.Selected}

namespace Machine

theorem ids (m : Machine r selected) : UniqueNodeIds r.image := m.static.1

theorem owned (m : Machine r selected) : ExactStateOwnership r.image := m.static.2.1

theorem reuse (m : Machine r selected) : Reuses r.d r.facts.timers Into.emptied := Into.reuses m.enters m.takes

/-- Taking the timers out changes nothing that the invariant reads. -/
theorem keeps_emptied (m : Machine r selected) (y : Rust) (s : MachineState Rows) :
    r.Keeps (Into.emptied y) s ↔ r.Keeps y s := by
  have real : Real (hostStorage r.values.sent) (Into.emptied y) ↔ Real (hostStorage r.values.sent) y :=
    ⟨fun h => ⟨h.whole, h.single, h.store, h.counted, h.idle⟩,
      fun h => ⟨h.whole, h.single, h.store, h.counted, h.idle⟩⟩
  have still : Still r.net (Into.emptied y) ↔ Still r.net y := by
    constructor <;> rintro ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩ <;>
      exact ⟨h1, h2, h3, ⟨h4.at'⟩, ⟨h5.at'⟩, h6, h7, h8, ⟨h9.at'⟩, h10, h11, h12⟩
  have stage := Stage.clear_iff (c := r.c) (d := r.d) (image := r.image) (course := r.course) (x₀ := r.x₀)
    (events := r.events) (log := r.log) (x := y) (s := s) m.reuse (fun _ => rfl) (fun _ => rfl) still
    (fun _ _ => rfl) (fun _ => rfl)
  exact and_congr real (and_congr Iff.rfl (and_congr Iff.rfl (and_congr Iff.rfl (and_congr Iff.rfl
    (and_congr Iff.rfl (and_congr Iff.rfl stage))))))

/-- The timer buffer, the same for all arms. -/
noncomputable def buffer (m : Machine r selected) : TimerBuffer r.d r.shape :=
  Model.buffer r.d fun {y prev out z} run => by
    rw [m.takes] at run
    obtain ⟨rfl, handed⟩ := Into.take run
    exact ⟨handed, rfl, rfl, rfl, m.keeps_emptied y⟩

end Machine

/-- **What one arm supplies**: its body meets the protocol and the scheduling rules,
    and it handles its calls in every state of this run. An arm may use `InRun`, and
    has the common buffer. `choice` is the packet that a port serves next, the same
    function for all arms. -/
structure Proves (m : Machine r selected) (choice : Choice Rows) (arm : model.TransitionHandler) (body : Body Rows) :
    Prop where
  protocol : Protocol r.image body
  lawful : Lawful r.image choice body
  handles : InRun r.d r.image r.facts r.course r.values arm body r.During →
    HandlesAt m.buffer r.image body r.values.marks arm

/-- An arm that is stated with `Arm`. -/
theorem Proves.of_arm {m : Machine r selected} {choice : Choice Rows} {arm : model.TransitionHandler} {body : Body Rows}
    (protocol : Protocol r.image body) (lawful : Lawful r.image choice body)
    (arm' : InRun r.d r.image r.facts r.course r.values arm body r.During →
      Arm m.buffer r.image body r.values.marks arm) : Proves m choice arm body :=
  ⟨protocol, lawful, fun run => (arm' run).handles⟩

/-- What holds at the start, and for the containers of the queue. -/
structure Whole (r : Setting HeapT M A Y) (q last : Queue HeapT M) (y : Y) (final : Rust)
    (s : MachineState Rows) : Prop where
  calls : Calls r.c r.d q r.x₀ y (alloc.vec.Vec.new Raw) (alloc.vec.Vec.new scalar.SupersededTimer) r.log last final
  memory : ∀ visit ∈ r.log, StorageOK r.c visit
  start : Represents r.c r.image q s
  sync : Synced r.image r.shape r.x₀ s

/-- **The run of the shipped driver, from its nine arms.** Each arm keeps the one
    invariant, so the union of their bodies does. -/
theorem assembled (m : Machine r selected) {choice : Choice Rows} {arms : model.TransitionHandler → Body Rows}
    (each : ∀ h, Proves m choice h (arms h)) {q last : Queue HeapT M} {y : Y} {final : Rust}
    {s : MachineState Rows} (w : Whole r q last y final s) :
    Lawful r.image choice (Dispatched arms) ∧
      ∃ frames after, Execution r.c r.d r.image (pinned (Dispatched arms) origin) r.shape q s r.x₀ y last final
        r.log frames after := by
  refine ⟨.dispatched fun h => (each h).lawful, ?_⟩
  have arm : ∀ h, Arm m.buffer r.image (arms h) r.c.marks h := fun h => by
    rw [m.marks]
    exact ⟨(each h).protocol, (each h).handles (Stage.inRun m.reuse m.nodes m.stop (each h).protocol m.owned
      m.distinct m.marks h)⟩
  have binding := Arms.binding_decoded m.buffer arm m.nodes m.stop m.static (valid_decoded m.ids)
  obtain ⟨frames, after, loop, same, related⟩ := assemble binding w.calls w.memory w.start w.sync
  obtain ⟨serial, pending⟩ := run binding.protocol.laws w.start loop
  exact ⟨frames, after, w.start, binding.protocol, w.calls, w.calls.observed, same, loop, serial, pending, related⟩

/-- **The log of a run comes first.** It is the same for any marks, so `Machine.marks`
    can be met: the marks are read from this log. -/
theorem logged {c : Containers HeapT M A} {d : Driver A Rust Y} (empty : ∀ marks, Allocates c.store marks c.alloc c.env)
    {q last : Queue HeapT M} {x final : Rust} {y : Y} (ran : execute c d q x y = ok (.Ok (), last, final)) :
    ∃ log, ∀ marks, Calls (c.remark marks (empty marks)) d q x y (alloc.vec.Vec.new Raw)
      (alloc.vec.Vec.new scalar.SupersededTimer) log last final :=
  have ⟨log, calls⟩ := recover c d ran
  ⟨log, fun _ => calls.remark⟩

/-! ## The arms that are proved here -/

/-- Two ports that pick alike have one `choice`. So the host port with the switch port
    as its other part, and the reverse, may each state one arm. -/
theorem choice_same {p q : Port (Role HostArm.Kept)} (same : ∀ k, p.pick k = q.pick k) : p.choice = q.choice := by
  funext n a input
  simp only [Port.choice, same]

/-- What `host_tx_ready` and the two completions are in this run. `rest` is the body
    of each arm that this file does not have. -/
noncomputable def bodies (r : Setting HeapT M A Y) (other : Port (Role HostArm.Kept))
    (rest : model.TransitionHandler → Body Rows) :
    model.TransitionHandler → Body Rows
  | .HostTxReady => Serves r.image (portOf r.HPCC r.values other)
  | .HostTxComplete | .SwitchTxComplete => Completes r.image (ports (finishing r.HPCC))
  | h => rest h

/-- **The wiring that a ready arm asks for**, from the accepted tables and routes
    (`Wiring.wired`) and the channels of the recorded packets (`Wiring.covered`). -/
theorem wired {image : SimulationImage Rows} {net : RustTime.image.SimulationImage} {via : Paths} {course : Course}
    {used : Nat → Prop} (nodes : ∀ n ∈ net.nodes.val, descriptor n ∈ image.nodes)
    (directed : ChannelsReferenceDirectedLinks image) (wiring : Wiring.Wired image net via course)
    (covered : Wiring.Covered image net via used) : HostArm.Wired image net via course used where
  nodes := nodes
  link := wiring.link
  onward {d egress l t} agrees path here lane := by
    have tells : Wiring.Tells image d := ⟨agrees.size, agrees.flow, agrees.data⟩
    obtain ⟨peer, next⟩ := wiring.onward tells path
    obtain ⟨c, declared, service, link', source, target, delay⟩ := covered here tells path lane
    obtain ⟨_, _, _, _, event⟩ := directed c declared
    exact ⟨peer, next, c, declared, event, service, link', source, target, delay⟩

/-- **What the final theorem still needs of the arms.** `ready`, `done` and `served`
    say which shipped function an arm calls. `declared`, `wiring` and `covered` are the
    accepted image's nodes, routes and channels, and `listed` joins the model's image with
    the packets of the run. `remains` says that a completion keeps `good`. Then there is
    one field for each open arm. `other` is the switch part of the port. -/
structure Open (m : Machine r selected) (other : Port (Role HostArm.Kept)) (rest : model.TransitionHandler → Body Rows) : Prop where
  ready : Routes r.d .HostTxReady (HostArm.step r.HPCC r.SPRAY)
  done : Routes r.d .HostTxComplete (scalar.host.TransitionState.host_tx_complete r.HPCC r.SPRAY)
  served : Routes r.d .SwitchTxComplete (scalar.switch.TransitionState.switch_tx_complete r.SPRAY)
  declared : ∀ n ∈ r.net.nodes.val, descriptor n ∈ r.image.nodes
  wiring : Wiring.Wired r.image r.net (pathsOf r.values.chosen) r.course
  covered : Wiring.Covered r.image r.net (pathsOf r.values.chosen) (HostArm.Known r.values.identity)
  listed : Listed r.image r.values.identity
  remains : ∀ {kept seen parent}, r.good kept → r.good (stepped kept seen parent)
  packetArrival : Proves m (portOf r.HPCC r.values other).choice .HostPacketArrival (rest .HostPacketArrival)
  remoteArrival : Proves m (portOf r.HPCC r.values other).choice .HostRemoteArrival (rest .HostRemoteArrival)
  switchReady : Proves m (portOf r.HPCC r.values other).choice .SwitchTxReady (rest .SwitchTxReady)
  switchArrival : Proves m (portOf r.HPCC r.values other).choice .SwitchRemoteArrival (rest .SwitchRemoteArrival)
  timeout : Proves m (portOf r.HPCC r.values other).choice .HostRetransmissionTimeout (rest .HostRetransmissionTimeout)
  pacing : Proves m (portOf r.HPCC r.values other).choice .HostPacingTimer (rest .HostPacingTimer)

theorem Open.proves {m : Machine r selected} {other : Port (Role HostArm.Kept)} {rest : model.TransitionHandler → Body Rows}
    (o : Open m other rest) (s : MachineState Rows) :
    ∀ h, Proves m (portOf r.HPCC r.values other).choice h (bodies r other rest h)
  | .HostTxReady => ⟨Serves.protocol m.ids m.oracle, Serves.lawful s, fun run =>
      HostArm.ready_handles m.owned m.ids m.distinct o.ready
        (wired o.declared m.static.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 o.wiring o.covered) o.listed run m.buffer rfl rfl⟩
  | .HostTxComplete => .of_arm (Completes.protocol m.ids m.oracle) (Completes.lawful m.oracle s) fun run =>
      finishing_arm m.owned m.ids m.oracle m.distinct o.done run m.buffer rfl rfl
  | .SwitchTxComplete => .of_arm (Completes.protocol m.ids m.oracle) (Completes.lawful m.oracle s) fun run =>
      ports_arm (finishing r.HPCC) hosts_agree m.owned m.ids m.oracle m.distinct o.remains o.served run m.buffer rfl rfl
  | .HostPacketArrival => o.packetArrival
  | .HostRemoteArrival => o.remoteArrival
  | .SwitchTxReady => o.switchReady
  | .SwitchRemoteArrival => o.switchArrival
  | .HostRetransmissionTimeout => o.timeout
  | .HostPacingTimer => o.pacing

/-- **The run of the shipped driver, from the open arms.** -/
theorem Open.assembled {m : Machine r selected} {other : Port (Role HostArm.Kept)}
    {rest : model.TransitionHandler → Body Rows} (o : Open m other rest) {q last : Queue HeapT M} {y : Y}
    {final : Rust} {s : MachineState Rows} (w : Whole r q last y final s) :
    Lawful r.image (portOf r.HPCC r.values other).choice (Dispatched (bodies r other rest)) ∧
      ∃ frames after, Execution r.c r.d r.image (pinned (Dispatched (bodies r other rest)) origin) r.shape q s
        r.x₀ y last final r.log frames after :=
  Assembly.assembled m (o.proves s) w

end DispatchProof.Assembly
