import Proof.Dispatch.ArrivalArm
import Proof.Dispatch.HostComplete
import Proof.Dispatch.Mapped
import Proof.Dispatch.RemoteOpen
import Proof.Dispatch.TimeoutOpen
import Proof.Dispatch.Wired

/-! # What the final theorem still needs

`bodies` lists the arms of one run that are proved. `rest` is the body of each other arm.
`Open` says what is missing: one field for each arm without a proof, and the premises
that a proved arm still has. The fields of `Open`, `Machine` and `Whole` are together
everything that the final theorem needs. HPCC and spraying stay parameters. An arm that
is proved only for one value says so in its own premise (`plain`). -/

namespace DispatchProof.Assembly

open Aeneas Aeneas.Std Result RustTime DaysExecutor DispatchSpec EventProof FelProof FelProof.Live
open Model Completion SwitchArm HostArm

variable {HeapT M A Y : Type} {r : Setting HeapT M A Y} {selected : Into.Selected}

/-- Two ports that pick alike have one `choice`. So the host port with the switch port
    as its other part, and the reverse, may each state one arm. -/
theorem choice_same {p q : Port (Role HostArm.Kept)} (same : ∀ k, p.pick k = q.pick k) : p.choice = q.choice := by
  funext n a input
  simp only [Port.choice, same]

/-- What an arriving packet brings: the content with which it was sent, without the CE bit. -/
noncomputable def Setting.brings (r : Setting HeapT M A Y) (a : Raw) : Seen :=
  (r.values.content a.payload.val a.target.val).map fun c => (c.1, unmarked c.2)

/-- The bodies of the arms that this file has. `rest` is the body of each other arm, and
    `kinds` the step of the packet kinds at a host that have no case yet. -/
noncomputable def bodies (r : Setting HeapT M A Y) (other : Port (Role HostArm.Kept))
    (kinds : Replies (Role HostArm.Kept)) (rest : model.TransitionHandler → Body Rows) :
    model.TransitionHandler → Body Rows
  | .HostTxReady => Serves r.image (portOf r.HPCC r.values other)
  | .HostTxComplete | .SwitchTxComplete => Completes r.image (ports (finishing r.HPCC))
  | .HostPacketArrival => Queues r.image (Injects r.brings r.values.marks r.values.carried)
  | .HostRetransmissionTimeout => Timeout r.image
  | .HostRemoteArrival => Answers r.image (r.replies kinds)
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
    obtain ⟨peer, next⟩ := wiring.onward tells path lane
    obtain ⟨c, declared, service, link', source, target, delay⟩ := covered here tells path lane
    obtain ⟨_, _, _, _, event⟩ := directed c declared
    exact ⟨peer, next, c, declared, event, service, link', source, target, delay⟩

/-- **What `host_packet_arrival` still needs.** `plain` says for which runs the arm is
    proved. -/
structure Arriving (r : Setting HeapT M A Y) : Prop where
  plain : First r
  calls : ∀ {x y n a old out}, r.d.ops.dispatch_into x n .HostPacketArrival a old = ok (.Ok (), y, out) →
    ∃ blank, blank.val = [] ∧
      scalar.host.TransitionState.host_packet_arrival false x n a blank = ok (.Ok (), y, out)
  /-- No data packet of a TCP flow is empty (`Edges.nonempty`). -/
  full : Edges.Nonempty r.net r.fits
  /-- The packet is data at the first LP of its course. A first TCP segment is within its flow. -/
  begins : ∀ {x s} {a : Raw} {e}, r.During x s → project r.values.marks a ∈ s.pending → a.kind = .PacketArrival →
    packets x a.payload.val = some e → kindOf e.descriptor.kind = .data ∧
      (r.course a.payload.val).head? = some a.target.val ∧
      ∀ header, e.descriptor.kind = .TcpData header → ∀ l ∈ senders x, ∀ g ∈ l, g.flow = e.descriptor.flow →
        ∀ t, g.kind = .Tcp t → header.sequence = t.next_sequence →
          t.next_sequence.val + e.descriptor.size_bytes.val ≤ t.total_bytes.val
  /-- A new packet has a size that the validator's channel check covers. -/
  sized : ∀ {x y s n a old out}, r.During x s →
    Call r.d r.image r.values.marks r.facts.timers x y s n .HostPacketArrival a old out →
    ∀ p t, r.facts.identity y p = some t → ¬Below r.image r.facts.counter s p → r.fits t

/-- A pending arrival of a packet at its source finds the packet as it was sent. -/
theorem Arriving.comes (o : Arriving r) {arm : model.TransitionHandler} {body : Body Rows}
    (run : InRun r.d r.image r.facts r.course r.values arm body r.During) {x : Rust} {s : MachineState Rows} {a : Raw}
    (there : r.During x s) (pending : project r.values.marks a ∈ s.pending) (kindA : a.kind = .PacketArrival) :
    ∃ e, Comes x r.brings r.values.marks r.course a e := by
  obtain ⟨c, now, fixed, bit⟩ := run.comes there _ pending (.inr (congrArg kind kindA))
  have now : SwitchArm.content x a.payload.val = some c := now
  obtain ⟨e, stored, is⟩ := Option.bind_eq_some_iff.mp now
  split at is
  · cases is
  · rename_i alive
    cases is
    obtain ⟨data, first, _⟩ := o.begins there pending kindA stored
    refine ⟨e, stored, ?_, by simpa using alive, data, bit.symm, first⟩
    change (r.values.content a.payload.val a.target.val).map _ = _
    rw [show r.values.content a.payload.val a.target.val = _ from fixed]
    rfl

theorem packet_arrival {m : Machine r selected} {choice : Choice Rows} (s : MachineState Rows)
    (given : Accepted r) (listed : Listed r.image r.values.identity)
    {t : Tables r.d r.image} (mapped : Mapped r t) (o : Arriving r) :
    Proves m choice .HostPacketArrival (Queues r.image (Injects r.brings r.values.marks r.values.carried)) := by
  refine .of_arm (Queues.protocol m.ids m.oracle) (arrival_lawful s) fun run => ?_
  have still : ∀ {x s}, r.During x s → Still r.net x := fun there => run.still there
  have comes := fun {x s} {a : Raw} => o.comes run (x := x) (s := s) (a := a)
  have facts : r.facts = reads false r.net r.fits payloads := by unfold Setting.facts; rw [o.plain.spray]
  have made := fun {x y s n a old out} there call p t held new =>
    run.made (x := x) (y := y) (s := s) (n := n) (a := a) (old := old) (out := out) there call p t held new
      (o.sized there call p t held new)
  have sized := fun {x y s n a old out} => o.sized (x := x) (y := y) (s := s) (n := n) (a := a) (old := old) (out := out)
  rw [facts] at run made sized
  exact arrival_arm m.owned m.ids m.oracle m.distinct listed (OneSender.single given.one) o.full given.count given.small (mapped.together listed) o.calls (fun there => o.plain.tabled (still there))
    (fun there => given.lone (still there)) (fun there => given.filled (still there)) comes made sized run m.buffer rfl rfl

/-- A stored packet has its facts, and it is one of the image or its maker kept `fits`. -/
theorem stored {arm : model.TransitionHandler} {body : Body Rows}
    (run : InRun r.d r.image r.facts r.course r.values arm body r.During) (p : Nat) (known : HostArm.Known r.During p) :
    ∃ t, r.values.identity p = some t ∧ (SwitchArm.Given r.net t ∨ r.fits t) := by
  obtain ⟨x, s, there, held⟩ := known
  obtain ⟨e, is⟩ := Option.ne_none_iff_exists'.mp held
  have now : r.facts.identity x p = some (SwitchArm.factsOf e.descriptor) := by
    change (packets x p).map _ = _
    rw [is]; rfl
  exact ⟨_, run.known there _ _ now, run.fits there _ _ now⟩

/-- **What the final theorem still needs of the arms.** `ready`, `done` and `served`
    say which shipped function an arm calls. `declared`, `mapped` and `covered` are the
    accepted image's nodes, routes and channels (`Wiring.covered_run` gives `covered`), and `listed` joins the model's image with
    the packets of the run. `remains` says that a completion keeps `good`. Then there is
    one field for each open arm. `other` is the switch part of the port. -/
structure Open (m : Machine r selected) (t : Tables r.d r.image) (other : Port (Role HostArm.Kept))
    (kinds : Replies (Role HostArm.Kept)) (rest : model.TransitionHandler → Body Rows) : Prop where
  ready : Routes r.d .HostTxReady (HostArm.step r.HPCC r.SPRAY)
  done : Routes r.d .HostTxComplete (scalar.host.TransitionState.host_tx_complete r.HPCC r.SPRAY)
  served : Routes r.d .SwitchTxComplete (scalar.switch.TransitionState.switch_tx_complete r.SPRAY)
  declared : ∀ n ∈ r.net.nodes.val, descriptor n ∈ r.image.nodes
  mapped : Mapped r t
  covered : (∀ p, HostArm.Known r.During p → ∃ t, r.values.identity p = some t ∧ (SwitchArm.Given r.net t ∨ r.fits t)) →
    Wiring.Covered r.image r.net (pathsOf r.values.chosen) (HostArm.Known r.During)
  listed : Listed r.image r.values.identity
  remains : ∀ {kept seen parent}, r.good kept → r.good (stepped kept seen parent)
  accepted : Accepted r
  packetArrival : Arriving r
  remoteArrival : Remote m kinds
  switchReady : Proves m (portOf r.HPCC r.values other).choice .SwitchTxReady (rest .SwitchTxReady)
  switchArrival : Proves m (portOf r.HPCC r.values other).choice .SwitchRemoteArrival (rest .SwitchRemoteArrival)
  timeout : Timing r
  pacing : Proves m (portOf r.HPCC r.values other).choice .HostPacingTimer (rest .HostPacingTimer)

theorem Open.proves {m : Machine r selected} {t : Tables r.d r.image} {other : Port (Role HostArm.Kept)} {kinds : Replies (Role HostArm.Kept)}
    {rest : model.TransitionHandler → Body Rows} (o : Open m t other kinds rest) (s : MachineState Rows) :
    ∀ h, Proves m (portOf r.HPCC r.values other).choice h (bodies r other kinds rest h)
  | .HostTxReady => ⟨Serves.protocol m.ids m.oracle, Serves.lawful s, fun run =>
      HostArm.ready_handles m.owned m.ids m.distinct o.ready
        (wired o.declared m.static.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 o.mapped.wiring (o.covered (stored run))) o.listed run m.buffer rfl rfl⟩
  | .HostTxComplete => .of_arm (Completes.protocol m.ids m.oracle) (Completes.lawful m.oracle s) fun run =>
      finishing_arm m.owned m.ids m.oracle m.distinct o.done run m.buffer rfl rfl
  | .SwitchTxComplete => .of_arm (Completes.protocol m.ids m.oracle) (Completes.lawful m.oracle s) fun run =>
      ports_arm (finishing r.HPCC) hosts_agree m.owned m.ids m.oracle m.distinct o.remains o.served run m.buffer rfl rfl
  | .HostPacketArrival => packet_arrival s o.accepted o.listed o.mapped o.packetArrival
  | .HostRemoteArrival => remote_arrival o.accepted o.listed o.mapped o.remoteArrival
  | .SwitchTxReady => o.switchReady
  | .SwitchRemoteArrival => o.switchArrival
  | .HostRetransmissionTimeout => retransmission s o.accepted o.listed o.mapped o.timeout
  | .HostPacingTimer => o.pacing

/-- **The run of the shipped driver, from the open arms.** -/
theorem Open.assembled {m : Machine r selected} {t : Tables r.d r.image} {other : Port (Role HostArm.Kept)} {kinds : Replies (Role HostArm.Kept)}
    {rest : model.TransitionHandler → Body Rows} (o : Open m t other kinds rest) {q last : Queue HeapT M} {y : Y}
    {final : Rust} {s : MachineState Rows} (w : Whole r q last y final s) :
    Lawful r.image (portOf r.HPCC r.values other).choice (Dispatched (bodies r other kinds rest)) ∧
      ∃ frames after, Execution r.c r.d r.image (pinned (Dispatched (bodies r other kinds rest)) origin) r.shape q s
        r.x₀ y last final r.log frames after :=
  Assembly.assembled m (o.proves s) w

end DispatchProof.Assembly
