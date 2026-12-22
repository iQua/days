import Proof.Dispatch.ArrivalArm
import Proof.Dispatch.HostComplete
import Proof.Dispatch.Mapped
import Proof.Dispatch.PacingOpen
import Proof.Dispatch.RemoteOpen
import Proof.Dispatch.SwitchOpen
import Proof.Dispatch.TimeoutOpen
import Proof.Dispatch.Wired

/-! # What the final theorem still needs

`bodies` has the bodies of the nine arms of one run, and `Open` the premises that the arms
still have. The fields of `Open`, `Machine` and `Whole` are together
everything that the final theorem needs. HPCC and spraying stay parameters. An arm that
is proved only for one value says so in its own premise (`plain`). -/

namespace DispatchProof.Assembly

open Aeneas Aeneas.Std Result RustTime DaysExecutor DispatchSpec EventProof FelProof FelProof.Live
open Model Completion SwitchArm HostArm

variable {HeapT M A Y : Type} {r : Setting HeapT M A Y}

/-- What an arriving packet brings: the content with which it was sent, without the CE bit. -/
noncomputable def Setting.brings (r : Setting HeapT M A Y) (a : Raw) : Seen :=
  (r.values.content a.payload.val a.target.val).map fun c => (c.1, unmarked c.2)

/-- The bodies of the nine arms. -/
noncomputable def bodies (r : Setting HeapT M A Y) : model.TransitionHandler → Body Rows
  | .HostTxReady | .SwitchTxReady => Serves r.image r.port
  | .HostTxComplete | .SwitchTxComplete => Completes r.image (ports (finishing r.HPCC))
  | .HostPacketArrival => Queues r.image (Injects r.brings r.values.marks r.values.carried)
  | .HostRetransmissionTimeout => Timeout r.image
  | .HostRemoteArrival => Answers r.image r.replies
  | .HostPacingTimer => Queues r.image (Paces r.HPCC r.image r.values.timed)
  | .SwitchRemoteArrival => Lands r.image (SwitchArrive.landings (pathsOf r.values.chosen) r.values.content r.values.carried)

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

/-- **What `host_packet_arrival` still needs.** `swift` and `paced` are the limits of the arm. -/
structure Arriving (r : Setting HeapT M A Y) : Prop where
  swift : Swiftless r.net
  /-- A run with spraying has a sprayed image, and each choice of a sprayed flow leads to a path of the fabric. -/
  moded : r.SPRAY = true → r.net.spray.isSome = true
  charted : r.SPRAY = true → ∀ plan, r.net.spray = some plan → Charted plan
  /-- A sprayed image has no TCP sender. -/
  paced : r.SPRAY = true → ∀ s ∈ r.net.host_states.val, ∀ g ∈ s.generators.val, ∀ u, g.kind ≠ .Tcp u
  /-- No data packet of a TCP flow is empty (`Edges.nonempty`). -/
  full : Edges.Nonempty r.net r.fits
  /-- A new packet has a size that the validator's channel check covers. -/
  sized : ∀ t, Edges.Fits r.net t → r.fits t

/-- A pending arrival of a packet at its source finds the packet as it was sent. -/
theorem comes (listed : Listed r.image r.values.identity) {arm : model.TransitionHandler} {body : Body Rows}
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
    obtain ⟨data, first⟩ := (run.begins there _ pending).source (congrArg kind kindA)
    replace data : (r.image.packetIdentity a.payload.val).kind = .data := data
    rw [listed.packet (run.known there a.payload.val _ (by change (packets x _).map _ = _; rw [stored]; rfl))] at data
    refine ⟨e, stored, ?_, by simpa using alive, data, bit.symm, first⟩
    change (r.values.content a.payload.val a.target.val).map _ = _
    rw [show r.values.content a.payload.val a.target.val = _ from fixed]
    rfl

theorem packet_arrival {m : Machine r} {choice : Choice Rows} (s : MachineState Rows)
    (given : Accepted r) (listed : Listed r.image r.values.identity)
    {t : Tables r.d r.image} (mapped : Mapped r t) (o : Arriving r) :
    Proves m choice .HostPacketArrival (Queues r.image (Injects r.brings r.values.marks r.values.carried)) := by
  refine .of_arm (Queues.protocol m.ids m.oracle) (arrival_lawful s) fun run => ?_
  have still : ∀ {x s}, r.During x s → Still r.net x := fun there => run.still there
  have comes := fun {x s} {a : Raw} => comes listed run (x := x) (s := s) (a := a)
  have calls : Routes r.d .HostPacketArrival (scalar.host.TransitionState.host_packet_arrival r.SPRAY) := Into.packet_arrival m.enters
  exact spray_arrival_arm m.owned m.ids m.oracle m.distinct listed (OneSender.single given.one) o.full given.count given.small
    (mapped.together listed) calls o.moded o.charted o.paced (fun there => of_tabled ((still there).form o.swift))
    (fun there => given.lone (still there)) (fun there => given.filled (still there)) comes o.sized run m.buffer rfl rfl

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

/-- What is open about an arm: each call in the run is a step of its body. That the body is lawful is proved. -/
def Handled (m : Machine r) (arm : model.TransitionHandler) : Prop :=
  InRun r.d r.image r.facts r.course r.values arm (bodies r arm) r.During → HandlesAt m.buffer r.image (bodies r arm) r.values.marks arm

/-- **The arms that are not proved yet for a run with spraying** (D1p). Each field goes when its arm holds for both
    values of `SPRAY`. -/
structure Unproved (m : Machine r) : Prop where
  remoteArrival : Handled m .HostRemoteArrival
  timeout : Handled m .HostRetransmissionTimeout

/-- **What the final theorem still needs of the arms.** `declared`, `mapped` and `covered` are the
    accepted image's nodes, routes and channels (`Wiring.covered_run` gives `covered`), and `listed` joins the model's image with
    the packets of the run. Two arms are proved only for a run without spraying, and `unproved` names them. -/
structure Open (m : Machine r) (t : Tables r.d r.image) : Prop where
  declared : ∀ n ∈ r.net.nodes.val, descriptor n ∈ r.image.nodes
  mapped : Mapped r t
  covered : (∀ p, HostArm.Known r.During p → ∃ t, r.values.identity p = some t ∧ (SwitchArm.Given r.net t ∨ r.fits t)) →
    Wiring.Covered r.image r.net (pathsOf r.values.chosen) (HostArm.Known r.During)
  listed : Listed r.image r.values.identity
  accepted : Accepted r
  tokens : Loaded r
  /-- No stage has a TCP sender, a limit of the present arms. A compute stage has a constant source. -/
  staffed : Staffed r.net
  packetArrival : Arriving r
  remoteArrival : r.SPRAY = false → Remote r
  switchReady : Switching r
  switchArrival : Receiving r
  timeout : r.SPRAY = false → Timing r
  pacing : Clocking r
  unproved : r.SPRAY = true → Unproved m

theorem Open.proves {m : Machine r} {t : Tables r.d r.image} (o : Open m t) (s : MachineState Rows) :
    ∀ h, Proves m r.port.choice h (bodies r h)
  | .HostTxReady => ⟨Serves.protocol m.ids m.oracle, Serves.lawful s, fun run =>
      HostArm.ready_handles m.owned m.ids m.distinct (Into.host_ready m.enters)
        (wired o.declared m.static.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 o.mapped.wiring (o.covered (stored run))) o.listed run m.buffer rfl rfl⟩
  | .HostTxComplete => .of_arm (Completes.protocol m.ids m.oracle) (Completes.lawful m.oracle s) fun run =>
      finishing_arm m.owned m.ids m.oracle m.distinct (Into.host_done m.enters) run m.buffer rfl rfl
  | .SwitchTxComplete => .of_arm (Completes.protocol m.ids m.oracle) (Completes.lawful m.oracle s) fun run =>
      ports_arm (finishing r.HPCC) hosts_agree m.owned m.ids m.oracle m.distinct o.switchReady.remains (Into.switch_done m.enters) run m.buffer rfl rfl
  | .HostPacketArrival => packet_arrival s o.accepted o.listed o.mapped o.packetArrival
  | .HostRemoteArrival => match is : r.SPRAY with
    | false => remote_arrival o.accepted o.listed o.mapped (o.remoteArrival is)
    | true => ⟨Answers.protocol m.ids m.oracle, Answers.lawful hostReplies_once, (o.unproved is).remoteArrival⟩
  | .SwitchTxReady => switch_ready s o.accepted o.listed o.mapped o.switchReady fun run =>
      wired o.declared m.static.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 o.mapped.wiring (o.covered (stored run))
  | .SwitchRemoteArrival => switch_arrival s o.accepted o.listed o.mapped o.switchReady o.switchArrival
  | .HostRetransmissionTimeout => match is : r.SPRAY with
    | false => retransmission s o.accepted o.listed o.mapped o.tokens (o.timeout is)
    | true => ⟨(Alarm.Alarms.protocol m.ids m.oracle).split (Queues.protocol m.ids m.oracle), host_timeouts_lawful s, (o.unproved is).timeout⟩
  | .HostPacingTimer => pacing_timer s o.accepted o.listed o.mapped o.tokens o.staffed o.pacing

/-- **The run of the shipped driver, from its nine arms.** -/
theorem Open.assembled {m : Machine r} {t : Tables r.d r.image} (o : Open m t) {q last : Queue HeapT M} {y : Y}
    {final : Rust} {s : MachineState Rows} (w : Whole r q last y final s) :
    Lawful r.image r.port.choice (Dispatched (bodies r)) ∧
      ∃ frames after, Execution r.c r.d r.image (pinned (Dispatched (bodies r)) origin) r.shape q s
        r.x₀ y last final r.log frames after :=
  Assembly.assembled m (o.proves s) w

end DispatchProof.Assembly
