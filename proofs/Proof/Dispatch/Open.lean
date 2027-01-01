import Proof.Dispatch.ArrivalArm
import Proof.Dispatch.HostComplete
import Proof.Dispatch.HostTurn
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
  | .HostTxReady | .SwitchTxReady => Wakes r.image (fun _ d => d) (pathsOf r.values.chosen) r.port
  | .HostTxComplete | .SwitchTxComplete => Completes r.image (ports finishing)
  | .HostPacketArrival => Queues r.image (Injects r.brings r.values.marks r.values.carried)
  | .HostRetransmissionTimeout => Timeout r.image r.values.loaded
  | .HostRemoteArrival => Answers r.image r.replies
  | .HostPacingTimer => Pacing r.image r.values.loaded r.values.timed
  | .SwitchRemoteArrival => Lands r.image (SwitchArrive.landingsAt (pathsOf r.values.chosen) r.values.content r.values.carried r.values.slot)

/-- **The wiring that a ready arm asks for**, from the accepted tables and routes
    (`Wiring.wired`) and the channels of the recorded packets (`Wiring.covered`). -/
theorem wired {image : SimulationImage Rows} {net : RustTime.image.SimulationImage} {via : Paths} {course : Course}
    {used : Nat → Prop} (table : net.nodes.val.map descriptor = image.nodes)
    (directed : ChannelsReferenceDirectedLinks image) (wiring : Wiring.Wired image net via course)
    (covered : Wiring.Covered image net via used) : HostArm.Wired image net via course used where
  table := table
  nodes := fun _ mem => table ▸ List.mem_map_of_mem mem
  link := wiring.link
  onward {d egress l t} agrees path here lane crosses := by
    obtain ⟨peer, next⟩ := wiring.onward agrees path lane
    obtain ⟨c, declared, service, link', source, target, delay⟩ := covered here agrees path lane crosses
    obtain ⟨_, _, _, _, event⟩ := directed c declared
    exact ⟨peer, next, c, declared, event, service, link', source, target, delay⟩

/-- **What `host_packet_arrival` still needs.** -/
structure Arriving (r : Setting HeapT M A Y) : Prop where
  /-- A run with spraying has a sprayed image, and each choice of a sprayed flow leads to a path of the fabric. -/
  sprayer : Sprayer r.SPRAY r.net
  /-- No data packet of a TCP flow is empty (`Edges.nonempty`). -/
  full : Edges.Nonempty r.net r.fits
  /-- A new packet has a size that the validator's channel check covers. -/
  sized : ∀ t, Edges.Fits r.net t → r.fits t

/-- A pending arrival of a packet at its source finds the packet as it was sent. -/
theorem comes (listed : Listed r.image r.values.identity) {arm : model.TransitionHandler} {body : Body Rows}
    {d : Driver A Rust Y} (run : InRun d r.image r.facts r.course r.values arm body r.During) {x : Rust} {s : MachineState Rows} {a : Raw}
    (there : r.During x s) (pending : project r.values.marks a ∈ s.pending) (kindA : a.kind = .PacketArrival)
    (whole : ¬IsHeader x a.payload.val) :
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
    rw [listed.packet (run.known there a.payload.val _ (identity_whole stored fun cut => whole ⟨e, stored, cut⟩))] at data
    refine ⟨e, stored, ?_, by simpa using alive, data, bit.symm, first⟩
    change (r.values.content a.payload.val a.target.val).map _ = _
    rw [show r.values.content a.payload.val a.target.val = _ from fixed]
    rfl

theorem packet_arrival (m : Machine r) {choice : Choice Rows} (s : MachineState Rows)
    (given : Accepted r) (listed : Listed r.image r.values.identity)
    {t : Tables r.d r.image} (mapped : Mapped r t) (o : Arriving r) :
    Shares r choice .HostPacketArrival (Queues r.image (Injects r.brings r.values.marks r.values.carried)) := by
  refine .of_arm (Queues.protocol m.ids m.oracle) (arrival_lawful s) fun w run => ?_
  have still : ∀ {x s}, r.During x s → Still r.net x := fun there => run.still there
  have comes := fun {x s} {a : Raw} => comes listed run (x := x) (s := s) (a := a)
  have calls : Routes w.d .HostPacketArrival (scalar.host.TransitionState.host_packet_arrival r.SPRAY) := w.routed Into.packet_arrival
  exact spray_arrival_arm m.owned m.ids m.oracle m.distinct listed given.steady (OneSender.single given.one) o.full given.count given.small
    (mapped.together listed) calls o.sprayer.on o.sprayer.charted (fun there => has_table (still there).form)
    (fun there => given.lone (still there)) (fun there at' one two flow => (OneSender.still given.one (still there) at' at' one two flow).2)
    (fun there => given.filled (still there)) comes o.sized run w.buffer w.held w.rest

/-- The run knows each packet that it stores. -/
theorem stored {arm : model.TransitionHandler} {body : Body Rows}
    {d : Driver A Rust Y} (run : InRun d r.image r.facts r.course r.values arm body r.During) (p : Nat) (known : HostArm.Known r.During p) :
    Identified r.net r.fits r.values.identity p := by
  obtain ⟨x, s, there, held⟩ := known
  obtain ⟨e, is⟩ := Option.ne_none_iff_exists'.mp held
  have now : r.facts.identity x p = some ((SwitchArm.factsOf e.descriptor).original r.net) := identity_of is
  exact ⟨_, run.known there _ _ now, run.fits there _ _ now⟩

/-- **What the arms of every run need**, with and without Swift. `declared`, `mapped` and
    `covered` are the accepted image's nodes, routes and channels (`Wiring.covered_run` gives `covered`), and
    `listed` joins the model's image with the packets of the run. -/
structure Shared (m : Machine r) (t : Tables r.d r.image) : Prop where
  declared : ∀ n ∈ r.net.nodes.val, descriptor n ∈ r.image.nodes
  mapped : Mapped r t
  /-- Only the sender can hold the packet when a host starts service and writes its header. -/
  first : ∀ {p t : Nat} {n : NodeDescriptor}, n ∈ r.image.nodes → n.kind = .host → Next r.course p n.id t →
    (r.course p).head? = some n.id
  covered : Wiring.Covered r.image r.net (pathsOf r.values.chosen) (Identified r.net r.fits r.values.identity)
  listed : Listed r.image r.values.identity
  accepted : Accepted r
  /-- A compute stage has a constant source. -/
  staffed : Staffed r.net
  packetArrival : Arriving r
  remoteArrival : Remote r
  ordinaryPorts : r.HPCC = true → Routing.adaptive r.net = false
  switchReady : Switching r
  switchArrival : Receiving r
  timeout : Timing r
  pacing : Clocking r

/-- The wiring of the run, for each packet that the run knows. -/
theorem Shared.wired {t : Tables r.d r.image} (m : Machine r) (o : Shared m t) :
    HostArm.Wired r.image r.net (pathsOf r.values.chosen) r.course (Identified r.net r.fits r.values.identity) :=
  Assembly.wired o.switchReady.tuned.nodes m.static.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 o.mapped.wiring o.covered

/-- **The arms that do not depend on the timer tokens.** -/
theorem Shared.arms {m : Machine r} {t : Tables r.d r.image} (o : Shared m t) (s : MachineState Rows) :
    ∀ h, h ≠ .HostRetransmissionTimeout → h ≠ .HostPacingTimer → (h = .HostTxReady → OrdinaryImage r.net) →
      Shares r (wakeChoice r.port) h (bodies r h)
  | .HostTxReady, _, _, ordinary => ⟨Wakes.protocol m.ids m.oracle, Wakes.lawful unwritten s, fun w run => by
      have port : writing (fun _ d => d) r.port = r.port := writing_none
      change InRun w.d r.image r.facts r.course r.values .HostTxReady (Wakes r.image (fun _ d => d) (pathsOf r.values.chosen) r.port) r.During at run
      change HandlesAt w.buffer r.image (Wakes r.image (fun _ d => d) (pathsOf r.values.chosen) r.port) r.values.marks .HostTxReady
      rw [← port] at run ⊢
      exact HandlesFrom.everywhere (wake_handles (scope := fun _ => True) m.owned m.ids m.oracle m.distinct unwritten o.ordinaryPorts
        ⟨o.first, fun there => o.accepted.filled (run.still there)⟩
        (ready_plain (w.routed Into.host_ready)) (o.wired m) o.listed o.accepted.count o.accepted.small o.accepted.steady o.accepted.one
        o.packetArrival.sprayer o.packetArrival.sized (fun there => o.accepted.filled (run.still there))
        (fun _ => Supported.ordinary (ordinary rfl).senders) run w.buffer w.held w.rest)⟩
  | .HostTxComplete, _, _, _ => .of_arm (Completes.protocol m.ids m.oracle) (Completes.lawful m.oracle s) fun w run =>
      finishing_arm m.owned m.ids m.oracle m.distinct o.listed.packet (w.routed Into.host_done) run w.buffer w.held w.rest
  | .SwitchTxComplete, _, _, _ => .of_arm (Completes.protocol m.ids m.oracle) (Completes.lawful m.oracle s) fun w run =>
      ports_arm finishing hosts_agree m.owned m.ids m.oracle m.distinct o.switchReady.remains o.listed.packet (w.routed Into.switch_done) run w.buffer w.held w.rest
  | .HostPacketArrival, _, _, _ => packet_arrival m s o.accepted o.listed o.mapped o.packetArrival
  | .HostRemoteArrival, _, _, _ => remote_arrival m o.accepted o.listed o.mapped o.remoteArrival
  | .SwitchTxReady, _, _, _ => ⟨Wakes.protocol m.ids m.oracle, Wakes.lawful unwritten s, fun w run =>
      HandlesAt.second ((switch_ready m s o.accepted o.listed o.mapped o.switchReady o.switchArrival.rooted fun run => (o.wired m).mono (stored run)).handles w
        (run.second TakesSender.host)) TakesSender.host⟩
  | .SwitchRemoteArrival, _, _, _ => switch_arrival m s o.accepted o.listed o.mapped o.switchReady o.switchArrival
  | .HostRetransmissionTimeout, no, _, _ => absurd rfl no
  | .HostPacingTimer, _, no, _ => absurd rfl no

/-- **What the final theorem needs of the arms** in a run without Swift. -/
structure Open (m : Machine r) (t : Tables r.d r.image) : Prop extends Shared m t where
  enters : Into.Enters r.d (Into.shipped r.HPCC r.SPRAY r.TRIM)
  tokens : Loaded r

theorem Open.proves {m : Machine r} {t : Tables r.d r.image} (o : Open m t) (s : MachineState Rows) (h : model.TransitionHandler) :
    Proves m (wakeChoice r.port) h (bodies r h) := by
  refine Shares.proves ?_ o.enters o.tokens.ordinary
  by_cases timeout : h = .HostRetransmissionTimeout
  · subst timeout; exact retransmission m s o.accepted o.listed o.mapped o.tokens o.timeout
  by_cases pacing : h = .HostPacingTimer
  · subst pacing; exact pacing_timer m s o.accepted o.listed o.mapped o.tokens o.staffed o.pacing
  exact o.arms s h timeout pacing (fun _ => o.tokens.ordinary)

/-- **The run of the shipped driver, from its nine arms.** -/
theorem Open.assembled {m : Machine r} {t : Tables r.d r.image} (o : Open m t) {q last : Queue HeapT M} {y : Y}
    {final : Rust} {s : MachineState Rows} (w : Whole r q last y final s) :
    Lawful r.image (wakeChoice r.port) (Dispatched (bodies r)) ∧
      ∃ frames after, Execution r.c r.d r.image (pinned (Dispatched (bodies r)) origin) r.shape q s
        r.x₀ y last final r.log frames after :=
  Assembly.assembled m (o.proves s) w

end DispatchProof.Assembly
