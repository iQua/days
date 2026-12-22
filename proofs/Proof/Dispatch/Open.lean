import Proof.Dispatch.Assembly
import Proof.Dispatch.ArrivalArm
import Proof.Dispatch.HostComplete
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

/-- The bodies of the arms that this file has. `rest` is the body of each other arm. -/
noncomputable def bodies (r : Setting HeapT M A Y) (other : Port (Role HostArm.Kept))
    (rest : model.TransitionHandler → Body Rows) :
    model.TransitionHandler → Body Rows
  | .HostTxReady => Serves r.image (portOf r.HPCC r.values other)
  | .HostTxComplete | .SwitchTxComplete => Completes r.image (ports (finishing r.HPCC))
  | .HostPacketArrival => Queues r.image (Injects r.brings r.values.marks r.values.carried)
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

/-- **What the tables of an accepted image say**, for all arms. -/
structure Accepted (r : Setting HeapT M A Y) : Prop where
  count : r.net.nodes.val.length = r.image.nodes.length
  small : ∀ m ∈ r.image.nodes, m.id < r.image.nodes.length
  arenas : ∀ k, (r.image.stateArena k).length = match k with
    | .host => r.net.host_states.val.length
    | .switch => r.net.switch_states.val.length
  /-- Two hosts do not send the same flow. -/
  alone : ∀ {i j : Nat} {s t : RustTime.image.HostState}, r.net.host_states.val[i]? = some s →
    r.net.host_states.val[j]? = some t → ∀ g ∈ s.generators.val, ∀ g' ∈ t.generators.val, g.flow = g'.flow → i = j

/-- A sender of a state is the image's sender at the same host. -/
theorem source_of {net : RustTime.image.SimulationImage} {x : Rust} (still : Still net x) {i : Nat}
    {h : RustTime.image.HostState} (at' : (states x.hosts)[i]? = some h) {g : RustTime.image.FlowGeneratorState}
    (mem : g ∈ h.generators.val) :
    ∃ s, net.host_states.val[i]? = some s ∧ ∃ g₀ ∈ s.generators.val, g₀.flow = g.flow := by
  have same := congrArg (·[i]?) still.fixed
  simp only [senders, List.getElem?_map, at', Option.map_some] at same
  obtain ⟨s, here, eq⟩ := Option.map_eq_some_iff.mp same.symm
  have inside : fixedOf g ∈ s.generators.val.map fixedOf := eq ▸ List.mem_map_of_mem mem
  obtain ⟨g₀, mem₀, one⟩ := List.mem_map.mp inside
  exact ⟨s, here, g₀, mem₀, congrArg Prod.fst one⟩

theorem Accepted.lone (given : Accepted r) {x : Rust} (still : Still r.net x) {i j : Nat}
    {h k : RustTime.image.HostState} {flow : event.FlowId} (one : (states x.hosts)[i]? = some h)
    (two : (states x.hosts)[j]? = some k) (sends : TcpTimeout.sends h flow = true) (apart : j ≠ i) :
    ∀ g ∈ k.generators.val, g.flow ≠ flow := by
  intro g mem eq
  obtain ⟨g', mem', eq'⟩ := List.any_eq_true.mp sends
  obtain ⟨s, here, g₀, in₀, own⟩ := source_of still one mem'
  obtain ⟨t, there, g₁, in₁, own'⟩ := source_of still two mem
  exact apart (given.alone there here g₁ in₁ g₀ in₀
    (own'.trans (eq.trans ((of_decide_eq_true eq').symm.trans own.symm))))

theorem Accepted.filled (given : Accepted r) {bits : SentBits} {x : Rust} (still : Still r.net x) :
    Filled bits r.image x := by
  intro k
  rw [given.arenas]
  cases k with
  | host => exact List.length_mapIdx.trans still.lengths.1
  | switch => exact List.length_mapIdx.trans still.lengths.2

/-- **What `host_packet_arrival` still needs.** `plain` says for which runs the arm is
    proved. -/
structure Arriving (r : Setting HeapT M A Y) : Prop where
  plain : r.HPCC = false ∧ r.SPRAY = false
  calls : ∀ {x y n a old out}, r.d.ops.dispatch_into x n .HostPacketArrival a old = ok (.Ok (), y, out) →
    ∃ blank, blank.val = [] ∧
      scalar.host.TransitionState.host_packet_arrival false x n a blank = ok (.Ok (), y, out)
  /-- The hosts are in a table. Only a Swift host is stored alone. -/
  tabled : ∀ {x s}, r.During x s → ∃ t, x.hosts = .Table t
  /-- Data of one flow start at one LP. -/
  starts : ∀ {p q t u}, r.values.identity p = some t → r.values.identity q = some u → t.flow = u.flow →
    t.kind = .data → u.kind = .data → (r.course q).head? = (r.course p).head?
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
    obtain ⟨data, first, within⟩ := o.begins there pending kindA stored
    refine ⟨e, stored, ?_, by simpa using alive, data, bit.symm, first, within⟩
    change (r.values.content a.payload.val a.target.val).map _ = _
    rw [show r.values.content a.payload.val a.target.val = _ from fixed]
    rfl

theorem packet_arrival {m : Machine r selected} {choice : Choice Rows} (s : MachineState Rows)
    (given : Accepted r) (listed : Listed r.image r.values.identity) (o : Arriving r) :
    Proves m choice .HostPacketArrival (Queues r.image (Injects r.brings r.values.marks r.values.carried)) := by
  refine .of_arm (Queues.protocol m.ids m.oracle) (arrival_lawful s) fun run => ?_
  have still : ∀ {x s}, r.During x s → Still r.net x := fun there => run.still there
  have comes := fun {x s} {a : Raw} => o.comes run (x := x) (s := s) (a := a)
  have facts : r.facts = reads false r.net r.fits payloads := by unfold Setting.facts; rw [o.plain.2]
  have made := fun {x y s n a old out} => run.made (x := x) (y := y) (s := s) (n := n) (a := a) (old := old) (out := out)
  have sized := fun {x y s n a old out} => o.sized (x := x) (y := y) (s := s) (n := n) (a := a) (old := old) (out := out)
  rw [facts] at run made sized
  exact arrival_arm m.owned m.ids m.oracle m.distinct listed given.count given.small o.starts o.calls o.tabled
    (fun there => given.lone (still there)) (fun there => given.filled (still there)) comes made sized run m.buffer rfl rfl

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
  accepted : Accepted r
  packetArrival : Arriving r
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
  | .HostPacketArrival => packet_arrival s o.accepted o.listed o.packetArrival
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
