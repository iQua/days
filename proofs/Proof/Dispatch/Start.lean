import Proof.Dispatch.Cloned
import Proof.Dispatch.Choices
import Proof.Dispatch.SwiftStore

/-! # D1j specification: the state a run starts from

What `TransitionState::new` (Scalar) and `TransitionState::new_local` (one CPU
LP) must return, stated on the image alone. Statements only. The proofs are in
`Started.lean`. `Genesis.lean` connects them to `production_decoded`.

Sources: Days `executor/src/image.rs` (the fields of `SimulationImage`,
`HostState` and `SwitchState`); `lean/DaysExecutor/Image.lean`; RFC 9293 §3.4,
by which a TCP segment on the wire is a copy, separate from the sender's
record of it.

* `Placed`: an arrival event, a queue or a transmitter of the image names the
  payload.
* `imported`: a run starts with the image's initial packets, except a TCP
  segment that nothing places. That one is only the sender's record.
* `initial`: the packet table of a list of packets, each fresh, with one
  transmission in progress for each port that sends it.
* `Starts`, `StartsLocal`: the engine state holds the image's own role states,
  the initial table, no held timer and no observation. -/

namespace DispatchProof.Start

open Aeneas Aeneas.Std Result RustTime

abbrev Image := image.SimulationImage
abbrev State := scalar.TransitionState
abbrev Packet := image.PacketDescriptor
abbrev Table := StoreSpec.Map (StoreSpec.Entry Packet)

/-- The packet table of an engine state. -/
abbrev packets (x : State) : Table := StoreProof.specOf StoreProof.storeView x.packets

/-- The packets of one egress port: waiting, then in service. -/
def port (waiting : List event.PayloadId) (busy : Option event.PayloadId) : List event.PayloadId :=
  waiting ++ busy.toList

def hostWire (h : image.HostState) : List event.PayloadId := port h.queue.contents h.in_service

/-- The loader scans the data FIFO for TCP segment copies. The high
FIFO is for RoCE and is accounted for separately in ownership. -/
def switchWire (s : image.SwitchState) : List event.PayloadId :=
  s.queues.val.flatMap fun q => port q.queue.contents q.in_service

/-- The payloads an arrival event delivers. -/
def arriving (events : List event.Event) : List event.PayloadId :=
  events.filterMap fun e => match e.kind with
    | .PacketArrival | .RemoteArrival => some e.payload
    | _ => none

/-- Every payload the image places on a wire. -/
def placed (im : Image) : List event.PayloadId :=
  arriving im.initial_events.val ++ im.host_states.val.flatMap hostWire ++
    im.switch_states.val.flatMap switchWire

def isTcpData (d : Packet) : Bool :=
  match d.kind with
  | .TcpData _ => true
  | _ => false

/-- The packets a run starts with, in the image's order. -/
def imported (im : Image) : List Packet :=
  im.initial_packets.val.filter fun d => !isTcpData d || decide (d.id ∈ placed im)

/-- The payloads in transmission, one entry for each port that sends one. -/
def hostSends (hosts : List image.HostState) : List event.PayloadId :=
  hosts.filterMap (·.in_service)

def switchSends (switches : List image.SwitchState) : List event.PayloadId :=
  switches.flatMap fun s => s.queues.val.filterMap (·.in_service)

/-- The packet table at the start: `sends` counts the transmissions. -/
def initial (packets : List Packet) (sends : List event.PayloadId) : Table := fun p =>
  (packets.find? fun d => d.id.val = p).map fun d => ⟨d, none, ⟨(sends.map (·.val)).count p, false⟩⟩

/-- A loaded host is the image's. Only the wrap point of its queue may differ. -/
def HostCopy (a b : image.HostState) : Prop :=
  b = { a with queue := b.queue } ∧ b.queue.contents = a.queue.contents

def QueueCopy (a b : image.SwitchQueueState) : Prop :=
  b = { a with queue := b.queue, pfc := a.pfc.map Cloned.copiedControl } ∧ b.queue.contents = a.queue.contents

def SwitchCopy (a b : image.SwitchState) : Prop :=
  b = { a with queues := b.queues } ∧ List.Forall₂ QueueCopy a.queues.val b.queues.val

/-- The path choices that an image lists. The last one of a packet counts. -/
def choices (l : List spray.SprayPacketChoice) : StoreSpec.Map scalar.SprayPacketEntry :=
  l.foldl (fun m c => m.put c.payload.val ⟨c.payload, c.value⟩) StoreSpec.Map.empty

/-- The spraying state at the start: the image's path choices, its flows with empty caches
    and no departed packet, or nothing. -/
def Sprayed (im : Image) (x : State) : Prop := match im.spray with
  | none => x.spray = none
  | some plan => ∃ runtime, x.spray = some runtime ∧ StoreProof.StoreInv Completion.choiceOf runtime.packets ∧
      StoreProof.storeMap Completion.choiceOf runtime.packets = choices plan.packet_choices.val ∧
      runtime.departed.val = [] ∧ runtime.switches = plan.switches ∧ ∃ flows caches, runtime.flows = .Dense flows caches ∧ caches.val.length = flows.val.length ∧
        flows.val.map Completion.aim = plan.flows.val.map Completion.aim ∧ ∀ c ∈ caches.val, c.valid = false

/-- Nothing has run yet. -/
structure Unused (x : State) : Prop where
  timers : x.superseded_timers.val = []
  departures : x.departures.val = []
  arrivals : x.arrivals.val = []
  tcp : x.tcp_transitions.val = []
  aqm : x.aqm_transitions.val = []
  mechanisms : x.mechanism_transitions.val = []
  observed : x.observed_packets.entries = []
  summary : Trace.summary (QueueRecord.totalsOf x.summary) = .zero

/-- What both constructors return: the image, the mode, a packet table that
    starts `packets` with `sends` in transmission, and an unused state. -/
structure Loaded (im : Image) (mode : scalar.ObservationMode) (packets : List Packet)
    (sends : List event.PayloadId) (x : State) : Prop where
  image : x.image = im
  mode : x.observation_mode = mode
  store : StoreProof.StoreInv StoreProof.payloadOf x.packets
  table : Start.packets x = initial packets sends
  /-- Even a header imported from a checkpoint has no upstream full-frame length. -/
  clean : ∀ p, SwitchArm.saved x.packets p = 0#u32
  distinct : (packets.map (·.id.val)).Nodup
  resident : ∀ p ∈ sends, p ∈ packets.map (·.id)
  unused : Unused x

/-- **How `derive_switch_queues` derives the byte counters and the class orders**: from the
    packets of each queue. Without a queue that starts paused there is no class order. -/
def Derived (x : State) : Prop :=
  ∃ (owners : Slice (Option event.NodeId)) (bytes : alloc.vec.Vec (alloc.vec.Vec U64))
    (paused : alloc.vec.Vec (Usize × Usize)),
    scalar.switch_bytes x.packets owners x.switch_states.deref (alloc.vec.Vec.new (Usize × Usize)) =
      ok (.Ok bytes, paused) ∧ alloc.vec.Vec.into_boxed_slice alloc.alloc.Global bytes = ok x.switch_queue_bytes ∧
    (x.switch_pfc_orders = none ∨ ∃ map, x.switch_pfc_orders = some map ∧
      scalar.class_orders x.image x.packets x.switch_states.deref paused.deref = ok (.Ok map))

/-- **The Scalar engine's state over `im`.** -/
structure Starts (im : Image) (mode : scalar.ObservationMode) (x : State) : Prop extends
    Loaded im mode (imported im) (hostSends im.host_states.val ++ switchSends im.switch_states.val)
      x where
  whole : x.local_node = none
  hosts : List.Forall₂ HostCopy im.host_states.val (HostArm.states x.hosts)
  indexed : (HostArm.indices x.hosts).length = (HostArm.states x.hosts).length
  form : (HostArm.tabled x.hosts).1 = true
  /-- The store has the places and the delay tables of the Swift pairs. -/
  lists : HostArm.Lists im.host_states.val x.hosts
  switches : List.Forall₂ SwitchCopy im.switch_states.val x.switch_states.val
  flagged : x.has_selective_roce = im.host_states.val.any (·.roce_selective.isSome)
  ledger : tcp_ledger.seed_image im = ok (.Ok x.tcp_sent_segments)
  /-- The index of each host is built from its own senders, receivers and stages. -/
  built : ∀ (slot : Nat) i s, (HostArm.indices x.hosts)[slot]? = some i → (HostArm.states x.hosts)[slot]? = some s →
    stage_index.HostStageSlot.build s im.stage_joins.deref = ok i
  /-- The packet store is proved for at most 2^30 path choices. -/
  sprayed : (∀ plan, im.spray = some plan → plan.packet_choices.val.length ≤ 2 ^ 30) → Sprayed im x
  derived : Derived x

/-- **One CPU LP's state over `im`**: the role state its descriptor names, at
    slot zero, and the packets `resident` that its owner hands it. -/
structure StartsLocal (im : Image) (node : image.NodeDescriptor) (resident : List Packet)
    (mode : scalar.ObservationMode) (x : State) : Prop where
  owner : x.local_node = some node
  role : match node.kind with
    | .Host => ∃ h, im.host_states.val[node.state_slot.val]? = some h ∧
        (∃ s, HostArm.states x.hosts = [s] ∧ HostCopy h s) ∧ x.switch_states.val = [] ∧
        Loaded im mode resident (hostSends [h]) x
    | .Switch => ∃ s, im.switch_states.val[node.state_slot.val]? = some s ∧
        x.hosts = .Empty ∧ (∃ t, x.switch_states.val = [t] ∧ SwitchCopy s t) ∧
        Loaded im mode resident (switchSends [s]) x

end DispatchProof.Start
