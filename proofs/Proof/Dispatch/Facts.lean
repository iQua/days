import Proof.Dispatch.PathView
import Proof.Dispatch.PortRead
import Proof.Dispatch.PairLookup
import Proof.Dispatch.HostTable
import Proof.Dispatch.SwiftStore
import Proof.Dispatch.InRun
import Proof.Dispatch.HostCard
import Proof.Dispatch.SackRow
import Proof.Dispatch.OnSpec.SackStep
import Proof.Tcp.HostBase
import Proof.Dispatch.BbrRow

/-! # What the arms read from a Rust state for the facts of the run

`reads` gives `InRun` its values: what the run fixes of a stored packet
(`Facts`), the path that a sprayed run chose for it and the feedback records that an
LP holds for it. `stores` proves `Stores` for a call that creates no packet and
queues none. -/

namespace DispatchProof.HostArm

open Aeneas Aeneas.Std Result RustTime DaysExecutor DispatchSpec EventProof FelProof.Live
open Model Completion SwitchArm

/-! ## A packet -/

/-- Whether the packet takes the flow's forward route. -/
def forward (k : image.PacketKind) : Bool :=
  decide (kindOf k = .data ∨ kindOf k = .roceTrimmed)

theorem data_kind (k : image.PacketKind) : image.PacketKind.is_data k = ok (decide (kindOf k = .data)) := by
  cases k <;> simp [kindOf, image.PacketKind.is_data]

theorem forward_kind (k : image.PacketKind) :
    forward k = decide (kindOf k = .data ∨ kindOf k = .roceTrimmed) := rfl

theorem travels_forward (k : image.PacketKind) :
    image.PacketKind.travels_forward k = ok (forward k) := by
  cases k <;> simp [image.PacketKind.travels_forward, data_kind, bind_ok, forward, kindOf]

/-- The path that the run decodes for a packet. Without spraying there is none. -/
def decodes (SPRAY : Bool) (x : Rust) (packet : image.PacketDescriptor) : Result (Option spray.DecodedPath) :=
  if SPRAY then scalar.TransitionState.spray_decoded_path x packet else ok none

/-- Data and the replies that can carry a choice. Other kinds of feedback
never use a sprayed path. -/
def needsChoice (k : image.PacketKind) : Bool :=
  match k with
  | .Feedback | .TcpAck _ | .TcpSackAck _ | .RoceSelectiveAck _ | .RoceSelectiveNack _ | .RoceNsccAck _ => true
  | .RoceTrimmed _ | .SwiftAck _ | .SwiftNack _ | .SwiftResourceNack _ => true
  | .FalconAck _ | .FalconExtendedAck _ | .FalconNack _ => true
  | _ => forward k

theorem needs_choice (k : image.PacketKind) :
    validate.spray.packet_needs_spray_choice k = ok (needsChoice k) := by
  cases k <;> simp [validate.spray.packet_needs_spray_choice, travels_forward, bind_ok, needsChoice, forward, kindOf]

theorem choice_forward {k : image.PacketKind} (data : forward k = true) : needsChoice k = true := by
  cases k <;> first | rfl | exact data

theorem choice_lane {k : image.PacketKind} (on : needsChoice k = true) :
    (kindOf k).deliveryLane = some .service := by
  cases k <;> first | rfl | simp [needsChoice, forward, kindOf] at on

theorem flow_read (rows : alloc.vec.Vec spray.SprayFlowState) (slot : Usize) :
    core.slice.Slice.get (core.slice.index.SliceIndexUsizeSlice spray.SprayFlowState)
      (alloc.vec.Vec.deref rows) slot = ok rows.val[slot.val]? := by
  simp [core.slice.Slice.get, core.slice.index.Usize.get,
    alloc.vec.Vec.deref]

theorem routed_read (f : spray.SprayFlowState) :
    spray.SprayFlowState.routed f = ok (usesPaths f) := rfl

/-- Whether a sprayed run chooses a path for this packet. -/
def sprays (net : image.SimulationImage) (packet : image.PacketDescriptor) : Bool :=
  needsChoice packet.kind && net.spray.any fun plan =>
    (plan.flows.val[(UScalar.cast .Usize packet.flow).val]?).any usesPaths

/-- **The engine decodes a path only for a packet that `sprays` names.** So a packet
    that needs no path never gets one later. -/
theorem decoded_sprays {SPRAY : Bool} {x : scalar.TransitionState} {packet : image.PacketDescriptor}
    {path : spray.DecodedPath} (run : decodes SPRAY x packet = ok (some path)) :
    (SPRAY && sprays x.image packet) = true := by
  cases SPRAY with
  | false => simp [decodes] at run
  | true =>
  simp only [decodes, ite_true] at run
  unfold scalar.TransitionState.spray_decoded_path at run
  rw [needs_choice, bind_ok] at run
  split at run
  case isFalse => simp at run
  rename_i data
  cases plan : x.image.spray with
  | none => simp [plan] at run
  | some plan' =>
  simp only [plan] at run
  cases runtime : x.spray with
  | none => simp [runtime] at run
  | some _ =>
  simp only [runtime, lift, flow_read, bind_ok] at run
  cases found : plan'.flows.val[(UScalar.cast .Usize packet.flow).val]? with
  | none => rw [found] at run; simp at run
  | some f =>
    simp only [found, routed_read, bind_ok] at run
    have routed : usesPaths f = true := by
      by_contra off; simp [off] at run
    simp only [sprays, data, plan, Bool.true_and, Option.any_some, found, routed]

/-- **For any other packet the engine decodes that it has no path.** -/
theorem decoded_plain {SPRAY : Bool} {x : scalar.TransitionState} {packet : image.PacketDescriptor}
    (plain : (SPRAY && sprays x.image packet) = false) : decodes SPRAY x packet = ok none := by
  cases SPRAY with
  | false => rfl
  | true =>
  simp only [Bool.true_and] at plain
  simp only [decodes, ite_true]
  unfold scalar.TransitionState.spray_decoded_path
  rw [needs_choice, bind_ok]
  cases onward : needsChoice packet.kind with
  | false => rfl
  | true =>
  rw [sprays, onward, Bool.true_and] at plain
  simp only [ite_true]
  cases plan : x.image.spray with
  | none => rfl
  | some plan' =>
  cases runtime : x.spray with
  | none => rfl
  | some _ =>
  rw [plan, Option.any_some] at plain
  simp only [lift, flow_read, bind_ok]
  cases found : plan'.flows.val[(UScalar.cast .Usize packet.flow).val]? with
  | none => rfl
  | some f =>
    rw [found, Option.any_some] at plain
    simp only [routed_read, bind_ok, plain, Bool.false_eq_true, ite_false]

/-! ## The senders -/

/-- The sender records of the hosts, by state slot. -/
def senders (x : Rust) : List (List image.FlowGeneratorState) :=
  (states x.hosts).map fun s => s.generators.val

/-- A sender that is done: all its data is acknowledged. `Stopped` does not suffice. An
    ACK can shorten the packet gap of a stopped Swift sender, which then sends again. -/
def Idle (sender : image.FlowGeneratorState) : Prop := sender.next_emission.status = .Finished

/-- **A sender that is done in `a` is done in `b`.** With `a` the senders of the image,
    a flow whose data the validator did not count never starts to send. -/
def Resting (a b : List (List image.FlowGeneratorState)) : Prop :=
  ∀ {slot i : Nat} {l : List image.FlowGeneratorState} {g : image.FlowGeneratorState},
    a[slot]? = some l → l[i]? = some g → Idle g →
      ∃ l' g', b[slot]? = some l' ∧ l'[i]? = some g' ∧ g'.flow = g.flow ∧ Idle g'

theorem Resting.refl (a : List (List image.FlowGeneratorState)) : Resting a a :=
  fun at' here idle => ⟨_, _, at', here, rfl, idle⟩

/-- A call that writes the senders of one host owes the fact for that host. -/
theorem Resting.set {a b : List (List image.FlowGeneratorState)} (rest : Resting a b) {slot : Nat}
    {old new : List image.FlowGeneratorState} (at' : b[slot]? = some old)
    (keeps : ∀ (i : Nat) (g : image.FlowGeneratorState), old[i]? = some g → Idle g →
      ∃ g' : image.FlowGeneratorState, new[i]? = some g' ∧ g'.flow = g.flow ∧ Idle g') :
    Resting a (b.set slot new) := by
  intro slot' i l g was here idle
  obtain ⟨l', g', now, there, flow, idle'⟩ := rest was here idle
  by_cases eq : slot = slot'
  · subst eq
    obtain rfl := Option.some.inj (at'.symm.trans now)
    obtain ⟨g2, there, flow', idle'⟩ := keeps i g' there idle'
    exact ⟨new, g2, by rw [List.getElem?_set_self (List.getElem?_eq_some_iff.mp at').1], there,
      flow'.trans flow, idle'⟩
  · exact ⟨l', g', by rw [List.getElem?_set_ne eq]; exact now, there, flow, idle'⟩

/-- The host rows hold the senders. -/
theorem senders_rows (bits : SentBits) (x : Rust) :
    senders x = (hosts bits x).map fun R => R.rest.state.generators.val := by
  unfold senders hosts
  refine List.ext_getElem? fun j => ?_
  simp only [List.getElem?_map, List.getElem?_mapIdx, Option.map_map]
  rfl

/-! ### What a call keeps of the senders -/

/-- The transport of a sender, with the packet of its timers, the size of its packets
    and its bytes in all. `lead` is the time that a stage message of a constant source
    takes to its target. `wire` is what HPCC adds to a packet for its telemetry. `dctcp`
    is the congestion control that the flow selects. `least`, `most` and `scale` are the
    numbers from which the delay table of a Swift pair is computed. -/
inductive Transport where
  | constant (size lead : U64)
  | tcp (dctcp : Bool) (mss total : U64)
  | roce (token : event.PayloadId) (mtu total : U64)
  | hpcc (token : event.PayloadId) (mtu wire total : U64)
  | swift (token : event.PayloadId) (mtu total least most scale : U64)
  | falcon (token : event.PayloadId) (mtu total : U64)

def Transport.isFalcon : Transport → Bool
  | .falcon .. => true
  | _ => false

/-- **What no call changes of a sender.** -/
def fixedOf (g : image.FlowGeneratorState) : event.FlowId × Transport :=
  (g.flow, match g.kind with
    | .Constant c => .constant c.packet_size_bytes c.first_departure_ns
    | .Tcp t => .tcp (TcpProof.mode t.control) t.mss_bytes t.total_bytes
    | .Roce r => .roce r.pacing_timer_payload r.pacer.mtu_bytes r.pacer.total_bytes
    | .Hpcc q => .hpcc q.pacing_timer_payload q.pacer.mtu_bytes q.int_wire_bytes q.pacer.total_bytes
    | .Swift q => .swift q.pacing_timer_payload q.mtu_bytes q.total_bytes q.min_cwnd_q16 q.max_cwnd_packets q.flow_scale_ns
    | .Falcon h => .falcon h.pacing_timer_payload h.mtu_bytes h.total_bytes)

/-- What no call changes of the selective records: the flows of the senders, and the
    flow and the ACK size of each receiver. `none` for a host without the table. -/
def recorded (selective : Option roce_selective.HostSelectiveRoceState) :
    Option (List event.FlowId × List (event.FlowId × U64)) :=
  selective.map fun s =>
    (s.senders.val.map (·.flow), s.receivers.val.map fun r => (r.flow, r.ack_size_bytes))

/-- The receivers of a host. HPCC has those of RoCE. -/
structure Receivers where
  tcp : List image.TcpReceiverState
  roce : List image.RoceReceiverState
  swift : List image.SwiftReceiverState
  falcon : List (event.FlowId × RustTime.falcon.FalconReceiver)

def falconReceivers (s : Option image.SwiftHostReceivers) : List (event.FlowId × falcon.FalconReceiver) :=
  ((s.bind (·.falcon)).map (·.receivers.entries)).getD []

@[simp] theorem falconReceivers_withoutBitmaps (s : Option image.SwiftHostReceivers) :
    falconReceivers (withoutBitmaps s) = falconReceivers s := by
  rcases s with _ | ⟨_, _ | _⟩ <;> rfl

@[simp] theorem swiftRows_withoutBitmaps (s : Option image.SwiftHostReceivers) :
    (withoutBitmaps s).map (·.receivers.val) = s.map (·.receivers.val) := by
  rcases s with _ | ⟨_, _ | _⟩ <;> rfl

def receiversOf (s : image.HostState) : Receivers where
  tcp := (tcpRows s.tcp_receivers).val
  roce := (s.roce_receivers.map (·.val)).getD []
  swift := (s.swift_receivers.map (·.receivers.val)).getD []
  falcon := falconReceivers s.swift_receivers

/-- The three wire sizes, including the lower layers, at a Falcon receiver. -/
def falconReplies (flow : event.FlowId) : List (event.FlowId × U64) :=
  [(flow, 94#u64), (flow, 102#u64), (flow, 134#u64)]

/-- **What no call changes of the receivers**: their flows, the sizes of their replies, and the
    packets of the drain and delayed ACK timers. -/
def Receivers.fixed (r : Receivers) : List (List (event.FlowId × U64)) × List event.PayloadId × List event.PayloadId :=
  ([r.tcp.map fun r => (r.flow, r.ack_size_bytes),
    r.roce.map fun r => (r.flow, r.ack_size_bytes), r.swift.map fun r => (r.flow, r.ack_size_bytes),
    r.falcon.flatMap fun r => falconReplies r.1],
    r.swift.map (·.drain_timer_payload), r.falcon.map (·.2.ack_timer_payload))

/-- What a host has besides its senders: the selective records, the table that finds
    a sender by its flow, the receivers, the stage records and the state of its card. -/
structure Others where
  selective : Option roce_selective.HostSelectiveRoceState
  table : Option stage_index.KeyedList
  receivers : Receivers
  stages : List (Option image.CollectiveStage)
  views : Option (Option stage_index.StageViews)
  /-- The table that finds a TCP receiver by its flow. -/
  heard : Option stage_index.KeyedList
  /-- The counter for the ids of new packets. -/
  next : Nat
  /-- The senders that wait for the card, by class. -/
  waiting : Option Waiting
  /-- The round of the card goes on at one of the senders, or behind the last one. -/
  turns : Bool
  /-- The scoreboards of the senders with a SACK row. -/
  boards : Scores

/-- The two fields of the card. -/
def waitingOf (port : Option image.HostPfcState) : Option Waiting := port.map (·.waiting)

def turnsOf (senders : Nat) (port : Option image.HostPfcState) : Bool := port.all fun link => decide (link.next.val ≤ senders)

theorem waiting_unrecorded (port : Option image.HostPfcState) : waitingOf (unrecorded port) = waitingOf port := by
  rcases port with _ | ⟨_, _, _ | (_ | _ | _), _⟩ <;> rfl

theorem turns_unrecorded (senders : Nat) (port : Option image.HostPfcState) :
    turnsOf senders (unrecorded port) = turnsOf senders port := by
  rcases port with _ | ⟨_, _, _ | (_ | _ | _), _⟩ <;> rfl

def othersOf (k : Kept) : Others :=
  ⟨k.state.roce_selective, k.index.map fun i => i.index.generators_by_flow, receiversOf k.state, k.state.stages.val,
    k.index.map fun i => i.index.stage_views, k.index.map fun i => i.index.receivers_by_flow, k.state.next_payload_seq.val,
    waitingOf k.state.pfc, turnsOf k.state.generators.val.length k.state.pfc, scores k.state.tcp_receivers⟩

def others (x : Rust) : List Others :=
  (states x.hosts).mapIdx fun slot s =>
    ⟨s.roce_selective, (indices x.hosts)[slot]?.map fun i => i.index.generators_by_flow, receiversOf s, s.stages.val,
      (indices x.hosts)[slot]?.map fun i => i.index.stage_views,
      (indices x.hosts)[slot]?.map fun i => i.index.receivers_by_flow, s.next_payload_seq.val,
      waitingOf s.pfc, turnsOf s.generators.val.length s.pfc, scores s.tcp_receivers⟩

/-! ### Stages -/

/-- What no call changes of a stage record: all but the release and the progress. -/
def plannedOf (s : image.CollectiveStage) : image.CollectiveStage :=
  { s with activated := false, dependencies := { s.dependencies with
      inbound_bytes_received := 0#u64, local_completed := 0#u32 } }

/-- The fixed part of the stage records of a host. -/
def planned (stages : List (Option image.CollectiveStage)) : List (Option image.CollectiveStage) :=
  stages.map (·.map plannedOf)

/-- A stage record without its two counters of progress. -/
def uncounted (s : image.CollectiveStage) : image.CollectiveStage :=
  { s with dependencies := { s.dependencies with inbound_bytes_received := 0#u64, local_completed := 0#u32 } }

/-- **A call may count progress in the stage records**, and nothing else of them changes. -/
abbrev Progress (stages stages' : List (Option image.CollectiveStage)) : Prop :=
  stages'.map (·.map uncounted) = stages.map (·.map uncounted)

/-- Equal records. -/
theorem Progress.of {a b : alloc.vec.Vec (Option image.CollectiveStage)} (same : b = a) : Progress a.val b.val := by rw [same]

theorem Progress.planned {l l' : List (Option image.CollectiveStage)} (same : Progress l l') : planned l' = planned l := by
  have both : ∀ l : List (Option image.CollectiveStage),
      HostArm.planned l = (l.map (·.map uncounted)).map (·.map plannedOf) := by
    intro l; simp only [HostArm.planned, List.map_map, Function.comp_def, Option.map_map]; rfl
  rw [both, both, same]

theorem Progress.released {l l' : List (Option image.CollectiveStage)} (same : Progress l l') {i : Nat}
    {s' : image.CollectiveStage} (at' : l'[i]? = some (some s')) :
    ∃ s, l[i]? = some (some s) ∧ s.activated = s'.activated := by
  have here := congrArg (·[i]?) same
  simp only [List.getElem?_map, at', Option.map_some] at here
  obtain ⟨o, was, eq⟩ := Option.map_eq_some_iff.mp here.symm
  cases o with
  | none => cases eq
  | some s =>
    have same : uncounted s = uncounted s' := Option.some.inj eq
    exact ⟨s, was, (congrArg (·.activated) same : (uncounted s).activated = (uncounted s').activated)⟩

/-- The sender waits for its stage and, if it is TCP, has sent nothing. -/
def Unsent (g : image.FlowGeneratorState) : Prop :=
  g.next_emission.status = .Blocked ∧ ∀ t, g.kind = .Tcp t → t.next_sequence.val = 0

/-- A sender with BBR that has data in flight has a timer. -/
def Watched (g : image.FlowGeneratorState) : Prop := ∀ t, g.kind = .Tcp t → t.active_timer = none → t.bytes_in_flight.val = 0

/-- What the start of a TCP sender needs of it: it waits and has sent nothing, or it has BBR and is `Watched`. -/
def AtRest (o : Scores) (g : image.FlowGeneratorState) : Prop :=
  (¬ WithBbr o g.flow → Unsent g) ∧ (WithBbr o g.flow → Watched g)

/-- The step of a sender without BBR. -/
theorem AtRest.plain {o o' : Scores} {g g' : image.FlowGeneratorState} (free : ¬ WithBbr o g.flow) (flow : g'.flow = g.flow)
    (step : Unsent g → Unsent g') (old : AtRest o g) (same : tickersOf o' = tickersOf o := by rfl) : AtRest o' g' := by
  unfold AtRest WithBbr at *
  rw [same, flow]
  exact ⟨fun _ => step (old.1 free), fun on => absurd on free⟩

/-- **A TCP sender whose stage is not released waits and has sent nothing.** `l` and `stages`
    are the two tables of one host. With `Counted` such a sender has no timer either
    (`Unreleased.unarmed`). -/
def Unreleased (o : Scores) (l : List image.FlowGeneratorState) (stages : List (Option image.CollectiveStage)) : Prop :=
  ∀ (i : Nat) (g : image.FlowGeneratorState) (s : image.CollectiveStage) (t : image.TcpGenerator),
    l[i]? = some g → stages[i]? = some (some s) → s.activated = false → g.kind = .Tcp t → AtRest o g

/-- **The host issued the ids that a TCP sender holds.** `nodes` is the number of LPs, and `next` the counter of
    the host for packets. A sender whose first packet waits for its event has reserved the id of this packet, and has
    no timer. Another sender holds the id of its last attempt while data is in flight. A timer carries the id of an
    attempt. The validator checks exactly this. -/
def IdsIssued (nodes next : Nat) (g : image.FlowGeneratorState) : Prop := ∀ t, g.kind = .Tcp t →
  (g.next_emission.status = .Scheduled → g.next_emission.payload.val / nodes < next) ∧
  (g.next_emission.status ≠ .Scheduled → t.bytes_in_flight.val ≠ 0 → t.last_attempt.val / nodes < next) ∧
  ∀ e, t.active_timer = some e → g.next_emission.status ≠ .Scheduled ∧ e.attempt.val / nodes < next

/-- The counter only grows. -/
theorem IdsIssued.later {nodes next next' : Nat} {g : image.FlowGeneratorState} (old : IdsIssued nodes next g)
    (grows : next ≤ next') : IdsIssued nodes next' g := fun t kind =>
  have ⟨first, last, timer⟩ := old t kind
  ⟨fun is => (first is).trans_le grows, fun is some' => (last is some').trans_le grows,
    fun e is => ⟨(timer e is).1, (timer e is).2.trans_le grows⟩⟩

/-- `P` holds for the senders of each host. -/
structure Each (P : List image.FlowGeneratorState → Others → Prop) (x : Rust) : Prop where
  at' : ∀ {slot : Nat} {l o}, (senders x)[slot]? = some l → (others x)[slot]? = some o → P l o

/-! ### Packet boundaries

The validator bounds the size of the packets that a sender still makes. The bound is
right only for packets that start at a multiple of the packet size. -/

/-- `n` bytes are a number of whole packets, or all bytes. -/
def Edge (size total n : Nat) : Prop := n = total ∨ n % size = 0

/-- The MTU and the bytes in all of a sender whose receiver counts bytes. -/
def grid (g : image.FlowGeneratorState) : Option (Nat × Nat) :=
  match g.kind with
  | .Roce r => some (r.pacer.mtu_bytes.val, r.pacer.total_bytes.val)
  | .Hpcc q => some (q.pacer.mtu_bytes.val, q.pacer.total_bytes.val)
  | .Swift q => some (q.mtu_bytes.val, q.total_bytes.val)
  | .Falcon h => some (h.mtu_bytes.val, h.total_bytes.val)
  | _ => none

/-- The first `n` bytes of the flow are whole packets, by the image. A TCP sender may cut
    its bytes anywhere, so there `n` is only at most the number of bytes in all. -/
def Edged (net : image.SimulationImage) (flow : event.FlowId) (n : Nat) : Prop :=
  ∀ s ∈ net.host_states.val, ∀ g ∈ s.generators.val, g.flow = flow →
    (∀ size total, grid g = some (size, total) → Edge size total n) ∧
      ∀ t, g.kind = .Tcp t → n ≤ t.total_bytes.val

/-- `sent` of `total` were sent at least once. A sender that is done has them all
    acknowledged. -/
structure Counts (done : Prop) (sent acked total : Nat) : Prop where
  within : sent ≤ total
  all : done → total ≤ acked

/-- **The timer of a selective pair runs while a packet is in flight**, if the pair has retries
    left. Its timeout is positive. -/
def Timed (r : image.RoceGenerator) (s : roce_selective.RoceSelectiveSenderState) : Prop :=
  0 < r.rto_ns.val ∧
    (s.exhausted = false → (s.active_timer_generation.val ≠ 0 ↔ s.una_ord.val < s.high_ord.val))

/-- **The counters of one sender.** A RoCE sender with a selective record counts
    packets there, and has a timer while one is in flight. The others start each packet at a packet boundary. A RoCE or HPCC
    sender that is done sends nothing, because it never goes below `snd_una`. A sender that waits at the card has data
    left to send. -/
def Counted (selective : Option roce_selective.HostSelectiveRoceState) (g : image.FlowGeneratorState) : Prop :=
  match g.kind with
  -- Falcon counts packets in its separate window, related by FalconProof.Stands.
  | .Constant _ | .Falcon _ => True
  | .Tcp t => Counts (Idle g) t.next_sequence.val t.highest_ack.val t.total_bytes.val ∧
      g.bytes_emitted = t.next_sequence ∧ t.highest_ack.val + t.bytes_in_flight.val = t.next_sequence.val ∧
      0 < t.rto_ns.val ∧
      (∀ timer, t.active_timer = some timer → t.highest_ack.val < t.next_sequence.val ∧ 0 < timer.rto_ns.val) ∧
      TcpProof.Host.Valid t
  | .Roce r => (∀ back, scalar.selective.find_sender_mut selective g.flow = ok (none, back) →
        Counts (Idle g) g.bytes_emitted.val r.snd_una.val r.pacer.total_bytes.val ∧
          Edge r.pacer.mtu_bytes.val r.pacer.total_bytes.val r.snd_una.val ∧
          Edge r.pacer.mtu_bytes.val r.pacer.total_bytes.val r.next_psn.val ∧ r.snd_una.val ≤ r.next_psn.val ∧
            (scalar.card.waits g = ok true → r.next_psn.val < r.pacer.total_bytes.val)) ∧
      ∀ pair back, scalar.selective.find_sender_mut selective g.flow = ok (some pair, back) →
        let s := pair.1
        ∃ total, roce_selective.total_packets r.pacer.mtu_bytes r.pacer.total_bytes = ok total ∧
          Counts (Idle g) s.high_ord.val s.una_ord.val total.val ∧ s.una_ord.val ≤ s.high_ord.val ∧ Timed r s
  | .Hpcc q => Counts (Idle g) g.bytes_emitted.val q.snd_una.val q.pacer.total_bytes.val ∧
      Edge q.pacer.mtu_bytes.val q.pacer.total_bytes.val q.snd_una.val ∧
      Edge q.pacer.mtu_bytes.val q.pacer.total_bytes.val q.next_psn.val ∧ q.snd_una.val ≤ q.next_psn.val ∧
        (scalar.card.waits g = ok true → q.next_psn.val < q.pacer.total_bytes.val)
  | .Swift q => Counts (Idle g) g.bytes_emitted.val q.snd_una.val q.total_bytes.val ∧
      Edge q.mtu_bytes.val q.total_bytes.val q.snd_una.val ∧ Edge q.mtu_bytes.val q.total_bytes.val q.next_psn.val ∧
        (scalar.card.waits g = ok true → q.next_psn.val < q.total_bytes.val)

/-- The table finds a sender of the flow that it is asked for. -/
def Finds (senders : List image.FlowGeneratorState) (table : Option stage_index.KeyedList) : Prop :=
  ∀ {t flow position g}, table = some t → stage_index.KeyedList.first_position t flow = ok (some position) →
    senders[position.val]? = some g → g.flow = flow

/-- **The table of sent TCP segments.** It is in the order of the flows. A recorded segment
    has at least one byte and ends within its flow. A flow with a segment has a sender. -/
structure Segments (net : image.SimulationImage) (table : alloc.collections.btree.map.BTreeMap event.FlowId
    (alloc.collections.btree.map.BTreeMap U64 image.PacketDescriptor alloc.alloc.Global) alloc.alloc.Global) : Prop where
  order : table.entries.Pairwise (·.1.val < ·.1.val)
  within : ∀ e ∈ table.entries, ∀ s ∈ e.2.entries, 1 ≤ s.2.size_bytes.val ∧ Edged net e.1 (s.1.val + s.2.size_bytes.val)
  sender : ∀ e ∈ table.entries, e.2.entries ≠ [] → ∃ h ∈ net.host_states.val, ∃ g ∈ h.generators.val, g.flow = e.1

/-- The table of sent segments has the packet `p`. -/
def SentHas (x : Rust) (p : Nat) : Prop := ∃ e ∈ x.tcp_sent_segments.entries, ∃ s ∈ e.2.entries, s.2.id.val = p

/-- **Each packet of the table is among the segments of one flow, its own**. It is data and has no CE bit. The
    store agrees on the flow. A flow may have a packet twice. -/
structure SentOnce (x : Rust) : Prop where
  own : ∀ e ∈ x.tcp_sent_segments.entries, ∀ s ∈ e.2.entries, s.2.flow = e.1 ∧ s.2.ecn_marked = false ∧ kindOf s.2.kind = .data
  one : ∀ e ∈ x.tcp_sent_segments.entries, ∀ f ∈ x.tcp_sent_segments.entries, ∀ s ∈ e.2.entries, ∀ t ∈ f.2.entries,
    s.2.id = t.2.id → e.1 = f.1
  stored : ∀ e ∈ x.tcp_sent_segments.entries, ∀ s ∈ e.2.entries, ∀ r, packets x s.2.id.val = some r → r.descriptor.flow = e.1

/-- The table finds a TCP receiver of the flow that it is asked for. -/
def HeardAt (receivers : List image.TcpReceiverState) (table : Option stage_index.KeyedList) : Prop :=
  ∀ {t flow position r}, table = some t → stage_index.KeyedList.first_position t flow = ok (some position) →
    receivers[position.val]? = some r → r.flow = flow

/-- The table still finds the receivers, because no receiver changes its flow. -/
theorem HeardAt.kept {l m : List image.TcpReceiverState} {table : Option stage_index.KeyedList} (hears : HeardAt l table)
    (same : m.map (fun r => (r.flow, r.ack_size_bytes)) = l.map fun r => (r.flow, r.ack_size_bytes)) : HeardAt m table := by
  intro t flow position r is found at'
  have there := congrArg (·[position.val]?) same
  simp only [List.getElem?_map, at', Option.map_some] at there
  obtain ⟨r0, old, eq⟩ := Option.map_eq_some_iff.mp there.symm
  exact (congrArg Prod.fst eq).symm.trans (hears is found old)

/-- The stage index of a host agrees with its stage records. `joins` is the table of joins of the image. -/
def Viewing (joins : Slice event.FlowId) (senders : List image.FlowGeneratorState) (o : Others) : Prop :=
  ∀ v, o.views = some v → Viewed joins senders.length o.stages v

/-- The links out of a switch, which of its ports have link control, and what each port can do. -/
def wiresOf (queues : List image.SwitchQueueState) : List (Option event.LinkId × Bool × SwitchArm.Tuning) :=
  queues.map fun q => (q.egress_link, q.pfc.isSome, SwitchArm.tuningOf q)

def wires (states : List image.SwitchState) : List (List (Option event.LinkId × Bool × SwitchArm.Tuning)) :=
  states.map fun s => wiresOf s.queues.val

/-- **Each sender with a SACK row agrees with its scoreboard.** The specification of a step asks for this (`Sack.StepInputs`). A flow has one
    row, and the validator bounds the bytes of the flow. A sender with BBR has a scoreboard too. -/
def Boarded (senders : List image.FlowGeneratorState) (o : Scores) : Prop := ∀ rows, o = some rows →
  (rows.senders.entries.map Prod.fst).Nodup ∧ (∀ g ∈ senders, ∀ s b, g.kind = .Tcp s → (g.flow, b) ∈ rows.senders.entries →
    SackProof.Rep s b (OnSpec.Sack.deadline s) ∧ 2 * s.total_bytes.val + 3 ≤ Usize.max) ∧
  ∀ host, rows.bbr = some host → (host.senders.entries.map Prod.fst).Nodup ∧
    ∀ g ∈ senders, ∀ s row, g.kind = .Tcp s → (g.flow, row) ∈ host.senders.entries →
      ∃ b, (g.flow, b) ∈ rows.senders.entries ∧ BbrCall.Steady g s b

/-- No row of the scoreboards is for the flow. -/
def Unboarded (o : Scores) (flow : event.FlowId) : Prop := ∀ rows b, o = some rows → (flow, b) ∉ rows.senders.entries

/-- A call keeps the agreement if it writes no scoreboard, and no TCP sender with one. -/
theorem Boarded.kept {l l' : List image.FlowGeneratorState} {o o' : Scores} (old : Boarded l o) (same : o' = o)
    (fixed : l'.map fixedOf = l.map fixedOf)
    (each : ∀ (i : Nat) (g g' : image.FlowGeneratorState), l[i]? = some g → l'[i]? = some g' → ∀ t, g.kind = .Tcp t →
      (g'.kind = g.kind ∧ g'.next_emission = g.next_emission) ∨ Unboarded o g.flow) : Boarded l' o' := by
  subst same
  intro rows is
  obtain ⟨alone, agree, paced⟩ := old rows is
  -- Each TCP sender was there before.
  have back : ∀ g' ∈ l', ∀ s, g'.kind = .Tcp s → ∃ g ∈ l, g.flow = g'.flow ∧ (∃ t, g.kind = .Tcp t) ∧
      ((g.kind = .Tcp s ∧ g'.next_emission = g.next_emission) ∨ Unboarded (some rows) g'.flow) := by
    intro g' inside s kind
    obtain ⟨i, at'⟩ := List.mem_iff_getElem?.mp inside
    have there := congrArg (·[i]?) fixed
    simp only [List.getElem?_map, at', Option.map_some] at there
    obtain ⟨g, before, eq⟩ := Option.map_eq_some_iff.mp there.symm
    have flow : g.flow = g'.flow := congrArg Prod.fst eq
    have kinds := congrArg Prod.snd eq
    simp only [fixedOf, kind] at kinds
    cases was : g.kind <;> rw [was] at kinds <;> try cases kinds
    rename_i t
    refine ⟨g, List.mem_of_getElem? before, flow, ⟨t, was⟩, ?_⟩
    rcases each i g g' before at' t was with keeps | none'
    · exact .inl ⟨keeps.1.symm.trans kind, keeps.2⟩
    · exact .inr (is ▸ flow ▸ none')
  refine ⟨alone, fun g' inside s b kind row => ?_, fun host has => ⟨(paced host has).1, fun g' inside s row kind mem => ?_⟩⟩
  · obtain ⟨g, before, flow, -, ⟨same, -⟩ | none'⟩ := back g' inside s kind
    · exact agree g before s b same (flow ▸ row)
    · exact absurd row (none' rows b rfl)
  · obtain ⟨g, before, flow, ⟨t, was⟩, ⟨same, next⟩ | none'⟩ := back g' inside s kind
    · obtain ⟨b, own, steady⟩ := (paced host has).2 g before s row same (flow ▸ mem)
      exact ⟨b, flow ▸ own, steady.kept, steady.calm, next ▸ steady.first⟩
    · obtain ⟨b, own, -⟩ := (paced host has).2 g before t row was (flow ▸ mem)
      exact absurd (flow ▸ own) (none' rows b rfl)

/-- **What a state of the run says besides its rows.** `net` is the run's image. The
    fields `fixed` to `switches` are parts that no call changes. A call that writes a
    sender or a receiver owes `Renewed`. -/
structure Still (net : image.SimulationImage) (x : Rust) : Prop where
  image : x.image = net
  choosing : Choosing x
  sprays : x.spray.isSome = net.spray.isSome
  resting : Resting (net.host_states.val.map fun s => s.generators.val) (senders x)
  /-- A sender that is done has all its data acknowledged. -/
  counted : Each (fun l o => ∀ g ∈ l, Counted o.selective g) x
  /-- A RoCE or HPCC receiver expects a packet boundary. -/
  received : Each (fun _ o => ∀ r ∈ o.receivers.roce, Edged net r.flow r.expected_psn.val) x
  fixed : (senders x).map (·.map fixedOf) = net.host_states.val.map fun s => s.generators.val.map fixedOf
  records : (others x).map (recorded ·.selective) = net.host_states.val.map fun s => recorded s.roce_selective
  replies : (others x).map (·.receivers.fixed) = net.host_states.val.map fun s => (receiversOf s).fixed
  planned : (others x).map (HostArm.planned ·.stages) = net.host_states.val.map fun s => HostArm.planned s.stages.val
  /-- The senders with BBR and the packets of their departure events. -/
  tickers : (others x).map (tickersOf ·.boards) = net.host_states.val.map fun s => tickersOf (scores s.tcp_receivers)
  /-- A plain host never acquires a SACK table, even when a sender or receiver changes. -/
  sacks : (others x).map (·.boards.isSome) = net.host_states.val.map fun s => (scores s.tcp_receivers).isSome
  unreleased : Each (fun l o => Unreleased o.boards l o.stages) x
  finds : Each (fun l o => Finds l o.table) x
  /-- The stage index of each host agrees with its stage records. -/
  indexed : Each (Viewing net.stage_joins.deref) x
  /-- The index of each host finds its TCP receivers. -/
  heard : Each (fun _ o => HeardAt o.receivers.tcp o.heard) x
  flag : x.has_selective_roce = net.host_states.val.any (·.roce_selective.isSome)
  switches : wires x.switch_states.val = wires net.switch_states.val
  sent : Segments net x.tcp_sent_segments
  form : (tabled x.hosts).1 = true
  /-- The store answers with the places and the delay tables of the Swift pairs of the image. -/
  lists : Lists net.host_states.val x.hosts
  /-- Each host issued the ids that its TCP senders hold. -/
  issued : Each (fun l o => ∀ g ∈ l, IdsIssued net.nodes.val.length o.next g) x
  /-- No sender is lost at the card of a host. -/
  attended : Each (fun l o => Attended net l o.waiting ∧ o.turns = true) x
  /-- The scoreboards of each host agree with its TCP senders. -/
  boarded : Each (fun l o => Boarded l o.boards) x

/-- In a run the card of each host is in order. -/
theorem Still.orderly {net : image.SimulationImage} {x : Rust} (still : Still net x) {slot : Nat} {s : image.HostState}
    (here : (states x.hosts)[slot]? = some s) : ∀ link, s.pfc = some link → Orderly link s.generators.val.length := by
  intro link port
  obtain ⟨old, turns⟩ := still.attended.at' (slot := slot) (l := s.generators.val)
    (by rw [senders, List.getElem?_map, here]; rfl) (by rw [others, List.getElem?_mapIdx, here]; rfl)
  simp only [waitingOf, turnsOf, port, Option.map_some, Option.all_some, decide_eq_true_eq] at old turns
  refine ⟨old.1, fun k p waits => ?_, turns⟩
  obtain ⟨g, at', _⟩ := (old.2 k p).mp (by simpa [card] using waits)
  exact (List.getElem?_eq_some_iff.mp at').1

/-- **The call changes no sender and no receiver**, and nothing else that `Still` reads. -/
structure Quiet (x y : Rust) : Prop where
  senders : senders y = senders x
  others : others y = others x
  switches : wires y.switch_states.val = wires x.switch_states.val
  calm : Calm x y

theorem Quiet.of_hosts {x y : Rust} (same : y.hosts = x.hosts)
    (switches : wires y.switch_states.val = wires x.switch_states.val) (calm : Calm x y) : Quiet x y :=
  ⟨by unfold HostArm.senders; rw [same], by unfold HostArm.others; rw [same], switches, calm⟩

/-- The rows of the switches show their links. -/
theorem wires_rows (bits : SentBits) (hosts : Rust → List (Row H)) (x : Rust) :
    wires x.switch_states.val = ((storage bits hosts).rows x .switch).map fun R => wiresOf (SwitchArm.Kept.queues R.rest) := by
  refine List.ext_getElem? fun j => ?_
  have at' : ((storage bits hosts).rows x .switch)[j]? = x.switch_states.val[j]?.map
      (SwitchArm.row bits x.switch_queue_bytes x.switch_pfc_orders x.image j) := List.getElem?_mapIdx
  rw [List.getElem?_map, at', wires, List.getElem?_map]
  refine Eq.trans ?_ (Option.map_map (g := SwitchArm.row bits x.switch_queue_bytes x.switch_pfc_orders x.image j)
    (h := fun R : Row SwitchArm.Kept => wiresOf R.rest.queues) (x := x.switch_states.val[j]?)).symm
  refine congrFun (congrArg Option.map (funext fun s => ?_)) _
  simp only [Function.comp, SwitchArm.row, wiresOf, List.map_map]
  refine List.map_congr_left fun q _ => ?_
  simp only [Function.comp, SwitchArm.tuningOf_erase]
  simp only [SwitchArm.erase, SwitchArm.unrecorded_isSome]

/-- Every switch keeps its row, or one row changes and keeps its links. -/
theorem switches_kept {bits : SentBits} {hosts : Rust → List (Row H)} {x y : Rust}
    (rows : (storage bits hosts).rows y .switch = (storage bits hosts).rows x .switch ∨
      ∃ slot R N, (storage bits hosts).rows y .switch = ((storage bits hosts).rows x .switch).set slot N ∧
        ((storage bits hosts).rows x .switch)[slot]? = some R ∧
        wiresOf (SwitchArm.Kept.queues N.rest) = wiresOf (SwitchArm.Kept.queues R.rest)) :
    wires y.switch_states.val = wires x.switch_states.val := by
  rw [wires_rows bits hosts, wires_rows bits hosts]
  rcases rows with same | ⟨slot, R, N, same, old, keeps⟩ <;> rw [same]
  refine List.ext_getElem? fun j => ?_
  rw [List.getElem?_map, List.getElem?_map, List.getElem?_set]
  split
  · next hit =>
    subst hit
    split
    · rw [old]; exact congrArg some keeps
    · next out => exact absurd (List.getElem?_eq_some_iff.mp old).1 out
  · rfl

theorem others_rows (bits : SentBits) (x : Rust) : others x = (hosts bits x).map fun R => othersOf R.rest := by
  unfold others hosts
  refine List.ext_getElem? fun j => ?_
  simp only [List.getElem?_map, List.getElem?_mapIdx, Option.map_map]
  refine congrFun (congrArg Option.map (funext fun s => ?_)) _
  simp only [Function.comp, othersOf, row, erase, waiting_unrecorded, turns_unrecorded, scores_withoutOptions,
    receiversOf, tcpRows_withoutOptions, swiftRows_withoutBitmaps, falconReceivers_withoutBitmaps]

/-- The fact for one host row. -/
theorem Each.row {P} {bits : SentBits} {x : Rust} (each : Each P x) {slot : Nat} {R : Row Kept}
    (at' : (hosts bits x)[slot]? = some R) :
    P R.rest.state.generators.val (othersOf R.rest) :=
  each.at' (by rw [senders_rows bits, List.getElem?_map, at']; rfl) (by rw [others_rows bits, List.getElem?_map, at']; rfl)

/-- A call that writes one host row owes the fact for that row. -/
theorem Each.set {P} {bits : SentBits} {x y : Rust} (each : Each P x) {slot : Nat} {N : Row Kept}
    (own : hosts bits y = (hosts bits x).set slot N)
    (one : P N.rest.state.generators.val (othersOf N.rest)) : Each P y := by
  refine ⟨fun {slot' l o} at' other => ?_⟩
  rw [senders_rows bits, own, List.getElem?_map] at at'
  rw [others_rows bits, own, List.getElem?_map] at other
  obtain ⟨R, now, rfl⟩ := Option.map_eq_some_iff.mp at'
  rw [now] at other
  obtain rfl := Option.some.inj other
  by_cases eq : slot = slot'
  · subst eq
    obtain ⟨_, rfl⟩ := List.getElem?_eq_some_iff.mp now
    simpa using one
  · rw [List.getElem?_set_ne eq] at now
    exact each.row now

/-- A new entry that looks like the old one changes no view of the table. -/
theorem set_view {A B : Type} {l : List A} {slot : Nat} {a b : A} (old : l[slot]? = some a) (f : A → B)
    (same : f b = f a) : (l.set slot b).map f = l.map f := by
  rw [List.map_set, same]
  refine List.ext_getElem? fun j => ?_
  rw [List.getElem?_set]
  split
  · next hit =>
    subst hit
    split
    · rw [List.getElem?_map, old]; rfl
    · next out => exact absurd (List.getElem?_eq_some_iff.mp old).1 (by simpa using out)
  · rfl

/-- A call that writes one sender keeps the agreement, if this is no TCP sender with a scoreboard. -/
theorem Boarded.write {l : List image.FlowGeneratorState} {o : Scores} (old : Boarded l o) {i : Nat} {g g' : image.FlowGeneratorState}
    (at' : l[i]? = some g) (fixed : fixedOf g' = fixedOf g)
    (free : ∀ t, g.kind = .Tcp t → (g'.kind = g.kind ∧ g'.next_emission = g.next_emission) ∨ Unboarded o g.flow) : Boarded (l.set i g') o := by
  obtain ⟨inside, here⟩ := List.getElem?_eq_some_iff.mp at'
  refine old.kept rfl (set_view at' _ fixed) fun j k k' was now t kind => ?_
  by_cases eq : i = j
  · subst eq
    obtain rfl := Option.some.inj (at'.symm.trans was)
    rw [List.getElem?_set_self inside] at now
    obtain rfl := Option.some.inj now
    exact free t kind
  · rw [List.getElem?_set_ne eq] at now
    obtain rfl := Option.some.inj (was.symm.trans now)
    exact .inl ⟨rfl, rfl⟩

/-- A sender of the host that is done stays at its place, with its flow, and is done. -/
def Rests (before after : Kept) : Prop :=
  ∀ (i : Nat) (g : image.FlowGeneratorState), before.state.generators.val[i]? = some g → Idle g →
    ∃ g' : image.FlowGeneratorState, after.state.generators.val[i]? = some g' ∧ g'.flow = g.flow ∧ Idle g'

/-- Progress releases no stage. -/
theorem Unreleased.progress {o : Scores} {l : List image.FlowGeneratorState} {stages stages' : List (Option image.CollectiveStage)}
    (old : Unreleased o l stages) (same : Progress stages stages') : Unreleased o l stages' := by
  intro i g s t at' stage off is
  obtain ⟨s0, was, eq⟩ := same.released stage
  exact old i g s0 t at' was (eq.trans off) is

/-- The fact names only which senders have BBR. -/
theorem Unreleased.tickers {o o' : Scores} {l : List image.FlowGeneratorState} {stages : List (Option image.CollectiveStage)}
    (old : Unreleased o l stages) (same : tickersOf o' = tickersOf o) : Unreleased o' l stages := by
  unfold Unreleased AtRest WithBbr at *; rw [same]; exact old

/-- A TCP sender at rest is still after the call. -/
def Waits (o : Scores) (l l' : List image.FlowGeneratorState) : Prop :=
  ∀ (i : Nat) (g g' : image.FlowGeneratorState), l[i]? = some g → l'[i]? = some g' → (∃ t, g.kind = .Tcp t) →
    AtRest o g → AtRest o g'

theorem Unreleased.waits {o : Scores} {l l' : List image.FlowGeneratorState} {stages : List (Option image.CollectiveStage)}
    (old : Unreleased o l stages) (fixed : l'.map fixedOf = l.map fixedOf) (waits : Waits o l l') :
    Unreleased o l' stages := by
  intro i g' s t' at' stage off is
  have there := congrArg (·[i]?) fixed
  simp only [List.getElem?_map, at', Option.map_some] at there
  obtain ⟨g, before, eq⟩ := Option.map_eq_some_iff.mp there.symm
  have eq := congrArg Prod.snd eq
  simp only [fixedOf, is] at eq
  cases kind : g.kind <;> rw [kind] at eq <;> try cases eq
  rename_i t
  exact waits i g g' before at' ⟨t, kind⟩ (old i g s t before stage off kind)

/-- **What a call owes for one TCP sender**: a sender at rest still is, and the ids of the
    sender are of the host's counter, which goes from `next` to `next'`. -/
def TcpKept (o : Scores) (nodes next next' : Nat) (g g' : image.FlowGeneratorState) : Prop :=
  (AtRest o g → AtRest o g') ∧ (next ≤ next' → IdsIssued nodes next g → IdsIssued nodes next' g')

theorem TcpKept.same {o : Scores} {nodes next next' : Nat} {g : image.FlowGeneratorState} : TcpKept o nodes next next' g g :=
  ⟨id, fun grows old => old.later grows⟩

/-- A call that writes neither the state of the transport nor the next departure. -/
theorem TcpKept.alike {o : Scores} {nodes next next' : Nat} {g g' : image.FlowGeneratorState} (flow : g'.flow = g.flow) (kind : g'.kind = g.kind)
    (emission : g'.next_emission = g.next_emission) : TcpKept o nodes next next' g g' := by
  unfold TcpKept AtRest Unsent Watched IdsIssued
  rw [flow, kind, emission]
  exact ⟨id, fun grows old => IdsIssued.later old grows⟩

/-- A step of a sender without BBR. -/
theorem TcpKept.plain {o : Scores} {nodes next next' : Nat} {g g' : image.FlowGeneratorState} (off : ¬ WithBbr o g.flow) (flow : g'.flow = g.flow)
    (waits : Unsent g → Unsent g') (ids : next ≤ next' → IdsIssued nodes next g → IdsIssued nodes next' g') : TcpKept o nodes next next' g g' :=
  ⟨fun old => ⟨fun _ => waits (old.1 off), fun on => absurd (flow ▸ on) off⟩, ids⟩

/-- A step of a sender with BBR. -/
theorem TcpKept.paced {o : Scores} {nodes next next' : Nat} {g g' : image.FlowGeneratorState} (on : WithBbr o g.flow) (flow : g'.flow = g.flow)
    (calm : Watched g') (ids : next ≤ next' → IdsIssued nodes next g → IdsIssued nodes next' g') : TcpKept o nodes next next' g g' :=
  ⟨fun _ => ⟨fun off => absurd on (flow ▸ off), fun _ => calm⟩, ids⟩

/-- Every TCP sender of the host keeps this. -/
def TcpKeeps (o : Scores) (nodes next next' : Nat) (l l' : List image.FlowGeneratorState) : Prop :=
  ∀ (i : Nat) (g g' : image.FlowGeneratorState), l[i]? = some g → l'[i]? = some g' → (∃ t, g.kind = .Tcp t) →
    TcpKept o nodes next next' g g'

/-- No sender changes. -/
theorem TcpKeeps.same {o : Scores} {nodes next next' : Nat} {l : List image.FlowGeneratorState} : TcpKeeps o nodes next next' l l :=
  fun _ _ _ at' now _ => Option.some.inj (at'.symm.trans now) ▸ .same

theorem TcpKeeps.waits {o : Scores} {nodes next next' : Nat} {l l' : List image.FlowGeneratorState} (keeps : TcpKeeps o nodes next next' l l') :
    Waits o l l' := fun i g g' at' now tcp => (keeps i g g' at' now tcp).1

theorem TcpKeeps.issued {o : Scores} {nodes next next' : Nat} {l l' : List image.FlowGeneratorState} (keeps : TcpKeeps o nodes next next' l l')
    (fixed : l'.map fixedOf = l.map fixedOf) (grows : next ≤ next') (old : ∀ g ∈ l, IdsIssued nodes next g) :
    ∀ g ∈ l', IdsIssued nodes next' g := by
  intro g' inside t' is
  obtain ⟨i, at'⟩ := List.mem_iff_getElem?.mp inside
  have there := congrArg (·[i]?) fixed
  simp only [List.getElem?_map, at', Option.map_some] at there
  obtain ⟨g, before, eq⟩ := Option.map_eq_some_iff.mp there.symm
  have eq := congrArg Prod.snd eq
  simp only [fixedOf, is] at eq
  cases kind : g.kind <;> rw [kind] at eq <;> try cases eq
  rename_i t
  exact (keeps i g g' before at' ⟨t, kind⟩).2 grows (old g (List.mem_of_getElem? before)) t' is

/-- **What a call owes for the index of its host**: if it keeps the number of senders, it keeps the agreement of
    the stage index, and it does not write the table of the receivers. -/
abbrev Agreeing (before after : Kept) : Prop :=
  (after.state.generators.val.length = before.state.generators.val.length → ∀ joins,
    Viewing joins before.state.generators.val (othersOf before) → Viewing joins after.state.generators.val (othersOf after)) ∧
  (othersOf after).heard = (othersOf before).heard

/-- A call that writes neither a stage record nor the tables and the set of the index. -/
theorem Agreeing.still {before after : Kept} (stages : after.state.stages.val = before.state.stages.val)
    (views : (othersOf after).views = (othersOf before).views)
    (heard : (othersOf after).heard = (othersOf before).heard := by rfl) : Agreeing before after := by
  refine ⟨?_, heard⟩
  intro count joins old v is
  change Viewed joins after.state.generators.val.length after.state.stages.val v
  rw [count, stages]
  exact old v (views ▸ is)

/-- **What a call owes for the card of its host.** -/
def Carded (before after : Kept) : Prop :=
  let old := othersOf before
  let new := othersOf after
  Attended before.net before.state.generators.val old.waiting → old.turns = true →
    Attended before.net after.state.generators.val new.waiting ∧ new.turns = true

/-- A call that leaves the card alone, and no sender looks different to it. -/
theorem Carded.still {before after : Kept} (same : after.state.generators.val.map standing = before.state.generators.val.map standing)
    (port : waitingOf after.state.pfc = waitingOf before.state.pfc)
    (turns : ∀ n, turnsOf n before.state.pfc = true → turnsOf n after.state.pfc = true) : Carded before after := by
  intro old round
  refine ⟨?_, ?_⟩
  · change Attended _ _ (waitingOf after.state.pfc)
    rw [port]; exact old.same same
  · change turnsOf after.state.generators.val.length _ = true
    rw [show after.state.generators.val.length = before.state.generators.val.length by simpa using congrArg List.length same]
    exact turns _ round

/-- Only a queue pair has a place at the card, so a source of another kind stands there as before. -/
theorem standing_plain {g g' : image.FlowGeneratorState} (fixed : fixedOf g' = fixedOf g) (plain : grid g = none) :
    standing g' = standing g := by
  have flow := congrArg Prod.fst fixed
  have same := congrArg Prod.snd fixed
  simp only [fixedOf] at flow same
  unfold standing scalar.card.waits
  unfold grid at plain
  rw [flow]
  cases kind : g.kind <;> rw [kind] at same plain <;> first
    | (cases plain; done)
    | (cases kind' : g'.kind <;> rw [kind'] at same <;> first | rfl | (cases same; done) | simp at same)

/-- **What a call owes that writes the senders or the receivers of a host.** -/
structure Renewed (before after : Kept) : Prop where
  rests : Rests before after
  counted : (∀ g ∈ before.state.generators.val, Counted before.state.roce_selective g) →
    ∀ g ∈ after.state.generators.val, Counted after.state.roce_selective g
  fixed : after.state.generators.val.map fixedOf = before.state.generators.val.map fixedOf
  records : recorded after.state.roce_selective = recorded before.state.roce_selective
  planned : HostArm.planned after.state.stages.val = HostArm.planned before.state.stages.val
  /-- The senders with BBR and their departure events stay. -/
  tickers : tickersOf (scores after.state.tcp_receivers) = tickersOf (scores before.state.tcp_receivers)
  sacks : (scores after.state.tcp_receivers).isSome = (scores before.state.tcp_receivers).isSome
  unreleased : Unreleased (scores before.state.tcp_receivers) before.state.generators.val before.state.stages.val →
    Unreleased (scores after.state.tcp_receivers) after.state.generators.val after.state.stages.val
  /-- The set of stages that wait for a release may change, the table of the senders not. -/
  table : (othersOf after).table = (othersOf before).table
  indexed : Agreeing before after
  received : (∀ r ∈ (receiversOf before.state).roce, Edged before.net r.flow r.expected_psn.val) →
    ∀ r ∈ (receiversOf after.state).roce, Edged before.net r.flow r.expected_psn.val
  replies : (receiversOf after.state).fixed = (receiversOf before.state).fixed
  /-- The host issued the ids that its TCP senders hold, if its counter only grows. -/
  issued : before.payloads ≤ after.payloads → (∀ g ∈ before.state.generators.val, IdsIssued before.net.nodes.val.length before.payloads g) →
    ∀ g ∈ after.state.generators.val, IdsIssued before.net.nodes.val.length after.payloads g
  /-- The card loses no sender. -/
  attended : Carded before after
  /-- The scoreboards still agree with the TCP senders. -/
  boarded : Boarded before.state.generators.val (scores before.state.tcp_receivers) →
    Boarded after.state.generators.val (scores after.state.tcp_receivers)

/-- A call that writes no receiver owes the first four parts, and `TcpKept` for each TCP
    sender. It may count progress in the stage records. -/
theorem Renewed.sends {before after : Kept} (rests : Rests before after)
    (counted : (∀ g ∈ before.state.generators.val, Counted before.state.roce_selective g) →
      ∀ g ∈ after.state.generators.val, Counted after.state.roce_selective g)
    (fixed : after.state.generators.val.map fixedOf = before.state.generators.val.map fixedOf)
    (records : recorded after.state.roce_selective = recorded before.state.roce_selective)
    (index : (othersOf after).table = (othersOf before).table) (same : receiversOf after.state = receiversOf before.state)
    (keeps : TcpKeeps (scores before.state.tcp_receivers) before.net.nodes.val.length before.payloads after.payloads before.state.generators.val after.state.generators.val)
    (card : Carded before after)
    (boarded : Boarded before.state.generators.val (scores before.state.tcp_receivers) →
      Boarded after.state.generators.val (scores after.state.tcp_receivers))
    (stages : Progress before.state.stages.val after.state.stages.val := by rfl)
    (indexed : Agreeing before after := by exact .still rfl rfl)
    (tickers : tickersOf (scores after.state.tcp_receivers) = tickersOf (scores before.state.tcp_receivers) := by rfl)
    (sacks : (scores after.state.tcp_receivers).isSome = (scores before.state.tcp_receivers).isSome := by rfl) : Renewed before after :=
  ⟨rests, counted, fixed, records, stages.planned, tickers, sacks, fun old => ((old.waits fixed keeps.waits).progress stages).tickers tickers, index, indexed, by rw [same]; exact id, by rw [same],
    keeps.issued fixed, card, boarded⟩

/-- A call that writes no sender owes the last two. -/
theorem Renewed.receives {before after : Kept} (senders : after.state.generators = before.state.generators)
    (selective : after.state.roce_selective = before.state.roce_selective)
    (index : (othersOf after).table = (othersOf before).table)
    (received : (∀ r ∈ (receiversOf before.state).roce, Edged before.net r.flow r.expected_psn.val) →
      ∀ r ∈ (receiversOf after.state).roce, Edged before.net r.flow r.expected_psn.val)
    (replies : (receiversOf after.state).fixed = (receiversOf before.state).fixed)
    (card : Carded before after) (boards : scores after.state.tcp_receivers = scores before.state.tcp_receivers)
    (stages : Progress before.state.stages.val after.state.stages.val := by rfl)
    (indexed : Agreeing before after := by exact .still rfl rfl) : Renewed before after where
  rests _ g there idle := ⟨g, senders ▸ there, rfl, idle⟩
  counted all := by rw [senders, selective]; exact all
  fixed := by rw [senders]
  records := by rw [selective]
  planned := stages.planned
  tickers := by rw [boards]
  sacks := by rw [boards]
  unreleased := by rw [senders, boards]; exact fun old => old.progress stages
  table := index
  indexed := indexed
  received := received
  replies := replies
  issued grows := by rw [senders]; exact fun old g inside => (old g inside).later grows
  attended := card
  boarded := by rw [senders, boards]; exact id

/-- The table still finds the flows, because no flow changes its place. -/
theorem Finds.kept {l m : List image.FlowGeneratorState} {table : Option stage_index.KeyedList} (finds : Finds l table)
    (same : m.map fixedOf = l.map fixedOf) : Finds m table := by
  intro t flow position g is found at'
  have there := congrArg (·[position.val]?) same
  simp only [List.getElem?_map, at', Option.map_some] at there
  obtain ⟨g0, old, eq⟩ := Option.map_eq_some_iff.mp there.symm
  exact (congrArg Prod.fst eq).symm.trans (finds is found old)

/-- **A call that writes one host keeps `Still`.** -/
theorem Still.set {net : image.SimulationImage} {bits : SentBits} {x y : Rust} {slot : Nat} {R N : Row Kept}
    (still : Still net x) (same : y.image = x.image) (paths : AddsPaths x y)
    (old : (hosts bits x)[slot]? = some R) (own : hosts bits y = (hosts bits x).set slot N)
    (renewed : Renewed R.rest N.rest) (grows : R.rest.payloads ≤ N.rest.payloads) (flag : y.has_selective_roce = x.has_selective_roce)
    (form : tabled y.hosts = tabled x.hosts)
    (switches : wires y.switch_states.val = wires x.switch_states.val)
    (sent : Segments net y.tcp_sent_segments) : Still net y where
  image := same.trans still.image
  choosing := paths.choosing still.choosing
  sprays := paths.sprays.trans still.sprays
  resting := by
    rw [senders_rows bits, own, List.map_set, ← senders_rows bits]
    exact Resting.set still.resting (by rw [senders_rows bits, List.getElem?_map, old]; rfl) renewed.rests
  counted := still.counted.set own (renewed.counted (still.counted.row old))
  received := still.received.set own (by
    have onNet : R.rest.net = net := by
      rw [hosts, List.getElem?_mapIdx] at old
      obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.mp old
      exact still.image
    have := renewed.received
    rw [onNet] at this
    exact this (still.received.row old))
  fixed := by
    rw [← still.fixed, senders_rows bits, senders_rows bits, own, List.map_map, List.map_map]
    exact set_view old _ renewed.fixed
  records := by
    rw [← still.records, others_rows bits, others_rows bits, own, List.map_map, List.map_map]
    exact set_view old _ renewed.records
  replies := by
    rw [← still.replies, others_rows bits, others_rows bits, own, List.map_map, List.map_map]
    exact set_view old _ renewed.replies
  planned := by
    rw [← still.planned, others_rows bits, others_rows bits, own, List.map_map, List.map_map]
    exact set_view old _ renewed.planned
  tickers := by
    rw [← still.tickers, others_rows bits, others_rows bits, own, List.map_map, List.map_map]
    exact set_view old _ renewed.tickers
  sacks := by
    rw [← still.sacks, others_rows bits, others_rows bits, own, List.map_map, List.map_map]
    exact set_view old _ renewed.sacks
  unreleased := still.unreleased.set own (renewed.unreleased (still.unreleased.row old))
  finds := still.finds.set own (by rw [renewed.table]; exact Finds.kept (still.finds.row old) renewed.fixed)
  heard := still.heard.set own (by
    rw [renewed.indexed.2]; exact HeardAt.kept (still.heard.row old) (List.cons.inj (Prod.mk.inj renewed.replies).1).1)
  indexed := still.indexed.set own (renewed.indexed.1 (by simpa using congrArg List.length renewed.fixed) _ (still.indexed.row old))
  flag := flag.trans still.flag
  switches := switches.trans still.switches
  sent := sent
  form := (congrArg Prod.fst form).trans still.form
  lists := still.lists.same form
  issued := still.issued.set own (by
    have onNet : R.rest.net = net := by
      rw [hosts, List.getElem?_mapIdx] at old
      obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.mp old
      exact still.image
    have := renewed.issued grows
    rw [onNet] at this
    exact this (still.issued.row old))
  attended := still.attended.set own (by
    have onNet : R.rest.net = net := by
      rw [hosts, List.getElem?_mapIdx] at old
      obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.mp old
      exact still.image
    have := renewed.attended
    unfold Carded at this
    rw [onNet] at this
    exact this (still.attended.row old).1 (still.attended.row old).2)
  boarded := still.boarded.set own (renewed.boarded (still.boarded.row old))

/-- **A call that changes no sender keeps `Still`.** -/
theorem Still.quiet {net : image.SimulationImage} {x y : Rust} (still : Still net x) (same : y.image = x.image)
    (paths : AddsPaths x y) (quiet : Quiet x y) : Still net y where
  image := same.trans still.image
  choosing := paths.choosing still.choosing
  sprays := paths.sprays.trans still.sprays
  resting := quiet.senders ▸ still.resting
  counted := ⟨fun at' other => still.counted.at' (quiet.senders ▸ at') (quiet.others ▸ other)⟩
  fixed := quiet.senders ▸ still.fixed
  records := quiet.others ▸ still.records
  tickers := quiet.others ▸ still.tickers
  sacks := quiet.others ▸ still.sacks
  received := ⟨fun at' other => still.received.at' (quiet.senders ▸ at') (quiet.others ▸ other)⟩
  replies := quiet.others ▸ still.replies
  planned := quiet.others ▸ still.planned
  unreleased := ⟨fun at' other => still.unreleased.at' (quiet.senders ▸ at') (quiet.others ▸ other)⟩
  finds := ⟨fun at' other => still.finds.at' (quiet.senders ▸ at') (quiet.others ▸ other)⟩
  indexed := ⟨fun at' other => still.indexed.at' (quiet.senders ▸ at') (quiet.others ▸ other)⟩
  heard := ⟨fun at' other => still.heard.at' (quiet.senders ▸ at') (quiet.others ▸ other)⟩
  flag := quiet.calm.flag.trans still.flag
  switches := quiet.switches.trans still.switches
  sent := quiet.calm.ledger ▸ still.sent
  form := (congrArg Prod.fst quiet.calm.form).trans still.form
  lists := still.lists.same quiet.calm.form
  issued := ⟨fun at' other => still.issued.at' (quiet.senders ▸ at') (quiet.others ▸ other)⟩
  attended := ⟨fun at' other => still.attended.at' (quiet.senders ▸ at') (quiet.others ▸ other)⟩
  boarded := ⟨fun at' other => still.boarded.at' (quiet.senders ▸ at') (quiet.others ▸ other)⟩

/-- Without the flag no host has a selective record. -/
theorem Still.plain {net : image.SimulationImage} {x : Rust} (still : Still net x)
    (off : x.has_selective_roce = false) : ∀ s ∈ states x.hosts, s.roce_selective = none := by
  intro s mem
  obtain ⟨slot, inside, rfl⟩ := List.getElem_of_mem mem
  have here : recorded (states x.hosts)[slot].roce_selective ∈ (others x).map (recorded ·.selective) :=
    List.mem_map_of_mem (List.mem_mapIdx.mpr ⟨slot, inside, rfl⟩)
  rw [still.records] at here
  obtain ⟨t, there, eq⟩ := List.mem_map.mp here
  have none' : t.roce_selective = none := by
    have := List.any_eq_false.mp (still.flag.symm.trans off) t there
    simpa using this
  rw [none'] at eq
  exact Option.map_eq_none_iff.mp eq.symm

/-- The state tables have as many rows as the image. -/
theorem Still.lengths {net : image.SimulationImage} {x : Rust} (still : Still net x) :
    (states x.hosts).length = net.host_states.val.length ∧
      x.switch_states.val.length = net.switch_states.val.length := by
  refine ⟨?_, by simpa [wires] using congrArg List.length still.switches⟩
  have := congrArg List.length still.fixed
  simpa [senders] using this

/-- The search of an arm reads this table. -/
theorem first_position_of {i next : stage_index.HostStageIndex} {flow : event.FlowId} {position : Option Usize}
    (found : stage_index.HostStageIndex.first_generator i flow = ok (position, next)) :
    stage_index.KeyedList.first_position i.generators_by_flow flow = ok position := by
  unfold stage_index.HostStageIndex.first_generator at found
  obtain ⟨first, read, found⟩ := success_bind found
  obtain ⟨_, _, found⟩ := success_bind found
  cases ok_injective found
  exact read

/-- A call that writes one host row and keeps its senders and receivers. -/
theorem senders_kept {bits : SentBits} {x y : Rust} {slot : Nat} {R N : Row Kept}
    (old : (hosts bits x)[slot]? = some R) (own : hosts bits y = (hosts bits x).set slot N)
    (same : N.rest.state.generators = R.rest.state.generators ∧ othersOf N.rest = othersOf R.rest)
    (switches : wires y.switch_states.val = wires x.switch_states.val) (calm : Calm x y) : Quiet x y where
  senders := by rw [senders_rows bits, senders_rows bits, own]; exact set_view old _ (by rw [same.1])
  others := by rw [others_rows bits, others_rows bits, own]; exact set_view old _ same.2
  switches := switches
  calm := calm

/-! ## The HPCC and SACK records of a packet -/

/-- The record that each packet brings to each LP: `carried packet lp`. -/
abbrev Carried := Nat → Nat → SideRecords

/-- The record of packet `p` in the table of LP `n`, queued there or not. -/
def held (x : Rust) (n : NodeDescriptor) (p : Nat) : SideRecords :=
  match n.kind with
  | .host =>
    let state := (states x.hosts)[n.stateSlot]?
    ⟨state.bind fun s => recordIn (HostArm.recordsOf s.pfc) p,
     state.bind fun s => replyIn (HostArm.optionsOf s.tcp_receivers) p,
     state.bind fun s => replyIn (bitmapsOf s.swift_receivers) p⟩
  | .switch =>
    let port := x.switch_states.val[n.stateSlot]?.bind fun s => s.queues.val.head?.bind (·.pfc)
    .port (recordIn (SwitchArm.recordsOf port) p) (replyIn (SwitchArm.optionsOf port) p)

/-- A call that writes one host changes the records there only. -/
theorem held_host {x y : Rust} {slot : Nat} {t t' : image.HostState} {n : NodeDescriptor} {p : Nat}
    (old : (states x.hosts)[slot]? = some t) (own : states y.hosts = (states x.hosts).set slot t')
    (switches : y.switch_states = x.switch_states)
    (same : n.kind = .host → n.stateSlot = slot →
      recordIn (recordsOf t'.pfc) p = recordIn (recordsOf t.pfc) p)
    (options : n.kind = .host → n.stateSlot = slot →
      replyIn (optionsOf t'.tcp_receivers) p = replyIn (optionsOf t.tcp_receivers) p)
    (bitmaps : n.kind = .host → n.stateSlot = slot →
      replyIn (bitmapsOf t'.swift_receivers) p = replyIn (bitmapsOf t.swift_receivers) p := by intros; rfl) :
    held y n p = held x n p := by
  unfold held
  split
  · rename_i kind
    rw [own, List.getElem?_set]
    split
    · rename_i eq
      subst eq
      simp only [(List.getElem?_eq_some_iff.mp old).1, ite_true, Option.bind_some, old,
        same kind rfl, options kind rfl, bitmaps kind rfl]
    · rfl
  · rw [switches]

/-- A call that writes one switch changes the records there only. -/
theorem held_switch {x y : Rust} {slot : Nat} {t t' : image.SwitchState} {n : NodeDescriptor} {p : Nat}
    (old : x.switch_states.val[slot]? = some t) (own : y.switch_states.val = x.switch_states.val.set slot t')
    (hosts : y.hosts = x.hosts)
    (same : n.kind = .switch → n.stateSlot = slot →
      recordIn (SwitchArm.recordsOf (t'.queues.val.head?.bind (·.pfc))) p =
        recordIn (SwitchArm.recordsOf (t.queues.val.head?.bind (·.pfc))) p)
    (options : n.kind = .switch → n.stateSlot = slot →
      replyIn (SwitchArm.optionsOf (t'.queues.val.head?.bind (·.pfc))) p =
        replyIn (SwitchArm.optionsOf (t.queues.val.head?.bind (·.pfc))) p) :
    held y n p = held x n p := by
  unfold held
  split
  · rw [hosts]
  · rename_i kind
    rw [own, List.getElem?_set]
    split
    · rename_i eq
      subst eq
      simp only [(List.getElem?_eq_some_iff.mp old).1, ite_true, Option.bind_some, old, same kind rfl, options kind rfl]
    · rfl

/-- An NSCC ACK is the only feedback stamped by the common host handler. -/
def nsccAck (on : Bool) : image.PacketKind → Bool
  | .RoceNsccAck _ => on
  | _ => false

@[simp] theorem scores_rescored_isSome (o : Scores) (table : image.TcpReceivers) :
    (scores (rescored o table)).isSome = (scores table).isSome := by cases table <;> rfl

/-- A dispatch cannot introduce a SACK table on the path that bypasses endpoint lookup. -/
theorem Still.plain_host {net : image.SimulationImage} {x : Rust} (still : Still net x)
    (off : ∀ h ∈ net.host_states.val, (scores h.tcp_receivers).isSome = false)
    {s : image.HostState} (host : s ∈ states x.hosts) : (scores s.tcp_receivers).isSome = false := by
  obtain ⟨i, at'⟩ := List.mem_iff_getElem?.mp host
  have here := congrArg (·[i]?) still.sacks
  simp only [others, List.getElem?_map, List.getElem?_mapIdx, at', Option.map_some] at here
  obtain ⟨h, there, eq⟩ := Option.map_eq_some_iff.mp here.symm
  exact eq.symm.trans (off h (List.mem_of_getElem? there))

end DispatchProof.HostArm

namespace DispatchProof.SwitchArm

open Aeneas Aeneas.Std Result RustTime DaysExecutor DispatchSpec EventProof FelProof.Live
open Model Completion HostArm

variable {H : Type} {x y : Rust}

/-- The counters of packet ids: `next_origin_seq` at a switch. `payloads` reads
    a host's `next_payload_seq`. -/
def counters (payloads : RoleState (family (Role H)) .host → Nat) : Counter (family (Role H))
  | .host, st => payloads st
  | .switch, st => st.privateState.cursor

/-- What the run fixes of a stored packet, which is all that the model image says of
    it. The CE bit is not among it, nor is a header field, because a later
    transmission may stamp it. -/
structure Facts where
  size : U64
  flow : event.FlowId
  kind : PacketKind
  /-- The byte boundary. A raw trimmed header names the gap at its start.
  The fixed identity below always names the end of the original packet. -/
  edge : Option Nat
  /-- Whether it is a packet of Swift. -/
  dated : Bool
  /-- An NSCC reply needs the selective table at the origin of its return path. -/
  nscc : Bool
  /-- A Falcon packet and its reply are handled by the same transport. -/
  falcon : Bool

def falconPacket : RustTime.image.PacketKind → Bool
  | .FalconData _ | .FalconAck _ | .FalconExtendedAck _ | .FalconNack _ | .FalconPacingTimer | .FalconAckTimer => true
  | _ => false

/-- A packet of Swift. It carries the time of its departure. -/
def dated : RustTime.image.PacketKind → Bool
  | .SwiftData _ | .SwiftAck _ | .SwiftNack _ | .SwiftResourceNack _ => true
  | _ => false

/-- The end of the bytes that a TCP, RoCE or HPCC packet carries, or that a RoCE or HPCC
    answer acknowledges. Swift and TCP check their acknowledgments themselves. -/
def edgeOf (packet : RustTime.image.PacketDescriptor) : Option Nat :=
  match packet.kind with
  | .TcpData h => some (h.sequence.val + packet.size_bytes.val)
  | .RoceData h => some (h.psn.val + packet.size_bytes.val)
  | .RoceTrimmed h => some h.psn.val
  | .HpccData h => some (h.psn.val + h.payload_bytes.val)
  | .RoceAck h | .RoceNack h | .HpccAck h | .HpccNack h => some h.acknowledgment.val
  | _ => none

/-- A packet with such an end is none of Swift. -/
theorem undated {packet : RustTime.image.PacketDescriptor} {n : Nat} (ends : edgeOf packet = some n) : dated packet.kind = false := by
  unfold edgeOf at ends
  unfold dated
  split at ends <;> simp_all

/-- Whether the packet goes over links. PFC frames, credit returns and stage
    notifications have lanes of their own, and a timer token stays at its LP. -/
def Facts.travels (t : Facts) : Prop := t.kind.deliveryLane = some .service

def factsOf (packet : RustTime.image.PacketDescriptor) : Facts :=
  ⟨packet.size_bytes, packet.flow, kindOf packet.kind, edgeOf packet, dated packet.kind, nsccAck true packet.kind, falconPacket packet.kind⟩

/-- A selective RoCE sender sends the data of the flow. -/
def Paired (net : image.SimulationImage) (flow : event.FlowId) : Prop :=
  ∃ s ∈ net.host_states.val, ∃ r, recorded s.roce_selective = some r ∧ flow ∈ r.1

/-- `Paired` as a test. -/
def paired (net : image.SimulationImage) (flow : event.FlowId) : Bool :=
  net.host_states.val.any fun s => (recorded s.roce_selective).any fun r => decide (flow ∈ r.1)

theorem paired_iff {net : image.SimulationImage} {flow : event.FlowId} : paired net flow = true ↔ Paired net flow := by
  simp [paired, Paired, Option.any_eq_true]

/-- The sender's constant MTU and total determine even the short final attempt.
The validator checks the same equation for an initial header. A flow without a selective sender has no header, so its
value is 0. -/
def originalBytes (net : image.SimulationImage) (flow : event.FlowId) (psn : Nat) : U64 :=
  if !paired net flow then 0#u64 else
  let rows : List (event.FlowId × Transport) := net.host_states.val.flatMap fun h => h.generators.val.map fixedOf
  match rows.find? (fun row => row.1 = flow) with
  | some (_, Transport.roce _ mtu total) =>
    UScalar.ofNatCore (min mtu.val (total.val - psn)) (lt_of_le_of_lt (Nat.min_le_left ..) mtu.hBounds)
  | _ => 0#u64

/-- The ownership key before any cut. Observations still use `factsOf` on the wire. -/
def Facts.original (net : image.SimulationImage) (t : Facts) : Facts :=
  if t.kind = .roceTrimmed then
    let psn := t.edge.getD 0
    let bytes := originalBytes net t.flow psn
    { t with size := bytes, kind := .data, edge := some (psn + bytes.val) }
  else t

@[simp] theorem Facts.original_flow (net : image.SimulationImage) (t : Facts) :
    (t.original net).flow = t.flow := by
  unfold Facts.original
  split <;> rfl

theorem Facts.intact {net : image.SimulationImage} {t : Facts} (h : t.kind ≠ .roceTrimmed) :
    t.original net = t := ite_eq_right h

theorem original_header (net : image.SimulationImage) (p : image.PacketDescriptor)
    (h : image.RoceTrimmedHeader) :
    (factsOf { p with kind := .RoceTrimmed h }).original net =
      ⟨originalBytes net p.flow h.psn.val, p.flow, .data,
        some (h.psn.val + (originalBytes net p.flow h.psn.val).val), false, false, false⟩ := by
  simp [Facts.original, factsOf, kindOf, edgeOf, dated, nsccAck, falconPacket]

theorem original_cut {net : image.SimulationImage} {p : image.PacketDescriptor}
    {h : image.RoceDataHeader} (data : p.kind = .RoceData h)
    (bytes : originalBytes net p.flow h.psn.val = p.size_bytes)
    (size : U64) (last : Bool) :
    (factsOf { p with
      kind := .RoceTrimmed ⟨h.psn, h.sent_time_ns, h.retransmission, last⟩
      size_bytes := size }).original net = factsOf p := by
  simp [Facts.original, factsOf, data, kindOf, edgeOf, dated, nsccAck, falconPacket, bytes]

def IsHeader (x : Rust) (p : Nat) : Prop :=
  ∃ e, packets x p = some e ∧ kindOf e.descriptor.kind = .roceTrimmed

/-- On an image with mixed routing, Falcon echoes a label only on a PLB
    flow. An ACK of a different Falcon flow can take the ordinary reverse
    route. A choice already present in the image still takes precedence. -/
def ordinaryReply (net : image.SimulationImage) (d : image.PacketDescriptor) : Bool :=
  falconPacket d.kind && needsChoice d.kind && !forward d.kind &&
    !(net.spray.any fun plan => (plan.flows.val[(UScalar.cast .Usize d.flow).val]?).any fun f => f.plb.isSome)

theorem ordinaryReply.feedback {net : image.SimulationImage} {d : image.PacketDescriptor} (plain : ordinaryReply net d = true) :
    kindOf d.kind = .feedback := by
  simp only [ordinaryReply, Bool.and_eq_true] at plain
  cases k : d.kind <;> first | rfl | simp [k, falconPacket, needsChoice, forward, kindOf] at plain

/-- The path of a stored packet. A data packet of a sprayed flow must
    still wait for injection. `some none` means the ordinary route. -/
def chosenPath (SPRAY : Bool) (x : Rust) (p : Nat) : Option (Option spray.DecodedPath) :=
  (packets x p).bind fun e => match (decodes SPRAY x e.descriptor).match with
    | .ok (some path) => some (some path)
    | .ok none => if (SPRAY && sprays x.image e.descriptor) && !ordinaryReply x.image e.descriptor then none else some none
    | _ => none

/-- A choice agrees with what the engine decodes. -/
theorem chosen_decodes {SPRAY : Bool} {p : Nat} {e : StoreSpec.Entry RustTime.image.PacketDescriptor}
    {v w : Option spray.DecodedPath} (stored : packets x p = some e) (chosen : chosenPath SPRAY x p = some w)
    (decoded : decodes SPRAY x e.descriptor = ok v) : v = w := by
  simp only [chosenPath, stored, Option.bind_some, decoded, Result.match.ok] at chosen
  cases v with
  | some path => exact Option.some.inj chosen
  | none => split at chosen <;> simp_all

/-- What the store shows of a packet that has not ended. -/
def content (x : Rust) (p : Nat) : Option Content :=
  (packets x p).bind fun e => if e.resident.terminal then none else some (e.sourceTime, e.descriptor)

/-- A call that changes no more than the count of transmitters shows the same. -/
theorem content_kept {p : Nat} {e : StoreSpec.Entry RustTime.image.PacketDescriptor} {count : Nat}
    (stored : packets x p = some e)
    (table : packets y = fun q => if q = p then
      some { e with resident := { e.resident with transmitters := count } } else packets x q) :
    content y = content x := by
  funext q
  unfold content
  rw [table]
  by_cases eq : q = p
  · subst eq; simp [stored]
  · simp [eq]

/-- A packet that waits has not ended. -/
theorem content_waits {S : Storage Rust (Role H)} (real : Real S x) {k : NodeKind} {R : Row (Role H k)}
    (row : R ∈ S.rows x k) {p : Nat} (waits : p ∈ R.queue) {e : StoreSpec.Entry RustTime.image.PacketDescriptor}
    (stored : packets x p = some e) : content x p ≠ none := by
  have live : e.resident.terminal = false := by
    by_contra ended
    exact real.idle p e stored (by simpa using ended) k R row waits
  simp [content, stored, live]

/-- A packet of the image. It ends at a packet boundary (`Edged`). -/
def Given (net : RustTime.image.SimulationImage) (t : Facts) : Prop :=
  (∃ q ∈ net.initial_packets.val, (factsOf q).original net = t) ∧ ∀ n, t.edge = some n → Edged net t.flow n

/-- What a pacing timer carries for later: data or a stage message, with a clear CE bit. -/
def ForLater (u : Content) : Prop :=
  u.2.ecn_marked = false ∧ (u.2.kind = .Data ∨ u.2.kind = .StageNotify)

/-- The sprayer has a choice on record for the packet `p`. -/
def Noted (x : Rust) (p : Nat) : Prop := ∃ id : U64, id.val = p ∧ drawnFor x id ≠ none

/-- The sprayer dropped a choice for the packet `p`, and lists it as departed. -/
def Spent (x : Rust) (p : Nat) : Prop := ∃ id : U64, id.val = p ∧ Dropped x id

/-- **`Stores.spent`**: a call drops the choice of a packet only when the packet leaves the store. -/
theorem spent_kept {net : RustTime.image.SimulationImage} (paths : AddsPaths x y) (choosing : Choosing x) (p : Nat) (now : Spent y p) :
    Spent x p ∨ Noted x p ∧ ((packets y p).map (fun e => (factsOf e.descriptor).original net) ≠ none →
      (packets x p).map (fun e => (factsOf e.descriptor).original net) = none) := by
  obtain ⟨id, rfl, was⟩ := now
  exact (paths.drops choosing id was).imp (fun old => ⟨id, rfl, old⟩) fun ⟨drawn, gone⟩ =>
    ⟨⟨id, rfl, drawn⟩, fun here => by
      have left := gone fun none' => here (by simp only [packets, StoreProof.specOf, StoreProof.storeView_eq, none', Option.map_none])
      simp only [packets, StoreProof.specOf, StoreProof.storeView_eq, left, Option.map_none]⟩

/-- A call that injects no packet records a choice only for its answers. -/
theorem noted_kept {answers : U64 → Prop} (paths : KeepsPaths x y answers) (choosing : Choosing x) {p : Nat} (now : Noted y p) :
    Noted x p ∨ ∃ id : U64, id.val = p ∧ answers id := by
  obtain ⟨id, eq, drawn⟩ := now
  exact (paths.noted choosing id drawn).imp (fun old => ⟨id, eq, old⟩) fun new => ⟨id, eq, new⟩

theorem noted_same (paths : KeepsPaths x y) (choosing : Choosing x) {p : Nat} (now : Noted y p) : Noted x p :=
  (noted_kept paths choosing now).resolve_right fun ⟨_, _, new⟩ => new

/-- The next id that an LP makes: a host counts its packets, a switch all its events. -/
def _root_.DispatchProof.Start.nextId (im : RustTime.image.SimulationImage) (d : RustTime.image.NodeDescriptor) : Nat :=
  match d.kind with
  | .Host => (im.host_states.val[d.state_slot.val]?).elim 0 (·.next_payload_seq.val)
  | .Switch => (im.switch_states.val[d.state_slot.val]?).elim 0 (·.next_origin_seq.val)

/-- **The numbers that the image has given away**: those of its packets, and those that an LP counted before the cut. -/
def Allotted (net : RustTime.image.SimulationImage) (p : Nat) : Prop :=
  (∃ d ∈ net.initial_packets.val, d.id.val = p) ∨
    ∃ d ∈ net.nodes.val, d.id.val = p % net.nodes.val.length ∧ p / net.nodes.val.length < Start.nextId net d

/-- **What the facts of a run read from a Rust state.** `net` is the run's image.
    Each packet of the image ends at a packet boundary. `fits` is the condition on
    a new packet. Its size is for the validator's channel check, which takes the
    packets of the image with the sizes that they have. `mode`: a run whose image has a sprayer runs with `SPRAY`. -/
def reads (SPRAY : Bool) (net : RustTime.image.SimulationImage) (fits : Facts → Prop)
    (payloads : RoleState (family (Role H)) .host → Nat) :
    Reads (family (Role H)) Rust Facts SideRecords (Option spray.DecodedPath) where
  mode := net.spray.isSome = true → SPRAY = true
  reserved := Allotted net
  timers x := x.superseded_timers.val
  still := Still net
  mark y p := (packets y p).any fun e => e.descriptor.ecn_marked
  observe y a := (if SPRAY then replyLabel y.image (drawnFor y a.payload) else none, portRead SPRAY net y a)
  identity y p := (packets y p).map fun e => (factsOf e.descriptor).original net
  header := IsHeader
  recorded {x p} h := by
    obtain ⟨e, stored, _⟩ := h
    simp [stored]
  queued t := t.travels
  given := Given net
  fits := fits
  chosen := chosenPath SPRAY
  agreement := Trip.Shares net
  stored {x p} chosen := by
    intro none
    rw [Option.map_eq_none_iff] at none
    exact chosen (by simp [chosenPath, none])
  noted := Noted
  spent := Spent
  record := held
  blank := .empty
  content := content
  bare := ForLater
  present {x p c} at' := by
    obtain ⟨e, stored, _⟩ := Option.bind_eq_some_iff.mp at'
    simp [stored]
  shows {x p c} at' := by
    obtain ⟨e, stored, is⟩ := Option.bind_eq_some_iff.mp at'
    split at is <;> cases is
    simp [stored]
  counter := counters payloads
  once := HostArm.SentOnce
  listed := HostArm.SentHas

/-- The descriptors of one packet at two times. A call may set the CE bit or stamp
    a header field, but it keeps what the run fixes. -/
structure Alike (d d' : RustTime.image.PacketDescriptor) : Prop where
  id : d.id = d'.id
  size : d.size_bytes = d'.size_bytes
  flow : d.flow = d'.flow
  kind : kindOf d.kind = kindOf d'.kind
  edge : edgeOf d = edgeOf d'
  dated : dated d.kind = dated d'.kind
  choice : needsChoice d.kind = needsChoice d'.kind
  nscc : nsccAck true d.kind = nsccAck true d'.kind
  falcon : falconPacket d.kind = falconPacket d'.kind

theorem Alike.refl (d : RustTime.image.PacketDescriptor) : Alike d d := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem Alike.data {d d' : RustTime.image.PacketDescriptor} (alike : Alike d d') :
    RustTime.image.PacketKind.is_data d.kind = RustTime.image.PacketKind.is_data d'.kind := by
  rw [data_kind, data_kind, alike.kind]

theorem Alike.forward {d d' : RustTime.image.PacketDescriptor} (alike : Alike d d') :
    forward d.kind = HostArm.forward d'.kind := by
  simp only [forward_kind, alike.kind]

theorem Alike.facts {d d' : RustTime.image.PacketDescriptor} (alike : Alike d d') : factsOf d = factsOf d' := by
  unfold factsOf; rw [alike.size, alike.flow, alike.kind, alike.edge, alike.dated, alike.nscc, alike.falcon]

theorem Alike.path {d d' : RustTime.image.PacketDescriptor} (alike : Alike d d') (z : Rust) :
    scalar.TransitionState.spray_decoded_path z d = scalar.TransitionState.spray_decoded_path z d' := by
  unfold scalar.TransitionState.spray_decoded_path
  rw [needs_choice, needs_choice, alike.choice, travels_forward, travels_forward, alike.forward, alike.flow, alike.id]

/-- A stored packet has its own id. -/
theorem stored_id {z : Rust} (inv : StoreProof.StoreInv StoreProof.payloadOf z.packets) {p : Nat}
    {e : StoreSpec.Entry RustTime.image.PacketDescriptor} (stored : packets z p = some e) :
    e.descriptor.id.val = p := by
  obtain ⟨r, look, rfl⟩ := Option.map_eq_some_iff.mp stored
  exact StoreProof.packet_store_ops.keys _ inv p r look

/-- **A stored packet keeps its chosen path**, if the call keeps the paths, and the flow and the direction of the
    packet. A cut packet keeps both. -/
theorem chosen_same {SPRAY : Bool} (net : y.image = x.image) (choosing : Choosing x) (paths : KeepsPaths x y)
    (inv : StoreProof.StoreInv StoreProof.payloadOf y.packets)
    {p : Nat} {e e' : StoreSpec.Entry RustTime.image.PacketDescriptor} (old : packets x p = some e)
    (now : packets y p = some e') (id : e'.descriptor.id = e.descriptor.id) (flow : e'.descriptor.flow = e.descriptor.flow)
    (choice : needsChoice e'.descriptor.kind = needsChoice e.descriptor.kind)
    (way : HostArm.forward e'.descriptor.kind = HostArm.forward e.descriptor.kind)
    (fal : falconPacket e'.descriptor.kind = falconPacket e.descriptor.kind) :
    chosenPath SPRAY y p = chosenPath SPRAY x p := by
  have here := stored_id inv now
  have there : StoreProof.storeMap StoreProof.payloadOf y.packets e'.descriptor.id.val ≠ none := by
    obtain ⟨r, look, _⟩ := Option.map_eq_some_iff.mp now
    rw [here, ← StoreProof.storeView_eq, look]; simp
  have was : StoreProof.storeMap StoreProof.payloadOf x.packets e'.descriptor.id.val ≠ none := by
    obtain ⟨r, look, _⟩ := Option.map_eq_some_iff.mp old
    rw [here, ← StoreProof.storeView_eq, look]; simp
  have path : scalar.TransitionState.spray_decoded_path x e'.descriptor = scalar.TransitionState.spray_decoded_path x e.descriptor := by
    unfold scalar.TransitionState.spray_decoded_path
    rw [needs_choice, needs_choice, choice, travels_forward, travels_forward, way, flow, id]
  have same : decodes SPRAY y e'.descriptor = decodes SPRAY x e.descriptor := by
    unfold decodes; rw [paths.path choosing _ there was, path]
  have static : sprays y.image e'.descriptor = sprays x.image e.descriptor := by
    unfold sprays; rw [net, choice, flow]
  have plain : ordinaryReply y.image e'.descriptor = ordinaryReply x.image e.descriptor := by
    unfold ordinaryReply; rw [net, fal, choice, way, flow]
  unfold chosenPath; rw [now, old, Option.bind_some, Option.bind_some, same, static, plain]

/-- **A stored packet keeps its chosen path**, if the call keeps the paths and
    the descriptors. -/
theorem chosen_kept {SPRAY : Bool} (net : y.image = x.image) (choosing : Choosing x) (paths : KeepsPaths x y)
    (inv : StoreProof.StoreInv StoreProof.payloadOf y.packets)
    {p : Nat} {e e' : StoreSpec.Entry RustTime.image.PacketDescriptor} (old : packets x p = some e)
    (now : packets y p = some e') (alike : Alike e'.descriptor e.descriptor) :
    chosenPath SPRAY y p = chosenPath SPRAY x p :=
  chosen_same net choosing paths inv old now alike.id alike.flow alike.choice alike.forward alike.falcon

/-- Injections can only add choices to new packets or to data. In
    particular they cannot reroute a stored reply with no label. -/
structure PreservesPaths (x y : Rust) extends AddsPaths x y where
  reply : Choosing x → ∀ {p e e'}, packets x p = some e → packets y p = some e' →
    kindOf e'.descriptor.kind = .feedback →
    scalar.TransitionState.spray_decoded_path y e'.descriptor = scalar.TransitionState.spray_decoded_path x e'.descriptor

theorem PreservesPaths.of (net : y.image = x.image) (spray : y.spray = x.spray) : PreservesPaths x y :=
  ⟨.of net spray, fun choice {_ _ _} _ _ _ => path_congr net choice (choice.of net spray) (by rw [spray])⟩

theorem PreservesPaths.kept {answer : U64 → Prop} (paths : KeepsPaths x y answer)
    (inv : StoreProof.StoreInv StoreProof.payloadOf y.packets) : PreservesPaths x y := by
  refine ⟨paths.adds, ?_⟩
  intro choice p e e' old now _
  have here := stored_id inv now
  apply paths.path choice
  · obtain ⟨r, look, _⟩ := Option.map_eq_some_iff.mp now
    rw [here, ← StoreProof.storeView_eq, look]; simp
  · obtain ⟨r, look, _⟩ := Option.map_eq_some_iff.mp old
    rw [here, ← StoreProof.storeView_eq, look]; simp

/-- **A stored packet that has its path keeps it**, also if the call gives other packets theirs. -/
theorem chosen_stays {SPRAY : Bool} (net : y.image = x.image) (choosing : Choosing x) (paths : PreservesPaths x y)
    (inv : StoreProof.StoreInv StoreProof.payloadOf y.packets)
    {p : Nat} {e e' : StoreSpec.Entry RustTime.image.PacketDescriptor} (old : packets x p = some e)
    (now : packets y p = some e') (alike : Alike e'.descriptor e.descriptor) {w : Option spray.DecodedPath}
    (chose : chosenPath SPRAY x p = some w) : chosenPath SPRAY y p = some w := by
  have here := stored_id inv now
  have there : StoreProof.storeMap StoreProof.payloadOf y.packets e'.descriptor.id.val ≠ none := by
    obtain ⟨r, look, _⟩ := Option.map_eq_some_iff.mp now
    rw [here, ← StoreProof.storeView_eq, look]; simp
  have was : StoreProof.storeMap StoreProof.payloadOf x.packets e'.descriptor.id.val ≠ none := by
    obtain ⟨r, look, _⟩ := Option.map_eq_some_iff.mp old
    rw [here, ← StoreProof.storeView_eq, look]; simp
  have static : sprays y.image e'.descriptor = sprays x.image e.descriptor := by
    unfold sprays; rw [net, alike.choice, alike.flow]
  have reverse : ordinaryReply y.image e'.descriptor = ordinaryReply x.image e.descriptor := by
    unfold ordinaryReply; rw [net, alike.falcon, alike.choice, alike.forward, alike.flow]
  cases plain : SPRAY && sprays x.image e.descriptor with
  | false =>
    have plainY : (SPRAY && sprays y.image e'.descriptor) = false := by rw [static]; exact plain
    simp only [chosenPath, old, now, Option.bind_some, decoded_plain plain, decoded_plain plainY, plainY, plain, Bool.false_and, Result.match.ok, Bool.false_eq_true, ite_false] at chose ⊢
    exact chose
  | true =>
    simp only [chosenPath, old, now, Option.bind_some, static, plain, reverse, ite_true] at chose ⊢
    have on : SPRAY = true := (Bool.and_eq_true_iff.mp plain).1
    subst on
    simp only [decodes, ite_true] at chose ⊢
    cases run : scalar.TransitionState.spray_decoded_path x e.descriptor with
    | vis e k => rw [run] at chose; simp at chose
    | div => rw [run] at chose; simp at chose
    | ret v =>
      rw [run] at chose
      cases v with
      | none =>
        have reply : ordinaryReply x.image e.descriptor = true := by
          by_contra off
          simp [off] at chose
        rw [paths.reply choosing old now (alike.kind.trans (ordinaryReply.feedback reply)), alike.path, run]
        exact chose
      | some path =>
        rw [paths.stays choosing _ path there was ((alike.path x).trans run)]
        exact chose

variable {image : SimulationImage (family (Role H))} {s : MachineState (family (Role H))} {n : NodeDescriptor}
  {e : Event} {r : TransitionResult (family (Role H)) n.kind}

/-- **`Resides.logs` for a call that leaves the table of sent segments alone.** `kept` is the field of `Stores`. -/
theorem logs_kept {SPRAY : Bool} {net : RustTime.image.SimulationImage} {fits : Facts → Prop}
    {payloads : RoleState (family (Role H)) .host → Nat} (mem : n ∈ image.nodes)
    (ledger : y.tcp_sent_segments = x.tcp_sent_segments) {queued : Nat → Prop}
    (kept : ∀ p t, (reads (H := H) SPRAY net fits payloads).identity y p = some t →
      (reads (H := H) SPRAY net fits payloads).identity x p = some t ∨
      p % image.nodes.length = n.id ∧ counters payloads (s.localState n) ≤ p / image.nodes.length ∧
        p / image.nodes.length < counters payloads r.nextState ∧ fits t)
    (once : HostArm.SentOnce x) (issued : ∀ p, HostArm.SentHas x p → Below image (counters payloads) s p) :
    HostArm.SentOnce y ∧ ∀ p, HostArm.SentHas y p → HostArm.SentHas x p ∨ queued p := by
  refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
  · rw [ledger]; exact once.own
  · rw [ledger]; exact once.one
  · rw [ledger]
    intro e there q inside r now
    rcases kept q.2.id.val ((factsOf r.descriptor).original net) (by change (packets y _).map _ = _; rw [now]; rfl) with old | ⟨home, low, _⟩
    · obtain ⟨r0, was, eq⟩ := Option.map_eq_some_iff.mp old
      have flow := congrArg Facts.flow eq
      simp only [Facts.original_flow] at flow
      exact flow.symm.trans (once.stored e there q inside r0 was)
    · exact absurd (issued _ ⟨e, there, q, inside, rfl⟩ n mem home.symm) (Nat.not_lt.mpr low)
  · intro p has
    unfold HostArm.SentHas at has ⊢
    rw [ledger] at has
    exact .inl has

/-- **`Stores` for a call that creates no packet and queues none.** It keeps the
    image, the senders, the paths and the descriptors of the stored packets. `records` is the
    field of `Stores`. A call that writes no record proves it with `fun _ _ _ => .inl rfl`. -/
theorem stores {course : Course} {SPRAY : Bool} {net : RustTime.image.SimulationImage} {fits : Facts → Prop}
    {payloads : RoleState (family (Role H)) .host → Nat}
    (still : (reads (H := H) SPRAY net fits payloads).still x) (same : y.image = x.image)
    (quiet : Quiet x y) (paths : KeepsPaths x y)
    (inv : StoreProof.StoreInv StoreProof.payloadOf y.packets)
    (old : ∀ p e', packets y p = some e' → ∃ e, packets x p = some e ∧ Alike e'.descriptor e.descriptor)
    (grows : counters payloads (s.localState n) ≤ counters payloads r.nextState)
    (waits : ∀ p ∈ r.nextState.serviceQueue, p ∈ (s.localState n).serviceQueue)
    (records : ∀ m ∈ image.nodes, ∀ p, held y m p = held x m p ∨
      m = n ∧ (p ∈ r.nextState.wireCopies ∨ Arrives e ∧ e.payload = p) ∨
      ∃ c ∈ r.children, Arrives c ∧ c.payload = p ∧ c.target = m.id)
    (shows : ∀ p, content y p = content x p ∨ p ∈ (s.localState n).serviceQueue ∨
      Arrives e ∧ e.payload = p ∨ ¬Below image (counters payloads) s p ∨ Books image e ∧ e.payload = p)
    (sends : ∀ c ∈ r.children, Arrives c → content y c.payload ≠ none)
    (untimed : ∀ c ∈ r.children, ¬Books image c)
    (flies : ∀ c ∈ r.children, c.kind = .remoteArrival → c.payload ∈ (s.localState n).serviceQueue)
    (mem : n ∈ image.nodes) (use : CutHistory.PortUse image n e (s.localState n) r)
    (resides : ((HostArm.SentOnce x → (∀ p, HostArm.SentHas x p → Below image (counters payloads) s p) →
      HostArm.SentOnce y ∧ ∀ p, HostArm.SentHas y p → HostArm.SentHas x p ∨ p ∈ r.nextState.serviceQueue ∧ n.kind = .host)) →
      Resides image (reads SPRAY net fits payloads) x y s n e r) :
    Stores image course (reads SPRAY net fits payloads) x y s n e r where
  grows := grows
  kept p t now := by
    obtain ⟨e', stored, rfl⟩ := Option.map_eq_some_iff.mp now
    obtain ⟨e, before, alike⟩ := old p e' stored
    exact .inl (Option.map_eq_some_iff.mpr ⟨e, before, congrArg (Facts.original net) alike.facts.symm⟩)
  still := still.quiet same paths quiet
  chosen p w chose stored := by
    obtain ⟨t, now⟩ := Option.ne_none_iff_exists'.mp stored
    obtain ⟨e', now, _⟩ := Option.map_eq_some_iff.mp now
    obtain ⟨e, before, alike⟩ := old p e' now
    exact .inl ((chosen_kept same still.choosing paths inv before now alike).trans chose)
  noted p now := .inl (noted_same paths still.choosing now)
  spent := spent_kept (net := net) paths.adds still.choosing
  queued p waiting := .inl (waits p waiting)
  records := records
  content := shows
  sends := sends
  carries c inside books := absurd books (untimed c inside)
  flies c inside kind := .inl (.inl (flies c inside kind))
  unchanged p h kept := by
    obtain ⟨v, was, kind⟩ := h
    obtain ⟨w, at', _⟩ := Option.map_eq_some_iff.mp (Option.ne_none_iff_exists'.mp kept).choose_spec
    obtain ⟨t, before, alike⟩ := old p _ at'
    obtain rfl := Option.some.inj (before.symm.trans was)
    exact ⟨w, at', alike.kind.trans kind⟩
  shortened p h := by
    obtain ⟨v, at', kind⟩ := h
    obtain ⟨t, before, alike⟩ := old p _ at'
    exact .inl ⟨t, before, alike.kind.symm.trans kind⟩
  portUse := use
  resides := resides (logs_kept (r := r) (SPRAY := SPRAY) (net := net) (fits := fits) mem quiet.calm.ledger fun p t now => by
    obtain ⟨e', stored, rfl⟩ := Option.map_eq_some_iff.mp now
    obtain ⟨e, before, alike⟩ := old p e' stored
    exact .inl (Option.map_eq_some_iff.mpr ⟨e, before, congrArg (Facts.original net) alike.facts.symm⟩))

end DispatchProof.SwitchArm
