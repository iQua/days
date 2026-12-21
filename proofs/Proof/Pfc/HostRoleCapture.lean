import Proof.Pfc.PortStatePositions
import Proof.Pfc.PhysicalQueue

/-! Typed projection of the two scalar captures emitted in
`tests/pfc_host_role.rs`. These are raw inputs and observed post-states.
No class or eligibility result is used to construct the queue. -/

namespace PfcControl.HostRole.Witness

open Aeneas Aeneas.Std RustTime.event RustTime.image RustTime.dcqcn
open RustTime.mechanism_trace Reception

structure EventRow where
  action : String
  time_ns : Nat
  event_phase : Nat
  event_origin_node : Nat
  event_origin_sequence : Nat
  kind : String
  target : Nat
  payload : Nat
  deriving DecidableEq

structure FlowRow where
  id : Nat
  source : Nat
  target : Nat
  data : Nat
  feedback : Nat
  route : List Nat
  reverse : List Nat
  deriving DecidableEq

structure HeaderRow where
  kind : String
  offset : Nat
  sent : Nat
  bytes : Nat
  echo : Bool
  retry : Bool
  deriving DecidableEq

structure PacketRow where
  id : Nat
  flow : Nat
  size : Nat
  ce : Bool
  header : Option HeaderRow
  deriving DecidableEq

structure ConfigRow where
  initial : Nat
  minimum : Nat
  maximum : Nat
  additive : Nat
  hyper : Nat
  gain : Nat
  alphaEvery : Nat
  decreaseEvery : Nat
  increaseEvery : Nat
  steps : Nat
  clamp : Bool
  deriving DecidableEq

structure ControllerRow where
  config : ConfigRow
  alpha : Nat
  rate : Nat
  target : Nat
  nextAlpha : Nat
  nextDecrease : Nat
  nextIncrease : Nat
  stage : Nat
  armed : Bool
  alphaPending : Bool
  decreasePending : Bool
  increaseArmed : Bool
  deriving DecidableEq

structure PairRow where
  controller : ControllerRow
  anchor : Nat
  interval : Nat
  mtu : Nat
  total : Nat
  credit : Nat
  token : Nat
  next : Nat
  ack : Nat
  deadline : Nat
  rto : Nat
  window : Nat
  armed : Bool
  «variable» : Bool
  windowPark : Bool
  deriving DecidableEq

structure StateRow where
  holders : List (List Nat)
  parked : List (List Nat)
  flow : Nat
  packets : Nat
  bytes : Nat
  status : String
  departure : Nat
  payload : Nat
  rng : Nat
  arrivals : Nat
  outstanding : Nat
  unacknowledged : Nat
  pair : PairRow
  deriving DecidableEq

structure TraceRow where
  kind : String
  time : Nat
  flow : Nat
  «class» : Nat
  paused : Bool
  window : Bool
  emitted : Bool
  ack : Option Nat
  echo : Option Bool
  deriving DecidableEq

structure Sender where
  events : List EventRow
  timer : PacketRow
  feedback : PacketRow
  flow : FlowRow
  before : StateRow
  parked : StateRow
  after : StateRow
  rows : List TraceRow
  deriving DecidableEq

structure PortRow where
  link : Nat
  holders : List (List Nat)
  busy : Option Nat
  pending : Bool
  cursor : Nat
  departed : Nat
  queue : List Nat
  deriving DecidableEq

structure Service where
  events : List EventRow
  before : PortRow
  after : PortRow
  packets : List PacketRow
  flows : List FlowRow
  deriving DecidableEq

structure Capture where
  sender : Sender
  service : Service
  deriving DecidableEq

def eventRow (e : Event) : EventRow :=
  let kind := match e.kind with
    | .PacingTimer => "pacing_timer"
    | .RemoteArrival => "remote_arrival"
    | .TxComplete => "tx_complete"
    | .TxReady => "tx_ready"
    | _ => "other"
  ⟨"dispatch", e.key.time_ns.val, e.key.phase.val, e.key.origin_node.val, e.key.origin_seq.val,
    kind, e.target.val, e.payload.val⟩

def flowRow (f : FlowDescriptor) : FlowRow :=
  ⟨f.id.val, f.source.val, f.target.val, f.priority.val, f.feedback_priority.val,
    f.route.val.map UScalar.val, f.reverse_route.val.map UScalar.val⟩

def packetRow (p : PacketDescriptor) : PacketRow :=
  let header : Option HeaderRow := match p.kind with
    | .RoceAck h => some ⟨"ack", h.acknowledgment.val, h.echoed_sent_time_ns.val,
        h.acknowledged_bytes.val, h.ce_echo, false⟩
    | .RoceData h => some ⟨"data", h.psn.val, h.sent_time_ns.val, 0, false, h.retransmission⟩
    | _ => none
  ⟨p.id.val, p.flow.val, p.size_bytes.val, p.ecn_marked, header⟩

def controllerRow (c : DcqcnController) : ControllerRow :=
  let k := c.config
  let config : ConfigRow :=
    ⟨k.initial_rate_bps.val, k.minimum_rate_bps.val, k.maximum_rate_bps.val, k.additive_rate_bps.val,
      k.hyper_rate_bps.val, k.g_q63.val, k.alpha_interval_ns.val, k.decrease_interval_ns.val,
      k.increase_interval_ns.val, k.fast_recovery_steps.val, k.clamp_target_rate⟩
  ⟨config, c.alpha_q63.val, c.current_rate_bps.val, c.target_rate_bps.val, c.next_alpha_ns.val,
    c.next_decrease_ns.val, c.next_increase_ns.val, c.stage.val, c.armed, c.alpha_pending,
    c.decrease_pending, c.increase_armed⟩

def pairRow (r : RoceGenerator) : PairRow :=
  ⟨controllerRow r.controller, r.pacer.first_pacing_time_ns.val, r.pacer.pacing_interval_ns.val,
    r.pacer.mtu_bytes.val, r.pacer.total_bytes.val, r.pacer.credit_quanta.val,
    r.pacing_timer_payload.val, r.next_psn.val, r.snd_una.val, r.rto_deadline_ns.val, r.rto_ns.val,
    r.window_bytes.val, r.pacer_armed, r.variable_window, r.window_parked⟩

def holders (sets : Sets OrderedSet) : List (List Nat) :=
  sets.val.map fun s => (OrderedSet.ids s).map UScalar.val

def stateRow (ctrl : Sets OrderedSet) (sets : Sets PositionSet)
    (g : FlowGeneratorState) (r : RoceGenerator) : StateRow :=
  let statusName := match g.next_emission.status with
    | .Scheduled => "Scheduled"
    | .Blocked => "Blocked"
    | .Finished => "Finished"
    | .Stopped => "Stopped"
  ⟨holders ctrl, sets.val.map PositionSet.entries, g.flow.val, g.packets_emitted.val,
    g.bytes_emitted.val, statusName, g.next_emission.departure_time_ns.val, g.next_emission.payload.val,
    g.rng_state.val, g.feedback.arrivals.val, g.feedback.outstanding_bytes.val,
    g.feedback.unacknowledged_bytes.val, pairRow r⟩

def traceRow : MechanismTransitionRecord → Option TraceRow
  | .Roce (.Sender r) =>
    let kind := match r.kind with
      | .Tick => "tick"
      | .Ack => "ack"
      | _ => "other"
    some ⟨kind, r.key.time_ns.val, r.flow.val, r.data_class.val, r.class_paused, r.window_blocked,
      r.emitted.isSome, r.input_acknowledgment.map UScalar.val, r.input_ce_echo⟩
  | _ => none

/-- Host 1 at 328000 and 328536 ns in host_pfc_incast_lossless. -/
def tick : Event := ⟨⟨328000#u64, 1#u16, 1#u64, 448#u64⟩, 1#u64, .PacingTimer, 1#u64⟩
def feedback : Event := ⟨⟨328536#u64, 0#u16, 6#u64, 59#u64⟩, 1#u64, .RemoteArrival, 518#u64⟩

def controller : DcqcnController :=
  ⟨⟨1000000000#u64, 10000000#u64, 1000000000#u64, 5000000#u64, 50000000#u64,
    36028797018963968#u64, 1000#u64, 4000#u64, 50000#u64, 1#u32, false⟩,
    9223372036854775808#u64, 1000000000#u64, 1000000000#u64,
    0#u64, 0#u64, 0#u64, 0#u32, false, false, false, false⟩

def source : FlowDescriptor :=
  ⟨0#u64, 1#u64, 0#u64, 3#u8, 0#u8, false,
    alloc.vec.Vec.from [1#u64, 7#u64, 4#u64] (by scalar_tac),
    alloc.vec.Vec.from [0#u64, 5#u64, 6#u64] (by scalar_tac)⟩

def ack : RoceAckHeader := ⟨20000#u64, 159000#u64, 1000#u32, false⟩

def sender : RoceGenerator :=
  ⟨⟨0#u64, 1000#u64, 1000#u64, 1000000#u64, 0#u128⟩, controller,
    1#u64, 41000#u64, 19000#u64, 0#u64, 0#u64, 0#u64, true, false, false, .Dcqcn⟩

def original : FlowGeneratorState :=
  ⟨source.id, 41#u64, 41000#u64, ⟨.Blocked, 328000#u64, 1#u64⟩,
    1195664969379118148#u64, ⟨19#u64, 22000#u64, 22000#u64⟩, .Roce sender⟩

def pausedSender := {sender with pacer_armed := false}
def parked := {original with kind := FlowGeneratorKind.Roce pausedSender}
def restarted := {sender with snd_una := 20000#u64}
def installed := {original with
  kind := FlowGeneratorKind.Roce restarted
  next_emission := ⟨.Blocked, 329000#u64, 1#u64⟩
  feedback := ⟨20#u64, 21000#u64, 21000#u64⟩}

def atThree {T : Type} (empty value : T) : Sets T :=
  Aeneas.Std.Array.from [empty, empty, empty, value, empty, empty, empty, empty] rfl

def asserted : Sets OrderedSet :=
  atThree BoundedSet.empty (OrderedSet.ofList [7#u64] (by simp) (by scalar_tac))
def clearPort : Sets OrderedSet := atThree BoundedSet.empty BoundedSet.empty
def emptyIndex : Sets PositionSet := atThree BoundedSet.empty BoundedSet.empty
def holding : Sets PositionSet :=
  atThree BoundedSet.empty ⟨[0#usize], by simp, by scalar_tac⟩

/-- Host 3 at 55512 ns in host_pfc_bidir_drr. A completion releases
the port to a queued ACK followed by a data packet. -/
def complete : Event := ⟨⟨55512#u64, 1#u16, 3#u64, 68#u64⟩, 3#u64, .TxComplete, 101#u64⟩
def ready : Event := ⟨⟨55512#u64, 2#u16, 3#u64, 78#u64⟩, 3#u64, .TxReady, 101#u64⟩

def reverse : FlowDescriptor :=
  ⟨0#u64, 0#u64, 3#u64, 3#u8, 0#u8, false,
    alloc.vec.Vec.from [0#u64, 5#u64, 8#u64, 11#u64, 12#u64] (by scalar_tac),
    alloc.vec.Vec.from [3#u64, 13#u64, 10#u64, 7#u64, 4#u64] (by scalar_tac)⟩

def forward : FlowDescriptor :=
  ⟨7#u64, 3#u64, 0#u64, 3#u8, 0#u8, false, reverse.reverse_route, reverse.route⟩

def reply : PacketDescriptor :=
  ⟨115#u64, reverse.id, 64#u64, false, .RoceAck ⟨2000#u64, 15000#u64, 1000#u32, false⟩⟩

def data : PacketDescriptor :=
  ⟨129#u64, forward.id, 1000#u64, false, .RoceData ⟨6000#u64, 55000#u64, false⟩⟩

def queue : Slice PayloadId := Slice.from [reply.id, data.id] (by scalar_tac)

def captured : Capture where
  sender :=
    ⟨[eventRow tick, eventRow feedback],
      packetRow ⟨tick.payload, source.id, 0#u64, false, .RocePacingTimer⟩,
      packetRow ⟨feedback.payload, source.id, 64#u64, false, .RoceAck ack⟩, flowRow source,
      stateRow asserted emptyIndex original sender, stateRow asserted holding parked pausedSender,
      stateRow asserted emptyIndex installed restarted,
      [⟨"tick", 328000, 0, 3, true, false, false, none, none⟩,
       ⟨"ack", 328536, 0, 3, false, false, false, some 20000, some false⟩]⟩
  service :=
    ⟨[eventRow complete, eventRow ready],
      ⟨3, holders clearPort, some 101, false, 78, 6, queue.val.map UScalar.val⟩,
      ⟨3, holders clearPort, some 115, false, 81, 7, [129]⟩,
      [packetRow reply, packetRow data], [flowRow reverse, flowRow forward]⟩

end PfcControl.HostRole.Witness
