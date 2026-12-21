import Proof.Pfc.ForecastFrames
import Proof.Pfc.ForecastPass
import Proof.Pfc.ValidatedCheckpoint
import Proof.Pfc.ValidatedOrder

/-! The compiled FIFO image and its unmodified 6001 ns Scalar checkpoint.
The Rust integration test supplies both on every witness run. -/

namespace PfcControl.Validated.Witness

open Aeneas Aeneas.Std Result
open RustTime.event RustTime.image RustTime.validate RustTime.validate.control
open RustTime.validate.pfc RustTime.validate.pfc.forecast

def reader {α β γ : Type} (f : α → β → γ) : core.ops.function.Fn α β γ :=
  ⟨⟨⟨fun a b => ok (f a b)⟩, fun a b => ok (f a b, a)⟩, fun a b => ok (f a b)⟩

def items {α : Type} : core.ops.function.FnMut (List α) Unit (Option α) :=
  ⟨⟨fun xs _ => ok xs.head?⟩, fun xs _ => ok (xs.head?, xs.tail)⟩

theorem enumeration {α : Type} (xs : List α) : Enumerates items xs xs := by
  induction xs with
  | nil => exact ⟨[], rfl⟩
  | cons x tail ih => exact ⟨tail, rfl, ih⟩

def class3 (n : U64) : Admission.Counters :=
  Aeneas.Std.Array.from [0#u64, 0#u64, 0#u64, n, 0#u64, 0#u64, 0#u64, 0#u64] rfl

def flags (b : Bool) : Forecast.Flags :=
  Aeneas.Std.Array.from [false, false, false, b, false, false, false, false] rfl

def ingress : PfcIngressState :=
  ⟨5#u64, 9#u32, class3 100000#u64, class3 1000#u64, class3 3000#u64,
    class3 1000#u64, class3 2000#u64, flags true⟩

def other : PfcIngressState :=
  ⟨7#u64, 10#u32, class3 100000#u64, class3 0#u64, class3 3000#u64,
    class3 1000#u64, class3 0#u64, flags false⟩

def flowA : FlowDescriptor :=
  ⟨0#u64, 0#u64, 2#u64, 3#u8, 3#u8, false,
    alloc.vec.Vec.from [0#u64, 5#u64, 14#u64, 15#u64, 8#u64] (by scalar_tac),
    alloc.vec.Vec.from [2#u64, 9#u64, 17#u64, 12#u64, 4#u64] (by scalar_tac)⟩

def flowB : FlowDescriptor :=
  ⟨1#u64, 1#u64, 2#u64, 0#u8, 0#u8, false,
    alloc.vec.Vec.from [1#u64, 7#u64, 14#u64, 15#u64, 8#u64] (by scalar_tac),
    alloc.vec.Vec.from [2#u64, 9#u64, 17#u64, 13#u64, 6#u64] (by scalar_tac)⟩

def flowC : FlowDescriptor :=
  ⟨2#u64, 3#u64, 2#u64, 3#u8, 3#u8, false,
    alloc.vec.Vec.from [3#u64, 11#u64, 15#u64, 8#u64] (by scalar_tac),
    alloc.vec.Vec.from [2#u64, 9#u64, 16#u64, 10#u64] (by scalar_tac)⟩

def generator (f : FlowDescriptor) (seed limit : U64) : FlowGeneratorState :=
  ⟨f.id, 0#u64, 0#u64, ⟨.Scheduled, 0#u64, f.source⟩, seed, ⟨0#u64, 0#u64, 0#u64⟩,
    .Constant ⟨0#u64, 1000#u64, 1000#u64, .Bytes limit⟩⟩

def genA := generator flowA 283306060828480814#u64 6000#u64
def genB := generator flowB 5421136054361854679#u64 16000#u64
def genC := generator flowC 17075757637839085396#u64 6000#u64

def sources : List Forecast.GeneratorEntry :=
  [(flowA, genA, 6#u64), (flowB, genB, 16#u64), (flowC, genC, 6#u64)]

def data (f : FlowDescriptor) (id : U64) : PacketDescriptor :=
  ⟨id, f.id, 1000#u64, false, .Data⟩

def initial := [data flowA 0#u64, data flowB 1#u64, data flowC 3#u64]

def node : NodeDescriptor := ⟨14#u64, .Switch, 10#u32⟩
def pending : Event :=
  ⟨⟨6064#u64, 0#u16, 14#u64, 12#u64⟩, 5#u64, .RemoteArrival, 230#u64⟩
def header : PfcHeader := ⟨5#u64, 3#u8, true⟩
def controlPacket : PacketDescriptor := ⟨230#u64, 0#u64, 64#u64, false, .Pfc header⟩

theorem inc (i j : Usize) (_bound : i.val < 1024) (eq : i.val + 1 = j.val) :
    i + 1#usize = ok j := by
  obtain ⟨k, step, val⟩ := increment i (by scalar_tac)
  rw [step, (UScalar.eq_equiv _ _).mpr (val.trans eq)]

def endA := { genA with
    packets_emitted := 6#u64, bytes_emitted := 6000#u64,
    next_emission := ⟨.Finished, 5000#u64, 90#u64⟩ }
def endB := { genB with
    packets_emitted := 7#u64, bytes_emitted := 7000#u64,
    next_emission := ⟨.Scheduled, 7000#u64, 127#u64⟩ }
def endC := { genC with
    packets_emitted := 6#u64, bytes_emitted := 6000#u64,
    next_emission := ⟨.Finished, 5000#u64, 93#u64⟩ }

/-- Every ordinary resident in the order of the run. The scheduled
payload 127 is accounted for among the nine remaining emissions. -/
def residents :=
  [data flowB 1#u64, data flowA 18#u64, data flowB 19#u64, data flowA 36#u64,
   data flowB 37#u64, data flowC 39#u64, data flowA 54#u64, data flowB 55#u64,
   data flowC 57#u64, data flowA 72#u64, data flowB 73#u64, data flowC 75#u64,
   data flowA 90#u64, data flowB 91#u64, data flowC 93#u64, data flowB 109#u64]

def counts (i : Usize) : Forecast.Counts :=
  match i.val with
  | 0 => (flowA, 5#u64, 0#u64)
  | 1 => (flowB, 16#u64, 0#u64)
  | _ => (flowC, 4#u64, 0#u64)

/-- Queue and in-service placements at the cutoff, as route indices.
The two pending arrivals from 5 and 7 are still at crossing number 1. -/
def position (id : PayloadId) : PacketPosition :=
  match id.val with
  | 1 | 39 => ⟨3#usize, 4#usize⟩
  | 18 | 19 => ⟨3#usize, 3#usize⟩
  | 36 => ⟨2#usize, 3#usize⟩
  | 90 | 91 | 93 => ⟨1#usize, 2#usize⟩
  | 109 => ⟨0#usize, 1#usize⟩
  | 127 => ⟨0#usize, 0#usize⟩
  | _ => ⟨2#usize, 2#usize⟩

def group (id : FlowId) := residents.filter fun d => d.flow == id

private def quiet (link : LinkId) (channel : U32) (depth : U64) :=
  { ingress with
    controlled_link := link
    control_channel_index := channel
    occupancy_bytes := class3 depth
    pause_asserted := flags false }

def monitors : List Ingress :=
  [(8#u64, quiet 15#u64 13#u32 0#u64), (node.id, ingress), (node.id, other),
   (15#u64, quiet 11#u64 11#u32 2000#u64), (15#u64, quiet 14#u64 12#u32 1000#u64)]

private def queues : List (Nat × List Nat) :=
  [(4, []), (5, []), (6, []), (7, []), (8, []), (9, []), (10, []), (11, []), (12, []),
   (13, []), (14, [37, 54, 55, 72, 73]), (15, [57, 18, 75, 19]), (16, []), (17, [])]

private def line (source target : NodeId) : RemoteChannel :=
  ⟨source, target, source, .RemoteArrival, 1000#u64⟩
def lane (source target : NodeId) (link : LinkId) : RemoteChannel :=
  ⟨source, target, link, .RemoteArrival, 64#u64⟩

def channels : List RemoteChannel :=
  [line 0#u64 5#u64, line 1#u64 7#u64, line 3#u64 11#u64, line 5#u64 14#u64,
   line 7#u64 14#u64, line 8#u64 2#u64, line 11#u64 15#u64, line 14#u64 15#u64,
   line 15#u64 8#u64, lane 14#u64 5#u64 12#u64, lane 14#u64 7#u64 13#u64,
   lane 15#u64 11#u64 16#u64, lane 15#u64 14#u64 17#u64, lane 8#u64 15#u64 9#u64]

private def incoming (owner seq target id : U64) : Event :=
  ⟨⟨7000#u64, 0#u16, owner, seq⟩, target, .RemoteArrival, id⟩
private def service (owner seq id : U64) : Event :=
  ⟨⟨7000#u64, 1#u16, owner, seq⟩, owner, .TxComplete, id⟩

def events : List Event :=
  [pending, ⟨⟨7000#u64, 0#u16, 1#u64, 25#u64⟩, 1#u64, .PacketArrival, 127#u64⟩,
   incoming 1#u64 28#u64 7#u64 109#u64, incoming 5#u64 17#u64 14#u64 90#u64,
   incoming 7#u64 17#u64 14#u64 91#u64, incoming 8#u64 11#u64 2#u64 39#u64,
   incoming 11#u64 17#u64 15#u64 93#u64, incoming 14#u64 15#u64 15#u64 36#u64,
   incoming 15#u64 14#u64 8#u64 1#u64, service 1#u64 27#u64 109#u64,
   service 5#u64 16#u64 90#u64, service 7#u64 16#u64 91#u64,
   service 8#u64 10#u64 39#u64, service 11#u64 16#u64 93#u64,
   service 14#u64 14#u64 36#u64, service 15#u64 13#u64 1#u64]

def link (source target : U64) : LinkDescriptor :=
  ⟨source, source, target, 8000000000#u64, 0#u64⟩

def links : List LinkDescriptor :=
  [link 0#u64 4#u64, link 1#u64 6#u64, link 2#u64 8#u64, link 3#u64 10#u64,
   link 4#u64 0#u64, link 5#u64 12#u64, link 6#u64 1#u64, link 7#u64 13#u64,
   link 8#u64 2#u64, link 9#u64 15#u64, link 10#u64 3#u64, link 11#u64 16#u64,
   link 12#u64 5#u64, link 13#u64 7#u64, link 14#u64 17#u64, link 15#u64 9#u64,
   link 16#u64 11#u64, link 17#u64 14#u64]

def packets := residents ++ [data flowB 127#u64, controlPacket]

structure MonitorRow where
  owner : Nat
  link : Nat
  channel : Nat
  capacity : List Nat
  frame : List Nat
  xoff : List Nat
  xon : List Nat
  depth : List Nat
  asserted : List Bool
  deriving Repr, DecidableEq

structure FlowRow where
  «meta» : List Nat
  data : List Nat
  replies : List Nat
  deriving Repr, DecidableEq

structure Capture where
  controller : List Nat
  held : List (List Nat)
  ingresses : List MonitorRow
  flows : List FlowRow
  channels : List (List Nat)
  links : List (List Nat)
  initial : List (List Nat)
  sources : List (List Nat)
  staged : List (List Nat)
  packets : List (List Nat)
  events : List (List Nat)
  queues : List (Nat × List Nat)
  deriving Repr, DecidableEq

private def monitorRow (x : Ingress) : MonitorRow :=
  let m := x.2
  ⟨x.1.val, m.controlled_link.val, m.control_channel_index.val,
   m.buffer_capacity_bytes.val.map UScalar.val, m.max_frame_bytes.val.map UScalar.val,
   m.xoff_threshold_bytes.val.map UScalar.val, m.xon_threshold_bytes.val.map UScalar.val,
   m.occupancy_bytes.val.map UScalar.val, m.pause_asserted.val⟩

private def flowRow (f : FlowDescriptor) : FlowRow :=
  ⟨[f.id.val, f.source.val, f.target.val, f.priority.val, f.feedback_priority.val],
    f.route.val.map UScalar.val, f.reverse_route.val.map UScalar.val⟩

private def sourceRow (g : FlowGeneratorState) : List Nat :=
  match g.kind with
  | .Constant ⟨first, interval, size, .Bytes limit⟩ =>
    [g.flow.val, g.packets_emitted.val, g.bytes_emitted.val,
   (match g.next_emission.status with | .Scheduled => 0 | .Finished => 2 | _ => 4),
   g.next_emission.departure_time_ns.val, g.next_emission.payload.val, g.rng_state.val,
   g.feedback.arrivals.val, g.feedback.outstanding_bytes.val, g.feedback.unacknowledged_bytes.val,
   first.val, interval.val, size.val, limit.val]
  | _ => []

private def packetRow (d : PacketDescriptor) : List Nat :=
  [d.id.val, d.flow.val, d.size_bytes.val] ++ match d.kind with
    | .Pfc h => [h.controlled_link.val, h.priority.val, h.pause.toNat]
    | _ => []

private def tag : EventKind → Nat
  | .PacketArrival => 0
  | .TxComplete => 2
  | .RemoteArrival => 3
  | _ => 6

def captured : Capture :=
  ⟨[18, node.id.val, node.state_slot.val, 16], List.replicate 8 [], monitors.map monitorRow,
   [flowA, flowB, flowC].map flowRow,
   channels.map (fun c => [c.source.val, c.target.val, c.link.val, tag c.event_kind, c.min_delay_ns.val]),
   links.map (fun d => [d.id.val, d.source.val, d.target.val, d.rate_bps.val, d.propagation_ns.val]),
   initial.map packetRow, [genA, genB, genC].map sourceRow,
   [endA, endB, endC].map sourceRow, packets.map packetRow,
   events.map (fun e => [e.key.time_ns.val, e.key.phase.val, e.key.origin_node.val,
    e.key.origin_seq.val, e.target.val, tag e.kind, e.payload.val]), queues⟩

def routes : Routes where
  packet id := (packets.find? fun d => d.id == id).getD controlPacket
  flow id := match id.val with | 0 => flowA | 1 => flowB | _ => flowC
  hop e d := match d.kind with | .Data => some e.key.origin_node | _ => none

/-- Each recorded route position points to the observed waiting queue
or to a pending completion on that link. Link IDs equal source node IDs
in this fixture. -/
def located (d : PacketDescriptor) : Bool :=
  let f := routes.flow d.flow
  let p := position d.id
  match f.route.val[p.first_crossing.val]? with
  | none => false
  | some hop =>
    (p.first_selection.val == p.first_crossing.val &&
      queues.any fun q => q.1 == hop.val && q.2.contains d.id.val) ||
    (p.first_selection.val == p.first_crossing.val + 1 &&
      events.any fun e => tag e.kind == 2 && e.target == hop && e.payload == d.id)

abbrev Map := LaneClass → Option PendingControls

/-- The expected entry after collecting the single pending PAUSE. -/
def saved : Map := fun k =>
  if k = (9#u32, 3#u8) then some ⟨alloc.vec.Vec.from [true] (by scalar_tac), 6064#u64⟩ else none

end PfcControl.Validated.Witness
