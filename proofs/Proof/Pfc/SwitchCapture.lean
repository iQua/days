import Proof.Pfc.SwitchEffects
import Proof.Pfc.HostRoleCapture
import Proof.Pfc.ReceptionWitnessSwitch

/-! The FIFO configuration at switch 14. All three inputs are
exclusive timestamp cuts. CI checks the queue, both monitors, every
holder, the route, the parents and their ordered children, the frame
descriptors and the successor snapshots against Scalar. -/

namespace PfcControl.Switch.Witness

open Aeneas Aeneas.Std RustTime.event RustTime.image RustTime.scalar
open HostRole Reception Reception.Witness
open Reception.Witness.Fifo (flow0 flow1 data)
open HostRole.Witness (EventRow eventRow FlowRow flowRow)
open LeanGuard.Days.Semantics

structure MeterRow where
  link : Nat
  channel : Nat
  capacity : List Nat
  frame : List Nat
  xoff : List Nat
  xon : List Nat
  amount : List Nat
  asserted : List Bool
  deriving DecidableEq

structure Snapshot where
  link : Nat
  limit : Nat
  queue : List (List Nat)
  busy : Option Nat
  ready : Bool
  departed : Nat
  dropped : Nat
  cursor : Nat
  holders : List (List Nat)
  meters : List MeterRow
  deriving DecidableEq

structure FrameRow where
  id : Nat
  flow : Nat
  size : Nat
  link : Nat
  «class» : Nat
  pause : Bool
  deriving DecidableEq

structure ChangeRow where
  parent : Nat
  queue : Nat
  link : Nat
  «class» : Nat
  drain : Bool
  bytes : Nat
  before : Nat
  after : Nat
  held : Bool
  asserted : Bool
  pause : Option Bool
  deriving DecidableEq

structure Cut where
  time : Nat
  before : Snapshot
  after : Snapshot
  arrivals : List (List Nat)
  events : List EventRow
  frames : List FrameRow
  rows : List ChangeRow
  deriving DecidableEq

structure Capture where
  nodes : Nat
  slot : Nat
  flows : List FlowRow
  channels : List (List Nat)
  links : List (List Nat)
  cuts : List Cut
  deriving DecidableEq

def inputA := data flow0
def inputB := data flow1
def crossed := inputA 72#u64

def incoming : Hop := fun f _ => f.route.val[1]?
def dataRow (v : Packet) : List Nat := [v.2.id.val, v.2.flow.val, v.2.size_bytes.val]

def meter (link : LinkId) (channel : U32) (frame amount : U64) (held : Bool) : PfcIngressState :=
  ⟨link, channel, class3 0#u64 100000#u64, class3 0#u64 frame, class3 0#u64 3000#u64,
    class3 0#u64 1000#u64, class3 0#u64 amount, class3 false held⟩

def meters (n : U64) (held : Bool) : Meters :=
  Slice.from [meter 5#u64 9#u32 1000#u64 n held, meter 7#u64 10#u32 0#u64 0#u64 false]
    (by simp; scalar_tac)

def meterRow (i : PfcIngressState) : MeterRow :=
  ⟨i.controlled_link.val, i.control_channel_index.val, i.buffer_capacity_bytes.val.map UScalar.val,
    i.max_frame_bytes.val.map UScalar.val, i.xoff_threshold_bytes.val.map UScalar.val,
    i.xon_threshold_bytes.val.map UScalar.val, i.occupancy_bytes.val.map UScalar.val,
    i.pause_asserted.val⟩

def held : OrderedSet := ⟨[15#u64], by simp, by simp; scalar_tac⟩
def sets (s : OrderedSet) := class3 BoundedSet.empty s
def mask (s : OrderedSet) : Pfc.PauseMask := ({} : Pfc.PauseMask).insert 3 (s.values.map (·.val))

def snapshot (q : HostRole.Packets) (busy : PayloadId) (departed seq : U64)
    (holders : OrderedSet) (ms : Meters) : Snapshot :=
  ⟨14, 100, q.map dataRow, some busy.val, false, departed.val, 0, seq.val,
    (sets holders).val.map (fun s => s.values.map UScalar.val), ms.val.map meterRow⟩

def owner (time : U64) (phase : U16) (origin seq : U64) (kind : EventKind) (id : U64) : Event :=
  ⟨⟨time, phase, origin, seq⟩, 14#u64, kind, id⟩

def childRow (time : U64) (phase : U16) (seq : U64) (kind : EventKind)
    (target id : U64) : EventRow :=
  { eventRow ⟨⟨time, phase, 14#u64, seq⟩, target, kind, id⟩ with action := "child" }

def firstQueue := [inputA 36#u64, inputB 37#u64, inputA 54#u64, inputB 55#u64]
def pauseEvent := owner 6000#u64 0#u16 5#u64 14#u64 .RemoteArrival 72#u64
def pauseCut : Cut :=
  ⟨6000, snapshot firstQueue 19#u64 3#u64 12#u64 BoundedSet.empty (meters 2000#u64 false),
    snapshot (firstQueue.tail ++ [crossed, inputB 73#u64]) 36#u64 4#u64 16#u64 BoundedSet.empty
      (meters 2000#u64 true),
    [dataRow crossed, dataRow (inputB 73#u64)],
    [eventRow pauseEvent, childRow 6064#u64 0#u16 12#u64 .RemoteArrival 5#u64 230#u64,
      eventRow (owner 6000#u64 0#u16 7#u64 14#u64 .RemoteArrival 73#u64),
      eventRow (owner 6000#u64 1#u16 14#u64 10#u64 .TxComplete 19#u64),
      childRow 6000#u64 2#u16 13#u64 .TxReady 14#u64 36#u64,
      eventRow (owner 6000#u64 2#u16 14#u64 13#u64 .TxReady 36#u64),
      childRow 7000#u64 1#u16 14#u64 .TxComplete 14#u64 36#u64,
      childRow 7000#u64 0#u16 15#u64 .RemoteArrival 15#u64 36#u64],
    [⟨230, 0, 64, 5, 3, true⟩],
    [⟨0, 0, 5, 3, false, 1000, 2000, 3000, false, true, some true⟩,
     ⟨3, 0, 5, 3, true, 1000, 3000, 2000, true, true, none⟩]⟩

def secondQueue := [crossed, inputB 73#u64, inputA 90#u64, inputB 91#u64, inputB 109#u64,
  inputB 127#u64]
def drainQueue := secondQueue ++ [inputB 145#u64]
def resumeEvent := owner 10000#u64 2#u16 14#u64 25#u64 .TxReady 72#u64
def resumeCut : Cut :=
  ⟨10000, snapshot secondQueue 55#u64 7#u64 25#u64 BoundedSet.empty (meters 2000#u64 true),
    snapshot drainQueue.tail 72#u64 8#u64 29#u64 BoundedSet.empty (meters 1000#u64 false),
    [dataRow (inputB 145#u64)],
    [eventRow (owner 10000#u64 0#u16 7#u64 26#u64 .RemoteArrival 145#u64),
      eventRow (owner 10000#u64 1#u16 14#u64 23#u64 .TxComplete 55#u64),
      childRow 10000#u64 2#u16 25#u64 .TxReady 14#u64 72#u64, eventRow resumeEvent,
      childRow 10064#u64 0#u16 26#u64 .RemoteArrival 5#u64 482#u64,
      childRow 11000#u64 1#u16 27#u64 .TxComplete 14#u64 72#u64,
      childRow 11000#u64 0#u16 28#u64 .RemoteArrival 15#u64 72#u64],
    [⟨482, 0, 64, 5, 3, false⟩], [⟨2, 0, 5, 3, true, 1000, 2000, 1000, true, false, some false⟩]⟩

def thirdQueue := Fifo.pause.waiting
def bypassQueue := thirdQueue ++ [inputB 181#u64]
def completionEvent := owner 12000#u64 1#u16 14#u64 30#u64 .TxComplete 73#u64
def bypassEvent := owner 12000#u64 2#u16 14#u64 32#u64 .TxReady 91#u64
def bypassCut : Cut :=
  ⟨12000, snapshot thirdQueue 73#u64 9#u64 32#u64 held (meters 1000#u64 false),
    snapshot (bypassQueue.eraseIdx 1) 91#u64 10#u64 35#u64 held (meters 1000#u64 false),
    [dataRow (inputB 181#u64)],
    [eventRow (owner 12000#u64 0#u16 7#u64 32#u64 .RemoteArrival 181#u64), eventRow completionEvent,
      childRow 12000#u64 2#u16 32#u64 .TxReady 14#u64 91#u64, eventRow bypassEvent,
      childRow 13000#u64 1#u16 33#u64 .TxComplete 14#u64 91#u64,
      childRow 13000#u64 0#u16 34#u64 .RemoteArrival 15#u64 91#u64], [], []⟩

private def lane (source target link delay : U64) : RemoteChannel :=
  ⟨source, target, link, .RemoteArrival, delay⟩

def channels : Slice RemoteChannel :=
  Slice.from [
    lane 0#u64 5#u64 0#u64 1000#u64, lane 1#u64 7#u64 1#u64 1000#u64,
    lane 3#u64 11#u64 3#u64 1000#u64, lane 5#u64 14#u64 5#u64 1000#u64,
    lane 7#u64 14#u64 7#u64 1000#u64, lane 8#u64 2#u64 8#u64 1000#u64,
    lane 11#u64 15#u64 11#u64 1000#u64, lane 14#u64 15#u64 14#u64 1000#u64,
    lane 15#u64 8#u64 15#u64 1000#u64, lane 14#u64 5#u64 12#u64 64#u64,
    lane 14#u64 7#u64 13#u64 64#u64, lane 15#u64 11#u64 16#u64 64#u64,
    lane 15#u64 14#u64 17#u64 64#u64, lane 8#u64 15#u64 9#u64 64#u64]
    (by simp; scalar_tac)

private def link (id target : U64) : LinkDescriptor :=
  ⟨id, id, target, 8000000000#u64, 0#u64⟩

def links : Slice LinkDescriptor :=
  Slice.from [
    link 0#u64 4#u64, link 1#u64 6#u64, link 2#u64 8#u64, link 3#u64 10#u64,
    link 4#u64 0#u64, link 5#u64 12#u64, link 6#u64 1#u64, link 7#u64 13#u64,
    link 8#u64 2#u64, link 9#u64 15#u64, link 10#u64 3#u64, link 11#u64 16#u64,
    link 12#u64 5#u64, link 13#u64 7#u64, link 14#u64 17#u64, link 15#u64 9#u64,
    link 16#u64 11#u64, link 17#u64 14#u64] (by simp; scalar_tac)

def captured : Capture :=
  ⟨18, 10, [flowRow flow0, flowRow flow1],
    channels.val.map (fun c => [c.source.val, c.target.val, c.link.val, c.min_delay_ns.val]),
    links.val.map (fun l => [l.id.val, l.source.val, l.target.val, l.rate_bps.val, l.propagation_ns.val]),
    [pauseCut, resumeCut, bypassCut]⟩

end PfcControl.Switch.Witness
