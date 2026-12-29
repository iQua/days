import Proof.Sp.Record
import Proof.Sp.Select
import Proof.Pfc.SwitchCapture
import Proof.Pfc.ValidatedCapture

/-! Raw cut inputs and their observations. The checked-in Rust witness
restarts unedited Scalar state and emits this data for comparison.
The packet columns are computed from the specification and typed
descriptors, independently of the CSV writer. -/
namespace SpProof.Witness

open Aeneas Aeneas.Std RustTime.event RustTime.image
open PfcControl.Switch.Witness
open PfcControl.Reception.Witness.Fifo (flow0 flow1)
open PfcControl.Rows (EventRow eventRow FlowRow flowRow)

structure ServiceCut where
  priorities : List Nat
  slot : Nat
  seed : Nat
  egress : List Nat
  flows : List FlowRow
  before : Snapshot
  after : Snapshot
  departing : List Nat
  arrivals : List (List Nat)
  events : List EventRow
  rows : List (List String)
  deriving DecidableEq

structure Feedback where
  flow : FlowRow
  priorities : List Nat
  links : Nat
  slots : List (List Nat)
  pending : List (List Nat)
  ack : List Nat
  timer : List Nat
  rows : List (List String)
  deriving DecidableEq

structure Capture where
  bypass : ServiceCut
  ties : ServiceCut
  feedback : Feedback
  deriving DecidableEq

def priorities := Slice.from [2#u64, 1#u64] (by simp; scalar_tac)
def initialQueue := [inputB 1#u64, inputB 19#u64, inputB 37#u64, inputB 55#u64, inputB 73#u64]
def high := inputA 90#u64
def low := inputB 91#u64
def physical := high :: (initialQueue ++ [low])
def history := initialQueue ++ [high, low]
def finalQueue := high :: (initialQueue.tail ++ [low])

def firstIn := owner 7000#u64 0#u16 5#u64 17#u64 .RemoteArrival 90#u64
def secondIn := owner 7000#u64 0#u16 7#u64 17#u64 .RemoteArrival 91#u64
def doneEvent := owner 7000#u64 1#u16 14#u64 13#u64 .TxComplete 72#u64
def ready := owner 7000#u64 2#u16 14#u64 15#u64 .TxReady 1#u64

def split : FlowDescriptor :=
  ⟨0#u64, 0#u64, 1#u64, 0#u8, 1#u8, false,
    alloc.vec.Vec.from [0#u64, 3#u64, 4#u64] (by simp; scalar_tac),
    alloc.vec.Vec.from [1#u64, 5#u64, 2#u64] (by simp; scalar_tac)⟩
def ackHeader : RoceAckHeader :=
  { acknowledgment := 1000#u64, echoed_sent_time_ns := 0#u64,
    acknowledged_bytes := 1000#u32, ce_echo := true }
def ack : PacketDescriptor :=
  { id := 1#u64, flow := split.id, size_bytes := 64#u64, ecn_marked := false,
    kind := .RoceAck ackHeader }
def timer : PacketDescriptor :=
  { id := 0#u64, flow := split.id, size_bytes := 0#u64, ecn_marked := false,
    kind := .RocePacingTimer }
def splitPackets := [timer, ack]
def feedbackTable := Slice.from [7#u64] (by simp; scalar_tac)
def complete : Event := ⟨⟨758#u64, 1#u16, 2#u64, 1#u64⟩, 2#u64, .TxComplete, ack.id⟩

def splitEvents : List Event := [complete,
  ⟨⟨800#u64, 1#u16, 0#u64, 2#u64⟩, 0#u64, .PacingTimer, timer.id⟩,
  ⟨⟨858#u64, 0#u16, 2#u64, 2#u64⟩, 0#u64, .RemoteArrival, ack.id⟩]

private def eventCode : EventKind → Nat
  | .PacketArrival => 0
  | .TxReady => 1
  | .TxComplete => 2
  | .RemoteArrival => 3
  | .RetransmissionTimeout => 4
  | .PacingTimer => 5

private def columns (e : Option Event) : List String :=
  match e with
  | none => ["", "", "", ""]
  | some a => [a.key.time_ns.val, a.key.phase.val, a.key.origin_node.val,
      a.key.origin_seq.val].map toString

private def row (node : Nat) (rate : Option Nat) (t : Slice U64) (e : Option Event) (kind : String)
    (deadline : Option Nat) (x : Entry) : List String :=
  let p := project t x
  columns e ++ [kind, toString (SpSpec.schedulerId node 0), toString (table t).length,
    toString p.key.2, toString p.key.1, toString p.classId, toString p.priority,
    toString p.sizeBytes, (deadline.map toString).getD "", toString node, "0"] ++
    match rate with
    | none => []
    | some r => [toString p.pfcPriority, toString r]

def pausedRows : List (List String) :=
  let data := row 14 (some 8000000000) priorities
  [["", "", "", "", "initial_pause", toString (SpSpec.schedulerId 14 0),
      "", "", "", "", "", "", "", "14", "0", "3", "8000000000"],
    data none "initial_in_service" (some 7000) crossed] ++
    initialQueue.map (data none "initial_queued" none) ++
    [data (some firstIn) "enqueue" none high, data (some secondIn) "enqueue" none low,
      data (some doneEvent) "depart" (some 7000) crossed,
      data (some ready) "schedule" (some 8000) (inputB 1#u64)]

def outbound := PfcControl.Validated.Witness.link 14#u64 17#u64

def bypassCut : ServiceCut :=
  ⟨table priorities, 10, 16,
    [outbound.id.val, outbound.source.val, outbound.target.val,
      outbound.rate_bps.val, outbound.propagation_ns.val],
    [flowRow flow0, flowRow flow1],
    snapshot initialQueue 72#u64 4#u64 15#u64 held (meters 0#u64 false),
    snapshot finalQueue 1#u64 5#u64 18#u64 held (meters 1000#u64 false),
    dataRow crossed, [dataRow high, dataRow low], [firstIn, secondIn, doneEvent, ready].map eventRow, pausedRows⟩

def feedbackCut : Feedback :=
  let data := row 2 (some 100000000000) feedbackTable
  let time := complete.key.time_ns.val
  ⟨flowRow split, table feedbackTable, 6, [[5, 5, 0], [2, 2, ack.id.val + 1]],
    splitEvents.map (fun e => [e.target.val, e.payload.val, e.key.time_ns.val, e.key.phase.val,
      e.key.origin_node.val, e.key.origin_seq.val, eventCode e.kind]),
    [ack.id.val, ack.flow.val, ack.size_bytes.val, ackHeader.acknowledgment.val,
      ackHeader.echoed_sent_time_ns.val, ackHeader.acknowledged_bytes.val,
      if ackHeader.ce_echo then 1 else 0],
    [timer.id.val, timer.flow.val, timer.size_bytes.val, if timer.ecn_marked then 1 else 0],
    [data none "initial_in_service" (some time) (split, ack),
      data (some complete) "depart" (some time) (split, ack)]⟩

def tiedTable := alloc.vec.Vec.from [7#u64, 7#u64] (by simp; scalar_tac)
def tieLink := PfcControl.Validated.Witness.link 11#u64 8#u64
def tieFlowA : FlowDescriptor :=
  ⟨0#u64, 0#u64, 2#u64, 0#u8, 0#u8, false,
    alloc.vec.Vec.from [0#u64, 4#u64, 11#u64, 7#u64] (by simp; scalar_tac),
    alloc.vec.Vec.from [2#u64, 8#u64, 9#u64, 3#u64] (by simp; scalar_tac)⟩
def tieFlowB : FlowDescriptor :=
  ⟨1#u64, 1#u64, 2#u64, 0#u8, 0#u8, false,
    alloc.vec.Vec.from [1#u64, 6#u64, 11#u64, 7#u64] (by simp; scalar_tac),
    alloc.vec.Vec.from [2#u64, 8#u64, 10#u64, 5#u64] (by simp; scalar_tac)⟩
def long (id : U64) : Entry := (tieFlowA, ⟨id, 0#u64, 1000#u64, false, .Data⟩)
def short (id : U64) : Entry := (tieFlowB, ⟨id, 1#u64, 500#u64, false, .Data⟩)
def tiedQueue := [long 12#u64, short 49#u64, short 61#u64]
def tiedRest := [short 49#u64, short 61#u64, long 24#u64]
def tieIn : Event := ⟨⟨4000#u64, 0#u16, 4#u64, 8#u64⟩, 11#u64, .RemoteArrival, 24#u64⟩
def tieDone : Event := ⟨⟨4000#u64, 1#u16, 11#u64, 13#u64⟩, 11#u64, .TxComplete, 37#u64⟩
def tieReady : Event := ⟨⟨4000#u64, 2#u16, 11#u64, 15#u64⟩, 11#u64, .TxReady, 12#u64⟩

def tiesCut : ServiceCut :=
  let data := row 11 none tiedTable.deref
  ⟨table tiedTable.deref, 8, 16,
    [tieLink.id.val, tieLink.source.val, tieLink.target.val,
      tieLink.rate_bps.val, tieLink.propagation_ns.val],
    [flowRow tieFlowA, flowRow tieFlowB],
    ⟨11, 100, tiedQueue.map dataRow, some 37, false, 4, 0, 15, [], []⟩,
    ⟨11, 100, tiedRest.map dataRow, some 12, false, 5, 0, 18, [], []⟩,
    dataRow (short 37#u64), [dataRow (long 24#u64)], [tieIn, tieDone, tieReady].map eventRow,
    [data none "initial_in_service" (some 4000) (short 37#u64)] ++
      tiedQueue.map (data none "initial_queued" none) ++
      [data (some tieIn) "enqueue" none (long 24#u64),
        data (some tieDone) "depart" (some 4000) (short 37#u64),
        data (some tieReady) "schedule" (some 5000) (long 12#u64)]⟩

def captured : Capture := ⟨bypassCut, tiesCut, feedbackCut⟩

end SpProof.Witness
