import Proof.Pfc.HostRoleCapture

/-! Raw owner state, dispatch, children and Full diagnostics in tests/roce_witness.rs.
The fixture has one pair and no link gate, stage, NACK mark or other transfer. -/

namespace RoceProof.Witness

open Aeneas Aeneas.Std RustTime.event RustTime.image RustTime.dcqcn
open PfcControl.HostRole.Witness (EventRow FlowRow PacketRow StateRow eventRow packetRow
  flowRow stateRow clearPort emptyIndex)

structure PairRow where
  sender : StateRow
  receiver : List Nat
  source : List Nat
  target : List Nat
  deriving DecidableEq

structure Control where
  kind : String
  bound : Nat
  frozen : Bool
  counts : List Nat
  deriving DecidableEq

structure StepRow where
  event : EventRow
  children : List EventRow
  kind : String
  before : PairRow
  after : PairRow
  input : PacketRow
  output : Option PacketRow
  echo : Option Bool
  ack : Option Nat
  rate : Option Nat
  control : List Control
  deriving DecidableEq

structure Capture where
  steps : List StepRow
  flow : FlowRow
  stop : Nat
  nodes : Nat
  deriving DecidableEq

structure Counters where
  next : U64
  sourced : U64
  received : U64

def Counters.row (c : Counters) := [c.next.val, c.sourced.val, c.received.val]

structure Pair where
  g : FlowGeneratorState
  r : RoceGenerator
  peer : RoceReceiverState
  src : Counters
  dst : Counters

def Pair.row (p : Pair) : PairRow :=
  let s := p.peer
  let raw := stateRow clearPort emptyIndex p.g p.r
  ⟨{raw with holders := [], parked := []}, [s.flow.val, s.total_bytes.val, s.expected_psn.val,
    s.ack_every_packets.val, s.packets_since_ack.val, s.ack_size_bytes.val, s.nack_interval_ns.val,
    s.duplicate_ack.toNat], p.src.row, p.dst.row⟩

def dispatch (e : Event) : EventRow :=
  match e.kind with
  | .RetransmissionTimeout => {eventRow e with kind := "timeout"}
  | _ => eventRow e

def child (e : Event) : EventRow := {dispatch e with action := "child"}

end RoceProof.Witness
