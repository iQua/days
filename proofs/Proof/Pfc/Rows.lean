import Proof.Pfc.PortStateOrdered

/-! Rows of the captures that the Rust tests of `tests/` write, and the
projections of events, flows, packets and controller sets to them. -/

namespace PfcControl.Rows

open Aeneas Aeneas.Std RustTime.event RustTime.image
open Reception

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

def holders (sets : Sets OrderedSet) : List (List Nat) :=
  sets.val.map fun s => (OrderedSet.ids s).map UScalar.val

def atThree {T : Type} (empty value : T) : Sets T :=
  Aeneas.Std.Array.from [empty, empty, empty, value, empty, empty, empty, empty] rfl

end PfcControl.Rows
