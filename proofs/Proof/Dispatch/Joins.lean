import Proof.Dispatch.Serve
import Proof.Dispatch.Once

/-! # Packets join a host's queue

Four host arms put packets into their own transmit queue: `host_packet_arrival`
(the packet of the event, and TCP's first window), `host_pacing_timer`,
`host_retransmission_timeout` and `host_remote_arrival` (feedback, and what an
acknowledgment releases). Their protocol steps differ. What the machine sees of
them is the same, and `Joins` states it once. -/

namespace DispatchProof.Model

open Aeneas Aeneas.Std RustTime DaysExecutor DispatchSpec EventProof FelProof.Live

variable {R : NodeKind → Type}

/-- **What an arm chooses.** -/
structure Join where
  /-- The packet of the event waits here (a packet's arrival at its source). -/
  stays : Bool
  /-- The new packets that wait here, in the order in which they are made. -/
  fresh : List Nat
  /-- The new packets that an event of this call brings here later. -/
  later : List Nat
  /-- The new packets that carry the CE bit of the event (DCTCP's echo). -/
  echo : List Nat
  /-- The queue after the call. -/
  queue : List Nat

/-- The packet of the event, if it waits here. -/
def Join.own (j : Join) (a : Raw) : List Nat := if j.stays then [a.payload.val] else []

/-- The CE bit of a packet that waits after the call. -/
def Join.bit (j : Join) (a : Raw) (mark : Bool) (marks : List Nat) (p : Nat) : Bool :=
  marks.contains p || mark && (j.own a ++ j.echo).contains p

/-- The CE marks after the call, in the order of the wire. -/
def Join.marks (j : Join) (a : Raw) (mark : Bool) (busy : Option Nat) (marks : List Nat) : List Nat :=
  j.queue.filter (j.bit a mark marks) ++ busy.toList.filter marks.contains

/-- A child that stays at this LP: a wake, a timer, or a later packet of `j`. -/
def Join.Own (j : Join) (a : Raw) (r : Recorded) : Prop :=
  r.event.target = a.target ∧ r.marked = false ∧
    (r.event.kind = .TxReady ∨ r.event.kind = .PacingTimer ∨ r.event.kind = .RetransmissionTimeout ∨
      r.event.kind = .PacketArrival ∧ r.event.payload.val ∈ j.later)

/-- **Packets join the queue of host `n`.** `from'` and `to'` are the LP's
    counter of packet ids before and after the call. -/
structure Joins (image : SimulationImage (family R)) (n : NodeDescriptor) (a : Raw) (mark : Bool)
    (from' to' : Nat) (q : List Nat) (busy : Option Nat) (marks : List Nat) (j : Join)
    (rows : List Recorded) : Prop where
  /-- Only an arrival at the source leaves its packet here, and it was not here. -/
  stays : j.stays = true → a.kind = .PacketArrival ∧ a.payload.val ∉ q ++ busy.toList
  /-- The packets that waited still wait, and `j`'s packets join at any place. -/
  order : j.queue.Perm (q ++ j.own a ++ j.fresh)
  /-- Every new packet has its own id, and the LP's counter makes it. -/
  grows : from' ≤ to'
  distinct : (j.fresh ++ j.later).Nodup
  counted : ∀ p ∈ j.fresh ++ j.later, p % image.nodes.length = n.id ∧
    from' ≤ p / image.nodes.length ∧ p / image.nodes.length < to'
  /-- No packet of the LP or of the event has a new packet's id. -/
  unused : ∀ p ∈ j.fresh ++ j.later, p ∉ q ++ busy.toList ∧ p ≠ a.payload.val
  /-- An echo is new feedback of the flow whose marked data packet arrives. -/
  echo : ∀ p ∈ j.echo, p ∈ j.fresh ∧ a.kind = .RemoteArrival ∧
    (image.packetIdentity a.payload.val).kind = .data ∧ (image.packetIdentity p).kind = .feedback ∧
    (image.packetIdentity p).flow = (image.packetIdentity a.payload.val).flow
  /-- Each later packet comes with one event. -/
  brought : rows.filterMap (fun r => match r.event.kind with
    | .PacketArrival => some r.event.payload.val
    | _ => none) = j.later
  children : ∀ r ∈ rows, j.Own a r

end DispatchProof.Model
