import Mathlib.Data.Finset.Sort
import Mathlib.Data.Finset.Union
import Mathlib.Data.Fintype.Basic

/-!
# The network card of a host serves its waiting senders in turn

A RoCE sender builds a packet only when the network card of its host is free and it is the sender's
turn. Until then the sender waits at the card. This file defines who waits and who is next.

**Places.** Each sender of a host has a place, its position in the list of senders of the host. The
host also has a queue of finished packets. ACKs and NACKs stand first in it, and the card sends
them before all others. If the queue starts with a TCP packet or a packet of a plain source, it takes
part like one more sender, whose place is after all others.

**Source.** `RdmaEgressQueue::GetNextQindex` in the simulator of the HPCC authors
(`alibaba-edu/High-Precision-Congestion-Control` at `9f4be2a9`,
`simulation/src/point-to-point/model/qbb-net-device.cc`). It takes an ACK
first (`m_ackQ`). Otherwise it takes the first queue pair after the one served last (`m_rrlast`) that can
send and whose class is not paused, and it wraps around at the end.

## Differences from the source

* **Who waits.** The simulator asks every queue pair whether its turn has come and its window is open. In
  Days, a sender joins the card when both hold. Only its own reply or timeout takes it out again before
  it is served. So a rate that falls while the sender waits counts after its next packet.
* **Order of senders.** The simulator appends a queue pair when its flow starts
  (`AddQp` in `rdma-queue-pair.cc`). Days assigns places in
  the scenario's canonical flow order, independent of start time.
* **The first round.** It starts at place 0. In the simulator it starts at place 1.
* **Completed queue pairs.** The simulator removes them, and the later ones move up by one place. In Days
  a place never changes.
* **Other packets.** The simulator has no TCP packets and no plain sources at this port.
* **Link credit.** The simulator has none. In Days, if the credit does not suffice for the packet of the
  chosen sender, then the card waits for credit. It does not take another sender.
-/

namespace CardSpec

/-- A priority class of the link. -/
abbrev Class := Fin 8

/-- The first packet in the queue of the host whose class is not paused. -/
inductive Packet where
  /-- An ACK or a NACK. -/
  | control
  /-- A TCP packet or a packet of a plain source. -/
  | plain
  deriving DecidableEq

/-- Whom the card takes: the first packet of the queue, or the sender at a place, which then builds its packet. -/
inductive Choice where
  | queue
  | sender (place : Nat)
  deriving DecidableEq

/-- The place of a choice in the round. -/
def Choice.place (senders : Nat) : Choice → Nat
  | .queue => senders
  | .sender p => p

/-- Who waits for the card, and where the round goes on. -/
structure Card where
  /-- The places that wait, by class. -/
  waiting : Class → Finset Nat := fun _ => ∅
  /-- Where the round goes on: one after the sender that was served last, or 0 after the queue. -/
  next : Nat := 0

namespace Card

/-- The place `p` begins to wait in the class `k`. -/
def join (c : Card) (k : Class) (p : Nat) : Card :=
  { c with waiting := Function.update c.waiting k (insert p (c.waiting k)) }

/-- The place `p` of the class `k` waits no longer. -/
def leave (c : Card) (k : Class) (p : Nat) : Card :=
  { c with waiting := Function.update c.waiting k ((c.waiting k).erase p) }

/-- The places that the card may serve: those that wait in a class that is not paused, and the queue, with
    the place `senders`, if it starts with a plain packet. -/
def ready (c : Card) (senders : Nat) (paused : Class → Bool) (front : Option Packet) : Finset Nat :=
  ({k | paused k = false} : Finset Class).biUnion c.waiting ∪ if front = some .plain then {senders} else ∅

/-- The first of these places from `next` on, or else the first of all. -/
def first (c : Card) (places : Finset Nat) : Option Nat :=
  places.sort.find? (c.next ≤ ·) <|> places.sort.head?

/-- **Whom the card chooses**: the queue if it starts with a control packet, otherwise the first ready place. -/
def choose (c : Card) (senders : Nat) (paused : Class → Bool) (front : Option Packet) : Option Choice :=
  if front = some .control then some .queue
  else (c.first (c.ready senders paused front)).map fun p => if p = senders then .queue else .sender p

/-- Who may send now: the chosen one, if the credit suffices for its packet. -/
def sends (c : Card) (senders : Nat) (paused : Class → Bool) (front : Option Packet) (affords : Choice → Bool) :
    Option Choice :=
  (c.choose senders paused front).filter affords

/-- The round goes on after a service. The queue has the last place, so after it the round starts again. A sender
    then leaves the card by `leave`, unless its next turn is at or before the end of this transmission. A control
    packet does not change the card. -/
def serve (c : Card) : Choice → Card
  | .queue => { c with next := 0 }
  | .sender p => { c with next := p + 1 }

end Card

end CardSpec
