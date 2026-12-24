import Mathlib.Data.Finset.Sort
import Mathlib.Data.Finset.Union
import Mathlib.Data.Fintype.Basic

/-!
# The network card of a host serves its waiting senders in turn

A RoCE sender builds a packet only when the network card of its host is free and it is the sender's
turn. Until then the sender waits at the card. This file defines who waits and who is next.

**Places.** Each sender of a host has a place, its position in the list of senders of the host. The
queue of the host, which holds the TCP packets and the packets of plain sources, takes part like one
more sender. Its place is after all others, and its class is that of its first packet that may leave.
ACKs, NACKs and CNPs are not part of the round: the card sends them first.

**Source.** `RdmaEgressQueue::GetNextQindex` in the simulator of the HPCC authors
(`alibaba-edu/High-Precision-Congestion-Control` at `9f4be2a9`,
`simulation/src/point-to-point/model/qbb-net-device.cc`). It takes the first queue pair after the one
served last (`m_rrlast`) that can send and whose class is not paused, and it wraps around at the end.

## Differences from the source

* **Who waits.** The simulator asks every queue pair whether its turn has come and its window is open. In
  Days, a sender joins the card when both hold. Only its own reply or timeout takes it out again before
  it is served. So a rate that falls while the sender waits counts after its next packet.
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

/-- Who waits for the card, and where the round goes on. -/
structure Card where
  /-- The places that wait, by class. -/
  waiting : Class → Finset Nat := fun _ => ∅
  /-- Where the round goes on: one after the place that was served last. -/
  next : Nat := 0

namespace Card

/-- The place `p` begins to wait in the class `k`. -/
def join (c : Card) (k : Class) (p : Nat) : Card :=
  { c with waiting := Function.update c.waiting k (insert p (c.waiting k)) }

/-- The place `p` of the class `k` waits no longer. -/
def leave (c : Card) (k : Class) (p : Nat) : Card :=
  { c with waiting := Function.update c.waiting k ((c.waiting k).erase p) }

/-- The places that wait in a class that is not paused. -/
def ready (c : Card) (paused : Class → Bool) : Finset Nat :=
  ({k | paused k = false} : Finset Class).biUnion c.waiting

/-- **Whom the card chooses**: the first ready place from `next` on, or else the first of all. -/
def choose (c : Card) (paused : Class → Bool) : Option Nat :=
  let places := (c.ready paused).sort
  places.find? (c.next ≤ ·) <|> places.head?

/-- Who may send now: the chosen one, if the credit suffices for its packet. -/
def sends (c : Card) (paused : Class → Bool) (affords : Nat → Bool) : Option Nat :=
  (c.choose paused).filter affords

/-- The place `p` is served. The sender leaves the card by `leave` if it has to wait for its next
    packet. -/
def serve (c : Card) (p : Nat) : Card := { c with next := p + 1 }

end Card

end CardSpec
