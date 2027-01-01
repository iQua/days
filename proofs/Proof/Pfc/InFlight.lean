import DaysExecutor.Image
import LeanGuard.Days.LinkState

/-!
# PFC control order across a checkpoint

[IEEE Std 802.1Qbb-2011](https://standards.ieee.org/ieee/802.1Qbb/4361/),
§§36.1.3 and 36.2.1, describes a peer's per-priority inhibition request.
Annex O discusses capacity while the peer reacts. The checkpoint rule
below is specific to Days.

## Differences from the standard

* Each downstream egress monitors waiting bytes per ingress and priority.
  XOFF and XON are edges. There are no pause quanta, expiry or refresh timers.
* One controller assigns its own pause bit. Each 64-byte command travels
  on a dedicated reverse lane with a fixed delay. At equal arrival times
  its imported commands precede its freshly numbered commands.
* Days can import a sequence of assignments without the events that
  produced them. The last assignment must match the joint request. An import
  must also rule out overtaking by a new edge on the same lane and class.

## Days sources and assumptions

* days-gpu `evidence/P10c/pfc-design.md`, “F4 service semantics” and
  “Threshold and occupancy transitions”. An asserted monitor can next
  release at service start. An unasserted one can next pause on admission.
* `docs/content/docs/network/pfc.mdx`, “Step by step”, and
  `docs/content/docs/design/events.mdx`, “The key of an event” and “Whole nanoseconds”. A link
  serializes one packet at a time. By time t it can have delivered at
  most its bit rate times the available transmission interval, rounded
  down to whole bytes after accounting for propagation.

Consider one enabled monitor. Its pending controls are in event order.
The arrivals below are routed frames already on the wire for this
monitor and class. The port that must start service next is the
controller for XON, the upstream transmitter for XOFF. Its availability
includes the end of any transmission in progress. The bound deliberately
allows the entire remaining line rate to go to this class and ignores
possible drops, further pauses and competing service.
-/

namespace PfcControl.InFlight

open DaysExecutor
open LeanGuard.Days.LinkReplay (Monitor)

structure Lane where
  controlled : LinkDescriptor
  reverseDelay : Nat
  lastDelivery : Nat
  firstEvent : Nat
  portFree : Nat
  deriving Repr

/-- Time and bytes of each imported arrival, with multiplicity. -/
abbrev Wire := List (Nat × Nat)

def arrivingBy (wire : Wire) (t : Nat) : Nat :=
  ((wire.filter fun a => decide (a.1 ≤ t)).map Prod.snd).sum

def lineBytes (lane : Lane) (t : Nat) : Nat :=
  let span := t - lane.portFree - lane.controlled.propagationNs
  lane.controlled.rateBps * span / 8000000000

/-- Upper bound on the opportunities for the first edge after import. -/
def possible (lane : Lane) (m : Monitor) (wire : Wire) (t : Nat) : Bool :=
  decide (lane.firstEvent ≤ t) &&
    if m.asserted then decide (lane.portFree ≤ t)
    else decide (m.xoff ≤ m.occupancy + arrivingBy wire t + lineBytes lane t)

/-- Every new edge would reach the peer at or after the imported prefix. -/
def Ordered (lane : Lane) (m : Monitor) (wire : Wire) : Prop :=
  ∀ t, possible lane m wire t → lane.lastDelivery ≤ t + lane.reverseDelay

/-- It suffices to check the final instant at which an edge could overtake. -/
def accepts (lane : Lane) (m : Monitor) (wire : Wire) : Bool :=
  decide (lane.lastDelivery ≤ lane.reverseDelay) ||
    !possible lane m wire (lane.lastDelivery - lane.reverseDelay - 1)

/-- The adaptive check does not try to infer which port will be free
    first. Even an edge at the first event must follow the imported
    prefix. Equality is safe by the origin sequence order. -/
def Short (first last delay : Nat) : Prop :=
  ∀ t, first ≤ t → last ≤ t + delay

theorem short_iff (first last delay : Nat) :
    Short first last delay ↔ last - delay ≤ first := by
  constructor
  · intro all
    have atFirst := all first (Nat.le_refl _)
    omega
  · intro safe t h
    omega

theorem Short.ordered {lane : Lane} (safe : Short lane.firstEvent lane.lastDelivery lane.reverseDelay)
    (m : Monitor) (wire : Wire) : Ordered lane m wire := by
  intro t possible
  exact safe t (of_decide_eq_true (Bool.and_eq_true_iff.mp possible).1)

end PfcControl.InFlight
