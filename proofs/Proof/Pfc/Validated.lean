import Proof.Pfc.InFlight

/-!
# PFC at a Days checkpoint

[IEEE Std 802.1Qbb-2011](https://standards.ieee.org/ieee/802.1Qbb/4361/),
§§36.1.3 and 36.2.1 specify per-priority inhibition. Annex O discusses
the bytes still in transit during the reaction interval.

## Differences from the standard

* Days uses eight classes, waiting bytes, hysteresis, and one assignment
  per XOFF or XON edge. There are no pause quanta, refreshes or expiry.
* A downstream egress controls the upstream port over its own fixed-delay
  lane. Several egresses can independently inhibit one priority. Control
  frames are 64 bytes and bypass the reverse data queue.
* Checkpoint replay, traffic forecasts, the event phases, and the finite
  sequence and time domains are simulator conventions.

## Days sources

* `docs/content/docs/configuration/l2.mdx`, “Days PFC”, and days-gpu
  `evidence/P10c/pfc-design.md`, “F4 service semantics” and “Headroom
  derivation”, define link-wide size bounds, route-selected controller
  work and node-strided control payloads.
* days-gpu `evidence/P15/hostpfc-design.md`, §§1–3, gives the host pause
  and wake rules. `docs/content/docs/components/packet.mdx`, “Time and
  order”, specifies serialization, phases and key order.
* days-gpu `evidence/proof/coverage/M9/admission/README.md` describes
  imported TCP suffixes, late replies, split priorities and pending
  assignments. `Proof.Pfc.InFlight` defines the checkpoint order test.

The ordinary route and transport inputs describe remaining packet
opportunities, including retransmissions, whatever produced the image.
A bound need not predict which opportunities survive contention or drops.
-/

namespace PfcControl.Validated

open DaysExecutor

/-- A control message must return to the owner of the forward port.
Physical co-location suffices at a switch split across several LPs. -/
def connected (site : NodeId → Nat) (controller : NodeId)
    (forward reverse : LinkDescriptor) (channel : RemoteChannel) : Bool :=
  decide (site forward.physicalTarget = site controller ∧
    site reverse.source = site controller ∧
    site reverse.physicalTarget = site forward.source ∧
    channel.link = reverse.id ∧ channel.source = controller ∧
    channel.target = forward.source ∧ channel.eventKind = .remoteArrival ∧
    channel.minDelayNs = linkDelayNs reverse 64)

/-- Replay only the assignments to this controller's bit, in event order.
Both PAUSE and RESUME are idempotent. -/
def reconciled (held asserted : Bool) (commands : List Bool) : Bool :=
  commands.foldl (fun _ value => value) held == asserted

/-- A host can send fresh traffic, retransmit already issued bytes or
answer data still in the network. The two directions have independent
class and size bounds. TCP uses the data class even on the return trip. -/
inductive Source where
  | constant (packet : Nat)
  | rate (packet unsent : Nat)
  | dcqcn (packet unsent cnp : Nat) (markable : Bool)
  | tcp (mss suffix ack : Nat) (outstanding resident : Bool)
  | roce (mtu unacked reply : Nat) (outstanding resident : Bool)
  | hpcc (mtu unacked intWire reply : Nat) (outstanding resident : Bool)
  deriving Repr

/-- `executable` includes a restartable source. The TCP suffix is the
largest retransmittable segment after trimming acknowledged bytes.
For RoCE, unacknowledged bytes include unsent bytes. -/
def offers (s : Source) (executable reply : Bool) (bytes : Nat) : Bool :=
  match s, reply with
  | .constant packet, false => executable && decide (bytes ≤ packet)
  | .rate packet rest, false | .dcqcn packet rest .., false
  | .roce packet rest .., false => executable && decide (bytes ≤ packet ∧ bytes ≤ rest)
  | .hpcc packet rest intWire .., false =>
      executable && decide (bytes ≤ min (min packet rest + intWire) (2 ^ 64 - 1))
  | .tcp mss suffix _ issued _, false =>
      (executable && decide (bytes ≤ mss)) || (issued && decide (bytes ≤ suffix))
  | .tcp _ _ ack issued resident, true | .roce _ _ ack issued resident, true
  | .hpcc _ _ _ ack issued resident, true =>
      (executable || issued || resident) && decide (bytes = ack)
  | .dcqcn _ _ cnp markable, true => (executable || markable) && decide (bytes = cnp)
  | _, true => false

/-- Remaining occurrences on a route entering one monitor. A resident
contributes in its actual class, even generic feedback in the data class.
Newly generated replies use the configured return class. -/
structure Traffic where
  priority : Nat
  packets : Nat
  deriving DecidableEq, Repr

def Traffic.monitored (t : Traffic) (enabled : Nat → Bool) : Nat :=
  if enabled t.priority then t.packets else 0

/-- An asserted monitor can still release without receiving another
packet. An initially clear one needs at least one matching arrival. -/
def active (enabled asserted : Nat → Bool) (traffic : List Traffic) (p : Nat) : Bool :=
  enabled p && (asserted p || traffic.any fun t => t.priority == p && t.packets != 0)

/-- A crossing packet can incur one PAUSE and the matching release.
Also reserve for each assertion carried across the checkpoint. -/
def budget (enabled asserted : Nat → Bool) (traffic : List Traffic) : Nat :=
  2 * (traffic.map (fun t => t.monitored enabled)).sum +
    ((List.range 8).filter fun p => enabled p && asserted p).length

/-- Each occurrence is counted separately, including simultaneous arrivals
with equal sizes. The event list is in key order. -/
structure Pending where
  event : Event
  incoming : Option LinkId
  priority : Nat
  bytes : Nat
  deriving Repr

def wire (controller : NodeId) (link : LinkId) (priority : Nat)
    (pending : List Pending) : InFlight.Wire :=
  (pending.filter fun e => e.event.kind == .remoteArrival && e.event.target == controller &&
    e.incoming == some link && e.priority == priority).map fun e => (e.event.key.timeNs, e.bytes)

/-- A busy port owns exactly one completion, an idle one none. -/
def free (first : Nat) (owner : NodeId) (pending : List Pending) : Nat :=
  (pending.filter fun e => e.event.kind == .txComplete && e.event.target == owner).foldl
    (fun t e => max t e.event.key.timeNs) first

/-- A RESUME brought in from the checkpoint can cost a wake by itself.
A wasted runtime RESUME needs a competing PAUSE on a different lane.
Each such race spends a distinct frame outside any single chosen lane. -/
structure LaneWork where
  fresh : Nat
  imported : List Bool
  deriving Repr

def LaneWork.racers (l : LaneWork) : Nat :=
  l.fresh + (l.imported.filter id).length

def wakeups (lanes : List LaneWork) : Nat :=
  (lanes.map fun l => (l.imported.filter (!·)).length).sum +
    ((lanes.map LaneWork.racers).sum - (lanes.map LaneWork.racers).foldl max 0)

/-- A transmission can need a readiness event, completion and arrival.
Every slot in this origin interval must support another cursor advance.
Switches issuing controls must also be able to name each possible frame. -/
def fits (node nodes next transmissions emissions : Nat) (controls : Bool) : Prop :=
  ∀ i, i < 3 * transmissions + emissions →
    next + i + 1 < 2^64 ∧ (controls → (next + i) * nodes + node < 2^64)

end PfcControl.Validated
