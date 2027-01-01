import Mathlib.Algebra.Order.Field.Rat
import LeanGuard.Days.SplitMix

/-!
# Admission, ECN marking and FIFO service at one egress queue

This file states what one Days egress queue does with its packets. It is
written from the definitions below and from the documented Days rules,
not from the Rust handlers.

* **Tail drop.** RFC 7567 (IETF recommendations regarding active queue
  management), §2 "The Need for Active Queue Management": a queue has a
  maximum length in packets, arrivals are accepted until it is reached and
  "the packet that arrived most recently (i.e., the one on the tail of the
  queue) is dropped when the queue is full". This technique "is known as
  'tail drop'".
* **ECN marking.** RFC 3168, §5: a router that would drop an ECN-capable
  packet for incipient congestion "MAY instead set the CE codepoint", the
  CE codepoint "SHOULD only be set if the router would otherwise have
  dropped the packet", and "Routers that have a packet arriving at a full
  queue drop the packet, just as they do in the absence of ECN".
* **The marking ramp.** Y. Zhu et al., "Congestion Control for Large-Scale
  RDMA Deployments", SIGCOMM 2015, §3.1 "CP Algorithm" and Figure 5
  ("Switch packet marking algorithm"): an arriving packet at an egress
  queue is ECN-marked using RED functionality with thresholds `Kmin` and
  `Kmax` and maximum probability `Pmax`; "to mimic DCTCP, we can set
  Kmin = Kmax = K, and Pmax = 1". S. Floyd and V. Jacobson, "Random Early
  Detection Gateways for Congestion Avoidance", IEEE/ACM Trans. Networking
  1(4), 1993, §4 "The RED algorithm": as the average queue size varies from
  `min_th` to `max_th`, "the packet-marking probability p_b varies linearly
  from 0 to max_p", and above the maximum threshold "every arriving packet
  is marked".
* **First come, first served.** Waiting packets leave in arrival order.
  Under PFC a paused priority is skipped (IEEE 802.1Qbb §8.6.8; see
  `Proof/Pfc/SwitchRole.lean`), so service takes the first eligible packet.
* **Days rules.** `docs/content/docs/network/queues.mdx`, "A packet arrives"
  and "The link becomes free"; `network/ecn.mdx`, "Step by step";
  `design/events.mdx`, "The key of an event" (event phases), "Whole
  nanoseconds" (service time) and "Random choices".
* **Counters.** RFC 2863 (The Interfaces Group MIB), §3.1.6 "Interface
  Numbering" (64-bit packet and octet counters) and §6, `ifInDiscards`:
  "The number of inbound packets which were chosen to be discarded even
  though no errors had been detected", and `ifHCOutOctets`: "The total
  number of octets transmitted out of the interface". A run keeps packets
  and bytes by disposition.
* **A mark persists.** RFC 3168, §5: "When a CE packet (i.e., a packet that
  has the CE codepoint set) is received by a router, the CE codepoint is
  left unchanged".
* **Records.** `docs/content/docs/reference/output.mdx`, "departures.csv",
  "arrivals.csv" (with the four dispositions of a run without trimming) and
  "packets.csv" (one row for each observed packet), and
  `reference/transitions.mdx`, "fifo.csv" (event kinds `enqueue`, `schedule`
  and `depart`). Unmonitored FIFO events use priority zero. LeanGuard's
  `FifoEventLog.lean` reads the same rows: paused priorities strictly
  increase, lie below 8 and are empty without a monitor.

## Differences from the standard

* The ramp reads the **instantaneous** byte depth after admission,
  `d = waiting bytes + packet bytes`, not RED's moving average, and it has
  no RED `count` correction. The bytes in service are not waiting.
* A markable packet at exactly `Kmax` is always marked. This includes the
  one-threshold case `Kmin = Kmax`. Days follows RED (1993, Figure 17)
  and ns-3 RED here. The DCQCN paper (equation 5) and the example in
  RFC 8257 §3.1 make marking certain only above the threshold.
* The random variate is a fixed function of the scenario seed, the switch
  egress, its queue slot and the packet's payload identity, SplitMix64's
  output function applied as `variate` below does (`design/events.mdx`,
  "Random choices"). It is read as `u / 2^64`.
* An ECN queue tail-drops at a **byte** capacity. A TailDrop queue counts
  packets, and capacity zero means unlimited.
* Only data (plain, TCP and RoCE data) is ECN-capable. Feedback and control
  packets are never marked and never draw, at any depth.
* Words have 64 bits. An arrival whose byte total exceeds `2^64 − 1` is
  dropped. A TailDrop count with no 64-bit successor is a checked error.
* The decision is taken at enqueue, once, after any PFC veto. A vetoed
  arrival has no policy decision and no AQM row. A policy drop has one.
* Service is nonpreemptive. A ready event reserves one selection and is
  spent even when nothing is eligible. Its payload label does not choose
  the packet: service accounts for the packet it actually removes.
* A dropped packet becomes terminal. A resident packet is released when it
  is terminal and no transmission of it is in progress.
* Totals cover the whole run, not one interface, and count in 128 bits. A
  total that would exceed `2^128 − 1` is a checked error, not a wrap.
* Totals are kept in every observation mode. Descriptors and rows are kept
  only under full observation.
* A retained descriptor is the first copy observed of its payload. A later
  observation can only add its congestion mark.
-/

namespace QueueSpec

/-- `2^64`. -/
def word : Nat := 2 ^ 64

/-- The largest 64-bit word. -/
def maxWord : Nat := word - 1

/-- A packet as the queue sees it. `capable` is ECN-capable data. -/
structure Packet where
  payload : Nat
  bytes : Nat
  capable : Bool
  ce : Bool
  deriving DecidableEq, Repr

inductive Action
  | enqueue
  | mark
  | drop
  deriving DecidableEq, Repr

/-! ## Admission -/

/-- RFC 7567 §2 tail drop on a packet count: accept while the queue would
hold at most `capacity` packets, where zero is unlimited. Days also drops
an arrival whose byte total is not a word, and a count without a successor
word is an error (`none`). -/
def tailDrop (capacity waiting waitingBytes bytes : Nat) : Option Action :=
  if maxWord < waiting + 1 then none
  else if maxWord < waitingBytes + bytes then some .drop
  else if capacity ≠ 0 ∧ capacity < waiting + 1 then some .drop
  else some .enqueue

/-- An ECN ramp in bytes with `Pmax = num / den`. -/
structure Ramp where
  capacity : Nat
  kmin : Nat
  kmax : Nat
  num : Nat
  den : Nat
  deriving DecidableEq, Repr

def Ramp.pmax (r : Ramp) : ℚ := (r.num : ℚ) / r.den

/-- The configurations lowering accepts (`network/ecn.mdx`, "Keys"): a positive
capacity, `1 ≤ kmin ≤ kmax ≤ capacity`, `0 < Pmax ≤ 1` in lowest terms,
`Pmax = 1` on a step, and the span `den · (kmax − kmin)` within a word. -/
def Ramp.admissible (r : Ramp) : Prop :=
  0 < r.capacity ∧ 1 ≤ r.kmin ∧ r.kmin ≤ r.kmax ∧ r.kmax ≤ r.capacity ∧
    0 < r.num ∧ r.num ≤ r.den ∧ Nat.gcd r.num r.den = 1 ∧
    (r.kmin = r.kmax → r.num = r.den) ∧ r.den * (r.kmax - r.kmin) ≤ maxWord

/-- DCQCN Figure 5: no marking below `Kmin`, certain marking from `Kmax`,
and a linear ramp from zero to `Pmax` in between. -/
def Ramp.probability (r : Ramp) (d : Nat) : ℚ :=
  if d < r.kmin then 0
  else if r.kmax ≤ d then 1
  else r.pmax * ((d - r.kmin : Nat) : ℚ) / ((r.kmax - r.kmin : Nat) : ℚ)

/-- One arrival of `bytes` at a queue holding `waitingBytes`, with variate
`u < 2^64`. Past the byte capacity, or past a word, the packet drops.
ECN-capable data is marked when `u / 2^64` falls below the probability at
the depth after admission. Nothing else is ever marked. -/
def Ramp.decide (r : Ramp) (capable : Bool) (waitingBytes bytes u : Nat) : Action :=
  let d := waitingBytes + bytes
  if maxWord < d ∨ r.capacity < d then .drop
  else if capable ∧ (u : ℚ) / (word : ℚ) < r.probability d then .mark
  else .enqueue

/-- Days' variate for one arrival (`design/events.mdx`, "Random choices"): the payload identity
mixed with a key of the seed, the switch egress and the queue slot. -/
def domain : Nat := 0x45434e5f52414d50

def variate (seed node queue payload : Nat) : Nat :=
  open LeanGuard.Days.SplitMix in
  mix (mix (mix (mix (seed ^^^ domain) ^^^ node) ^^^ queue) ^^^ payload)

/-- A queue's policy. A ramp ignores the packet capacity. -/
inductive Policy
  | tailDrop (capacity : Nat)
  | ramp (r : Ramp)
  deriving DecidableEq, Repr

/-- The decision for a non-vetoed arrival, or `none` for the count error. -/
def Policy.decide (p : Policy) (waiting waitingBytes : Nat) (x : Packet) (u : Nat) :
    Option Action :=
  match p with
  | .tailDrop capacity => QueueSpec.tailDrop capacity waiting waitingBytes x.bytes
  | .ramp r => some (r.decide x.capable waitingBytes x.bytes u)

/-! ## The waiting queue -/

/-- One egress queue. `waiting` is in arrival order. `ready` is a pending
selection request. The counters count drops and completed services. -/
structure Port where
  waiting : List Packet
  busy : Option Packet
  ready : Bool
  dropped : Nat
  departed : Nat
  deriving DecidableEq, Repr

/-- Waiting bytes. The packet in service is not waiting. -/
def Port.depth (p : Port) : Nat := (p.waiting.map Packet.bytes).sum

def Packet.after (x : Packet) : Action → Packet
  | .mark => { x with ce := true }
  | _ => x

/-- Apply a decision. An admitted packet joins the tail, marked when the
decision marks. A dropped packet leaves the queue unchanged. -/
def Port.accept (p : Port) (x : Packet) : Action → Port
  | .drop => { p with dropped := p.dropped + 1 }
  | a => { p with waiting := p.waiting ++ [x.after a] }

def kept : Action → Bool
  | .drop => false
  | _ => true

/-- The observation of a ramp decision. TailDrop records none, and a
PFC veto (no decision) records none. -/
structure AqmRow where
  depthBefore : Nat
  bytes : Nat
  ceBefore : Bool
  ceAfter : Bool
  action : Action
  deriving DecidableEq, Repr

def aqmRow (p : Policy) (depth : Nat) (x : Packet) (a : Action) : Option AqmRow :=
  match p with
  | .tailDrop _ => none
  | .ramp _ => some ⟨depth, x.bytes, x.ce, (x.after a).ce, a⟩

/-- A ready request accompanies an admitted packet that the idle,
attached port can serve now, unless one is already pending. -/
def Port.wake (p : Port) (attached : Bool) (open_ : Packet → Bool) (x : Packet)
    (a : Action) : Bool :=
  kept a && attached && p.busy.isNone && !p.ready && open_ x

/-- One arrival after the PFC gate. A vetoed arrival (`veto`) is dropped
without a decision or an AQM row. Otherwise the policy decides on the
waiting count and bytes before the arrival; `none` is the count error. -/
def arrival (pol : Policy) (p : Port) (x : Packet) (u : Nat) (veto : Bool) :
    Option (Port × Action × Option AqmRow) :=
  if veto then some (p.accept x .drop, .drop, none)
  else (pol.decide p.waiting.length p.depth x u).map fun a =>
    (p.accept x a, a, aqmRow pol p.depth x a)

/-! ## Service -/

/-- The first waiting packet that is eligible, with its position. -/
def first (open_ : Packet → Bool) : List Packet → Option (Nat × Packet)
  | [] => none
  | x :: xs => if open_ x then some (0, x) else (first open_ xs).map fun (i, y) => (i + 1, y)

/-- A ready event spends the request. An idle port moves the first
eligible waiter into service. A busy port is an error (`none`). -/
def Port.serve (p : Port) (open_ : Packet → Bool) : Option (Port × Option Packet) :=
  match p.busy with
  | some _ => none
  | none =>
    let spent := { p with ready := false }
    match first open_ p.waiting with
    | none => some (spent, none)
    | some (i, x) => some ({ spent with busy := some x, waiting := p.waiting.eraseIdx i }, some x)

/-- `design/events.mdx`, "Whole nanoseconds": serialization `⌈8 · bytes · 10^9 / rate⌉`,
then propagation. The completion is at the departure, the delivery after
propagation. -/
def serviceTimes (now bytes rate propagation : Nat) : Nat × Nat :=
  let departure := now + (8 * bytes * 1000000000 + rate - 1) / rate
  (departure, departure + propagation)

/-- Completion of the packet in service. The server becomes idle, the
departure is counted, and a request is raised when some waiter is
eligible and none is pending. Completing another packet is an error. -/
def Port.complete (p : Port) (open_ : Packet → Bool) (payload : Nat) :
    Option (Port × Bool) :=
  match p.busy with
  | some x =>
    if x.payload = payload then
      let raise := (first open_ p.waiting).isSome && !p.ready
      some ({ p with busy := none, departed := p.departed + 1, ready := p.ready || raise }, raise)
    else none
  | none => none

/-! ## Residency -/

/-- The store's bookkeeping for one resident packet. -/
structure Resident where
  transmitters : Nat
  terminal : Bool
  deriving DecidableEq, Repr

/-- A resident packet stays until it is terminal and idle. A partitioned
owner releases a packet once it leaves, since its next hop owns a copy. -/
def Resident.released (r : Resident) (partitioned : Bool) : Bool :=
  r.transmitters = 0 && (r.terminal || partitioned)

def Resident.start (r : Resident) : Resident := { r with transmitters := r.transmitters + 1 }

/-- A completion without a transmission in progress is an error. -/
def Resident.finish (r : Resident) : Option Resident :=
  if r.transmitters = 0 then none else some { r with transmitters := r.transmitters - 1 }

/-- A drop makes the packet terminal. -/
def Resident.drop (r : Resident) : Resident := { r with terminal := true }

/-! ## Totals

RFC 2863 keeps packets and octets per interface, discards among them. A
Days run keeps network-wide packets and bytes: sourced at a host,
departed from a link, and each processed arrival under its disposition. -/

/-- Where an arrival ends (`arrivals.csv`): admitted to a switch queue,
dropped at admission, delivered to the destination, or feedback received
at the source. -/
inductive Disposition
  | admitted
  | dropped
  | delivered
  | feedback
  deriving DecidableEq, Repr

/-- A switch arrival is admitted when its decision keeps it. -/
def Disposition.ofAction (a : Action) : Disposition :=
  if kept a then .admitted else .dropped

/-- Counters hold 128 bits. -/
def counterMax : Nat := 2 ^ 128 - 1

/-- Run totals: packets and bytes. -/
structure Totals where
  sourced : Nat × Nat
  departed : Nat × Nat
  admitted : Nat × Nat
  dropped : Nat × Nat
  delivered : Nat × Nat
  feedback : Nat × Nat
  deriving DecidableEq, Repr

def add (c : Nat × Nat) (bytes : Nat) : Nat × Nat := (c.1 + 1, c.2 + bytes)

/-- One more packet of `bytes`, or the error `none` when either total would
exceed 128 bits. -/
def count (c : Nat × Nat) (bytes : Nat) : Option (Nat × Nat) :=
  if counterMax < c.1 + 1 ∨ counterMax < c.2 + bytes then none else some (add c bytes)

/-- An arrival counts once, under its disposition. -/
def Totals.receive (t : Totals) (d : Disposition) (bytes : Nat) : Option Totals :=
  match d with
  | .admitted => (count t.admitted bytes).map fun c => { t with admitted := c }
  | .dropped => (count t.dropped bytes).map fun c => { t with dropped := c }
  | .delivered => (count t.delivered bytes).map fun c => { t with delivered := c }
  | .feedback => (count t.feedback bytes).map fun c => { t with feedback := c }

/-- At a switch the decision chooses admitted or dropped. -/
def Totals.arrive (t : Totals) (x : Packet) (a : Action) : Option Totals :=
  t.receive (.ofAction a) x.bytes

def Totals.depart (t : Totals) (x : Packet) : Option Totals :=
  (count t.departed x.bytes).map fun c => { t with departed := c }

def Totals.source (t : Totals) (x : Packet) : Option Totals :=
  (count t.sourced x.bytes).map fun c => { t with sourced := c }

/-! ## Records under full observation

`reference/output.mdx`: full observation also keeps the observed descriptors,
one row per processed arrival and per completed transmission, and
(`reference/transitions.mdx`, "fifo.csv") the events of each FIFO switch queue. -/

/-- `arrivals.csv`: the payload, its arrival time and its disposition. -/
structure ArrivalRow where
  payload : Nat
  time : Nat
  disposition : Disposition
  deriving DecidableEq, Repr

/-- `departures.csv`: the payload and the end of its serialization. -/
structure DepartureRow where
  payload : Nat
  time : Nat
  deriving DecidableEq, Repr

/-- `packets.csv` keeps one descriptor per payload, the first copy
observed. A later observation only adds its congestion mark, and a mark
is never removed (RFC 3168 §5). -/
def retain (old : Option Packet) (x : Packet) : Packet :=
  match old with
  | some y => { y with ce := y.ce || x.ce }
  | none => x

/-- The kept descriptors and rows. `retained` is indexed by payload. -/
structure Log where
  retained : Nat → Option Packet
  arrivals : List ArrivalRow
  departures : List DepartureRow

def Log.observe (l : Log) (x : Packet) : Log :=
  { l with retained := fun id =>
      if id = x.payload then some (retain (l.retained id) x) else l.retained id }

/-- A processed arrival at `time`: its descriptor and its row. -/
def Log.arrive (l : Log) (x : Packet) (time : Nat) (d : Disposition) : Log :=
  { l.observe x with arrivals := l.arrivals ++ [⟨x.payload, time, d⟩] }

/-- A completed transmission at `time`: its descriptor and its row. -/
def Log.depart (l : Log) (x : Packet) (time : Nat) : Log :=
  { l.observe x with departures := l.departures ++ [⟨x.payload, time⟩] }

/-- A switch arrival records the descriptor after its decision: a marked
packet carries the CE bit in the store and in every record of it. -/
def recorded (x : Packet) (a : Action) : Packet := x.after a

/-! ## FIFO rows -/

/-- `fifo.csv` events at a FIFO queue: an admitted packet's enqueue, a
service start with its departure time, and the completion. -/
inductive FifoKind
  | enqueue
  | schedule (departure : Nat)
  | depart
  deriving DecidableEq, Repr

/-- The FIFO row an arrival writes: an admitted packet enqueues, and the
other dispositions write none. -/
def Disposition.fifo : Disposition → Option FifoKind
  | .admitted => some .enqueue
  | _ => none

/-- The monitor's view at the event: the packet's PFC priority and which
priorities are paused. -/
structure Monitor where
  priority : Nat
  paused : Nat → Bool

/-- A FIFO row names the queue and the packet (payload, flow and size).
A monitored queue adds the packet's priority and the paused priorities in
ascending order. An unmonitored queue uses priority zero and pauses none. -/
structure FifoRow where
  kind : FifoKind
  queue : Nat
  payload : Nat
  flow : Nat
  bytes : Nat
  priority : Nat
  paused : List Nat
  deriving DecidableEq, Repr

def fifoRow (kind : FifoKind) (queue flow : Nat) (x : Packet) : Option Monitor → FifoRow
  | none => ⟨kind, queue, x.payload, flow, x.bytes, 0, []⟩
  | some m => ⟨kind, queue, x.payload, flow, x.bytes, m.priority, (List.range 8).filter m.paused⟩

end QueueSpec
