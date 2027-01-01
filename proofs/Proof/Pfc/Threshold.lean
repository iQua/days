import Proof.Pfc.Control
import LeanGuard.Days.LinkState

/-!
# Switch PFC initiation and reverse delivery

[IEEE Std 802.1Qbb-2011](https://ieeexplore.ieee.org/document/6032693),
§§36.1.2, 36.1.3.1 and 36.2 (Figure 36-3), describes the initiator
requesting inhibition of a peer's transmission on enabled priorities.
An input buffer threshold is one possible trigger. The byte accounting
and choice of thresholds below are Days policy.

## Differences from the standard

* One request selects one priority. The trigger is a change of state
  under byte hysteresis. A zero XOFF disables monitoring. There are no
  pause quanta, expiry, refresh or periodic drain events.
* A switch egress monitors waiting bytes separately for each controlled
  input link and priority. It releases the bytes at service start.
  The finite capacity veto precedes any packet or marking policy.
* A 64-byte control descriptor has its own reverse lane without data
  contention. It names the original flow and controlled forward link.
  The upstream endpoint holds one assertion per downstream controller.

## Days sources

* `docs/content/docs/network/pfc.mdx`, “Step by step”, “Keys” and “Host links”,
  and `days-gpu/evidence/P10c/pfc-design.md`, “Threshold and occupancy
  transitions”, “Executor control channel” and “Exact reverse serialization
  and lookahead” specify capacity, the two inclusive edges and lane timing.
* `docs/content/docs/reference/transitions.mdx`, “pfc.csv”,
  and `LeanGuard.Days.MechanismEventLog.PfcLog.checkThreshold` define
  the transition row. The edge rule is LeanGuard's existing
  `Pfc.occupancyTransition`. Either assertion is possible inside the band.
* `docs/content/docs/design/events.mdx`, “The key of an event” and “Random choices”,
  `DaysExecutor.Transition` (`PfcTrigger`, `OutOfBandChildValid`),
  `DaysExecutor.Execution` (`AllocatesChildrenInOrder`) and
  `LeanGuard.Days.LinkReplay` (`monitor`, `checkOrigin`) specify the
  triggering flow, node-strided packet identity and first child.

The caller supplies the resolved input link and class of the arriving
packet or the packet selected for service. A ready token can name a
different packet. Queue policy and scheduler effects have their own
contracts. The channel table associates each enabled monitor with the
reverse link and upstream egress. The controller need only be co-located
with the physical source of that link.
-/

namespace PfcControl.Threshold

open DaysExecutor LeanGuard.Days.Semantics
open LeanGuard.Days.LinkReplay (Monitor)

/-- The part of the admission invariant needed at a single priority. -/
def Valid (m : Monitor) : Prop :=
  m.xoff = 0 ∨ (m.xon < m.xoff ∧ m.xoff ≤ m.capacity ∧ m.occupancy ≤ m.capacity ∧
    (if m.asserted then m.xon < m.occupancy else m.occupancy < m.xoff))

/-- A natural-number sum also detects an unrepresentable machine sum,
since the capacity itself fits its word. Equality fits the buffer. -/
def overflow (m : Monitor) (bytes : Nat) : Bool :=
  m.xoff != 0 && decide (m.capacity < m.occupancy + bytes)

structure Trigger where
  key : EventKey
  node : NodeId
  link : LinkId
  priority : Nat
  flow : FlowId
  bytes : Nat

inductive Movement where
  | enqueue
  | drain
  deriving DecidableEq

structure Record where
  trigger : Trigger
  movement : Movement
  before : Monitor
  after : Monitor
  emitted : Option Pfc.Control

structure Request where
  channel : Nat
  flow : FlowId
  header : PfcHeader
  deriving DecidableEq, Repr

def Record.request (r : Record) : Option Request :=
  r.emitted.map fun edge =>
    ⟨r.before.channel, r.trigger.flow,
      ⟨r.trigger.link, r.trigger.priority, decide (edge = .pause)⟩⟩

structure Update where
  state : Option Monitor
  record : Option Record

/-- A single hysteresis rule for both directions. -/
def change (t : Trigger) (m : Monitor) (movement : Movement) (depth : Nat) : Update :=
  let (gate, edge) := Pfc.occupancyTransition ⟨m.xon, m.xoff, m.asserted⟩ depth
  let after := { m with occupancy := depth, asserted := gate.asserted }
  ⟨some after, some ⟨t, movement, m, after, edge⟩⟩

/-- A veto bypasses queue policy. Every policy decision, including a
policy drop, stays distinguishable from this veto. -/
structure Arrival where
  policy : Option Aqm.Action
  update : Update

def arrive {ε : Type} (t : Trigger) (m : Option Monitor)
    (policy : Except ε Aqm.Action) : Except ε Arrival :=
  if m.any (fun s => overflow s t.bytes) then .ok ⟨none, m, none⟩
  else policy.map fun action =>
    let update := match m with
      | some s => if s.xoff = 0 ∨ action = .drop then ⟨m, none⟩
        else change t s .enqueue (s.occupancy + t.bytes)
      | none => ⟨none, none⟩
    ⟨some action, update⟩

/-- Removing more than the waiting bytes of an enabled class has no
valid successor. An absent or disabled monitor stays untouched. -/
def drain (t : Trigger) : Option Monitor → Option Update
  | none => some ⟨none, none⟩
  | some m =>
    if m.xoff = 0 then some ⟨some m, none⟩
    else if t.bytes ≤ m.occupancy then some (change t m .drain (m.occupancy - t.bytes))
    else none

/-- Physical reverse link and receiving egress of a dedicated PFC lane. -/
structure Lane where
  reverse : LinkDescriptor
  target : NodeId

structure Delivery where
  packet : PacketDescriptor
  created : Nat
  frame : Frame
  next : Nat

/-- This child precedes an optional local ready event on arrival, or
the completion and routed arrival of the served packet on drain. -/
def deliver (r : Request) (lane : Lane) (controller count now seq : Nat) : Delivery :=
  let id := controller + count * seq
  let due := linkArrivalTimeNs lane.reverse now 64
  ⟨⟨id, r.flow, 64, false, .pfc r.header⟩, now,
    ⟨lane.target, due, controller, seq, id, r.header⟩, seq + 1⟩

/-- The cursor must remain representable after this child. The packet
identity must be fresh in the controller's store. -/
def Delivery.canIssue (d : Delivery) (resident : PayloadId → Bool) : Prop :=
  d.next ≤ maxWord ∧ d.packet.id ≤ maxWord ∧ resident d.packet.id = false ∧
    d.frame.now ≤ maxWord

end PfcControl.Threshold
