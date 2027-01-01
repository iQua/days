import DaysExecutor.Image
import LeanGuard.Days.Semantics

/-!
# Reception of a Days PFC control frame

This is the PFC projection of a switch egress step. The input is
an arriving control descriptor on the port's own validated reverse lane.
The origin identifies its controller. The frame is consumed out of band.

[IEEE Std 802.1Qbb-2011](https://standards.ieee.org/ieee/802.1Qbb/4361/),
§§36.1.2 and 36.1.3.2, Figure 36-2, defines the receiver. Each selected,
enabled priority has its own pause timer. A nonzero time inhibits that
priority until expiry or a zero-time indication. Transmission selection
observes the resulting per-priority pause state.

## Differences from the standard

* Days sends an edge-triggered XOFF or XON for a single priority. There
  are no pause quanta on the wire, expiry, refresh or drain timers. A
  configured zero `pause_quanta` disables that priority at lowering.
* A downstream egress monitors queued bytes per input link and priority.
  Its 64-byte control message uses a dedicated reverse lane with
  serialization and propagation delay and no contention with data.
  Host links participate only when configured.
* A PAUSE holds until that controller's RESUME. A priority is blocked
  while any controller holds it. The last release may wake an idle port
  at the same instant. Service in progress continues.
* A host has one transmit queue and its RoCE senders behind one port.
  The assignment, the row and the release edge are those of a switch.
  Whether a release wakes the host is a decision of `Proof.Card`, which
  also asks the senders that wait for the port.

## Days sources for the executable contract

* Under `docs/content/docs/`, see `network/pfc.mdx`, “Step by step”, “Keys” and
  “Host links”, `design/events.mdx`, “The key of an event” and “Whole
  nanoseconds”, and `reference/transitions.mdx`, “pfc.csv”.
* days-gpu `plans/mechanism-api-v1.md`, errata E2–E3, and
  `evidence/P10c/pfc-design.md`, “F4 service semantics”. Controller
  assignments are idempotent. Only the last release can wake the port.
  A ready token names the first eligible waiter.
* `docs/content/docs/develop/validator.mdx`, “The kinds of rules” and “Saved states”,
  and DaysExecutor.Execution, `ChildrenUseOriginSequence` and
  `AllocatesChildrenInOrder`, specify word bounds and cursor allocation.

The projection takes queue order, packet classes and the frame lane from
the owner. Their representation and validation are separate obligations.
Priorities are in 0..7, input words fit their representations, and a
control frame arrives by the inclusive stop. No service commitment, data
transmission or new packet allocation occurs here.
-/
namespace PfcControl

open DaysExecutor
open LeanGuard.Days.Semantics

structure Frame where
  node : NodeId
  now : Nat
  controller : NodeId
  seq : Nat
  payload : PayloadId
  header : PfcHeader
  deriving DecidableEq, Repr

def Frame.event (f : Frame) : Event :=
  ⟨⟨f.now, eventPhase .remoteArrival, f.controller, f.seq⟩, f.node, .remoteArrival, f.payload, false⟩

structure Waiting where
  payload : PayloadId
  priority : Nat
  deriving DecidableEq, Repr

/-- One egress. Controller sets are strictly increasing lists observed by
`mask.getD priority []`. A pending ready event already owns the opportunity
to select. The queue is in physical order. -/
structure Port where
  mask : Pfc.PauseMask
  waiting : List Waiting
  busy : Option PayloadId
  ready : Bool
  cursor : Nat

/-- The control row for queue zero also identifies the consumed frame. -/
structure Record where
  frame : Frame
  before : List NodeId
  after : List NodeId

structure Step where
  port : Port
  record : Record
  children : List Event

def Frame.maskAfter (f : Frame) (m : Pfc.PauseMask) : Pfc.PauseMask :=
  Pfc.applyControl m f.header.priority f.controller (if f.header.pause then .pause else .resume)

def released (p : Port) (f : Frame) : Bool :=
  !Pfc.eligible p.mask f.header.priority && Pfc.eligible (f.maskAfter p.mask) f.header.priority

/-- The first waiter of an unpaused class, in physical queue order. -/
def eligible (mask : Pfc.PauseMask) (waiting : List Waiting) : Option Waiting :=
  waiting.find? fun w => Pfc.eligible mask w.priority

def wake (p : Port) (f : Frame) : Option PayloadId :=
  if released p f && p.busy.isNone && !p.ready then
    (eligible (f.maskAfter p.mask) p.waiting).map Waiting.payload
  else none

/-- The ready event of a wakeup, in the phase after the arrival. -/
def child (f : Frame) (seq : Nat) (id : PayloadId) : Event :=
  ⟨⟨f.now, eventPhase .txReady, f.node, seq⟩, f.node, .txReady, id, false⟩

def step (p : Port) (f : Frame) : Step :=
  let mask := f.maskAfter p.mask
  let children := (wake p f).toList.map (child f p.cursor)
  { port := { p with
      mask, ready := p.ready || (wake p f).isSome, cursor := p.cursor + children.length }
    record := ⟨f, p.mask.getD f.header.priority [], mask.getD f.header.priority []⟩
    children }

/-- Days represents time and origin cursors by unsigned 64-bit words. -/
def maxWord : Nat := 2 ^ 64 - 1

/-- Whether the origin cursor has a number for the child of a proposed
step. Without one the frame still takes effect, and the arrival reports
the exhausted cursor. Space for the child is a separate premise. -/
def Step.fits (s : Step) : Bool := decide (s.port.cursor ≤ maxWord)

end PfcControl
