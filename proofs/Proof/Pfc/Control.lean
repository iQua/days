import DaysExecutor.Image
import LeanGuard.Days.Semantics

/-!
# Reception of a Days PFC control frame

This is the PFC projection of a host or switch egress step. The input is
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
  at the same instant. Service in progress continues. A parked host RoCE
  pacer restarts on its own grid, independently of PFC timing.

## Days sources for the executable contract

* Under `docs/content/docs/`, see `configuration/l2.mdx`, “Days PFC” and
  “Host links”, `components/packet.mdx`, “Time and order”, and
  `reference/output-files.mdx`, “Priority flow control”.
* days-gpu `plans/mechanism-api-v1.md`, errata E2–E3, and
  `evidence/P10c/pfc-design.md`, “F4 service semantics”. Controller
  assignments are idempotent. Only the last release can wake the port.
* days-gpu `evidence/P15/hostpfc-design.md` §§3 and 6 and
  `evidence/P15/hostpfc-impl/report.md` §2. A ready token names the first
  eligible waiter. It precedes the restarted timers in emission order.
* days-gpu `plans/briefs/p15/qp-schema.md`, amendments 1–3, and
  `evidence/P18/{ackfix/qp-schema-amendment-8,f2park-impl/qp-schema-amendment-9}.md`,
  semantics of grid anchors and window parking. The restart uses the
  current grid. A timer beyond the inclusive stop still has a sender row.
* days-gpu `evidence/P15/collectives-design.md` §5.3 and
  `evidence/P15/leanguard.md` §§11–12 specify the restartable subset and
  the sender row at the control key, with no credit, ACK or emission.
* `docs/content/docs/internals/index.mdx`, “Checkpoints and admission”,
  and DaysExecutor.Execution, `ChildrenUseOriginSequence` and
  `AllocatesChildrenInOrder`, specify word bounds and cursor allocation.

The projection takes queue order, packet classes, the frame lane and the
pause-parked inventory from the owner. Their representation and validation
are separate obligations. Priorities are in 0..7, input words fit their
representations, and a control frame arrives by the inclusive stop.
The sender consumes the restart instructions. No service commitment,
data transmission or new packet allocation occurs here.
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

/-- The host inventory contains exactly the pairs parked by PFC, in
strictly increasing flow order. They are released, unarmed, unstopped and
both the next PSN and acknowledged frontier are below the transfer size.
The interval is positive. Window parks and dormant stages are excluded. -/
structure Parked where
  flow : FlowId
  priority : Nat
  token : PayloadId
  anchor : Nat
  interval : Nat
  deriving DecidableEq, Repr

inductive Owner where
  | switch
  | host (stop : Nat) (parked : List Parked)
  deriving DecidableEq, Repr

structure Restart where
  pair : Parked
  tick : Nat
  armed : Bool
  deriving DecidableEq, Repr

/-- The first grid point at or after `now + 1`, by ceiling division.
Subtraction in ℕ gives zero when the anchor is in the future. -/
def Parked.restart (p : Parked) (now stop : Nat) : Restart :=
  let periods := ((now + 1 - p.anchor) + (p.interval - 1)) / p.interval
  let tick := p.anchor + periods * p.interval
  ⟨p, tick, decide (tick ≤ stop)⟩

/-- The control row for queue zero also identifies the consumed frame. -/
structure Record where
  frame : Frame
  before : List NodeId
  after : List NodeId

structure Step where
  port : Port
  owner : Owner
  record : Record
  resumes : List Restart
  children : List Event

def Frame.maskAfter (f : Frame) (m : Pfc.PauseMask) : Pfc.PauseMask :=
  Pfc.applyControl m f.header.priority f.controller (if f.header.pause then .pause else .resume)

def released (p : Port) (f : Frame) : Bool :=
  !Pfc.eligible p.mask f.header.priority && Pfc.eligible (f.maskAfter p.mask) f.header.priority

def wake (p : Port) (f : Frame) : Option PayloadId :=
  if released p f && p.busy.isNone && !p.ready then
    (p.waiting.find? fun w => Pfc.eligible (f.maskAfter p.mask) w.priority).map Waiting.payload
  else none

/-- Each released pair has one row even if its tick is past the stop. -/
def restartPairs (owner : Owner) (p : Port) (f : Frame) : Owner × List Restart :=
  match owner with
  | .switch => (.switch, [])
  | .host stop pairs =>
    let resume := fun (q : Parked) => released p f && q.priority == f.header.priority
    (.host stop (pairs.filter fun q => !resume q),
      (pairs.filter resume).map fun q => q.restart f.now stop)

inductive Request where
  | ready (payload : PayloadId)
  | timer (tick : Nat) (token : PayloadId)
  deriving DecidableEq, Repr

def requests (ready : Option PayloadId) (rows : List Restart) : List Request :=
  ready.toList.map Request.ready ++
    (rows.filter Restart.armed).map (fun r => .timer r.tick r.pair.token)

def child (f : Frame) (seq : Nat) : Request → Event
  | .ready id => ⟨⟨f.now, eventPhase .txReady, f.node, seq⟩, f.node, .txReady, id, false⟩
  | .timer tick id => ⟨⟨tick, eventPhase .pacingTimer, f.node, seq⟩, f.node, .pacingTimer, id, false⟩

/-- Number the children before the executor orders its future events. -/
def issue (f : Frame) (seq : Nat) : List Request → List Event
  | [] => []
  | r :: rs => child f seq r :: issue f (seq + 1) rs

def step (owner : Owner) (p : Port) (f : Frame) : Step :=
  let mask := f.maskAfter p.mask
  let ready := wake p f
  let (next, rows) := restartPairs owner p f
  let children := issue f p.cursor (requests ready rows)
  { port := { p with mask, ready := p.ready || ready.isSome, cursor := p.cursor + children.length }
    owner := next
    record := ⟨f, p.mask.getD f.header.priority [], mask.getD f.header.priority []⟩
    resumes := rows
    children }

/-- Days represents time and origin cursors by unsigned 64-bit words. -/
def maxWord : Nat := 2 ^ 64 - 1

inductive Failure where
  | tick (flow : FlowId)
  | origin
  deriving DecidableEq, Repr

/-- Check word bounds on a proposed step. Even a stopped pair needs a
representable tick. The first bad grid point takes diagnostic precedence
here. Failed proposals do not specify the executor's partial writes or
error priority. Space for appending children is a separate premise. -/
def Step.failure (s : Step) : Option Failure :=
  match s.resumes.find? (fun r => maxWord < r.tick) with
  | some r => some (.tick r.pair.flow)
  | none => if s.port.cursor > maxWord then some .origin else none

end PfcControl
