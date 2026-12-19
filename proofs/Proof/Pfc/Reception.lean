import Proof.Pfc.Control

/-!
# Committing a PFC control arrival

[IEEE Std 802.1Qbb-2011](https://standards.ieee.org/ieee/802.1Qbb/4361/),
§§36.1.3 and 36.2.1, specifies priority inhibition at the transmitter
on receipt of the peer's request. `PfcControl.step` gives the requested
service change. This projection describes what the owner retains.

## Differences from the standard

* Days sends a 64-byte, single-priority PAUSE or RESUME on each
  XOFF or XON edge over a dedicated reverse lane. There are no quanta,
  expiry or refresh. Every controller owns its own bit. A repeated
  assignment still produces a control row.
* A switch egress owns one controlled link. A host has one transmit
  queue. A pause leaves service in progress intact. The last release
  also restarts a host's pause-parked queue pairs on their pacing grids.
* The optional FIFO index, parked positions, record stream, terminal
  packet accounting and finite origin and clock words are Days rules.

## Days sources

* `docs/content/docs/components/l2.mdx` and days-gpu
  `evidence/P10c/pfc-design.md`, “F4 service semantics”, identify the
  controlled egress and aggregate the controllers separately per class.
* days-gpu `evidence/P16/pfcperf/report.md` §2 specifies first-PAUSE
  indexing. `evidence/P15/hostpfc-design.md` §§3.2–3.3 gives the ordered
  class drain. See also `Proof.Pfc.Host` for the sender's grid and rows.
* `docs/content/docs/reference/output-files.mdx`, “Priority flow
  control” and “RoCE sender”, specifies the control and restart observations.
  days-gpu `evidence/proof/coverage/M8/proof/scope.md` specifies the
  partial writes on grid and origin failures. Receipt consumes the
  out-of-band descriptor even on those failures. A missing descriptor
  is a storage error and takes precedence over a deferred failure.
-/

namespace PfcControl.Reception

open DaysExecutor

/-- The egress on the forward link named by the reverse frame. -/
def addressed (f : Frame) (link : Option LinkId) : Bool :=
  link == some f.header.controlledLink

/-- The first PAUSE activates a FIFO index. A later release retains it. -/
def indexed (f : Frame) (fifo present : Bool) : Bool :=
  present || (fifo && f.header.pause)

/-- Retain all parked generators outside the class that became free.
This discharge holds even when a sender's next tick is out of range. -/
def remaining (p : Port) (f : Frame) (parked : Nat → List Nat) (priority : Nat) : List Nat :=
  if released p f && priority == f.header.priority then [] else parked priority

/-- Full observation starts with the controller assignment. Restart rows
are one batch. A failed grid check suppresses that batch, whereas an
exhausted origin cursor leaves the batch intact. -/
def observations {α : Type} (full : Bool) (s : Step) (control : α) (restarts : List α) : List α :=
  if full then
    control :: match s.failure with
    | some (.tick _) => []
    | _ => restarts
  else []

/-- A ready child precedes the timers, so it has first claim on space. -/
def emitted (p : Port) (s : Step) : List Event :=
  match s.failure with
  | some (.tick _) => []
  | some .origin => s.children.take (maxWord - p.cursor)
  | none => s.children

/-- A checked failure does not advance the cursor beyond the last write. -/
def committed (p : Port) (s : Step) : Port :=
  { s.port with cursor := p.cursor + (emitted p s).length }

inductive Error where
  | missing (id : PayloadId)
  | deferred (failure : Failure)
  deriving DecidableEq, Repr

/-- Consume the frame independently of the attempted child allocation. -/
def outcome (resident : Bool) (s : Step) : Option Error :=
  if resident then s.failure.map .deferred else some (.missing s.record.frame.payload)

end PfcControl.Reception
