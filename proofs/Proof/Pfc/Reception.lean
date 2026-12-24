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
  queue. A pause leaves service in progress intact.
* The optional FIFO index, record stream, terminal packet accounting
  and finite origin words are Days rules.

## Days sources

* `docs/content/docs/components/l2.mdx` and days-gpu
  `evidence/P10c/pfc-design.md`, “F4 service semantics”, identify the
  controlled egress and aggregate the controllers separately per class.
* days-gpu `evidence/P16/pfcperf/report.md` §2 specifies first-PAUSE
  indexing.
* `docs/content/docs/reference/output-files.mdx`, “Priority flow
  control”, specifies the control observation. Receipt consumes the
  out-of-band descriptor even if the origin cursor is exhausted. A
  missing descriptor is a storage error and takes precedence.
-/

namespace PfcControl.Reception

open DaysExecutor

/-- The egress on the forward link named by the reverse frame. -/
def addressed (f : Frame) (link : Option LinkId) : Bool :=
  link == some f.header.controlledLink

/-- The first PAUSE activates a FIFO index. A later release retains it. -/
def indexed (f : Frame) (fifo present : Bool) : Bool :=
  present || (fifo && f.header.pause)

/-- Full observation keeps the row of the controller assignment. -/
def observations {α : Type} (full : Bool) (control : α) : List α :=
  if full then [control] else []

/-- An exhausted origin cursor suppresses the child. -/
def emitted (s : Step) : List Event :=
  if s.fits then s.children else []

/-- A failure does not advance the cursor beyond the last write. -/
def committed (p : Port) (s : Step) : Port :=
  { s.port with cursor := p.cursor + (emitted s).length }

inductive Error where
  | missing (id : PayloadId)
  | origin
  deriving DecidableEq, Repr

/-- Consume the frame independently of the attempted child allocation. -/
def outcome (resident : Bool) (s : Step) : Option Error :=
  if resident then if s.fits then none else some .origin
  else some (.missing s.record.frame.payload)

end PfcControl.Reception
