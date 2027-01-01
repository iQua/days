import Mathlib.Data.List.Basic

/-!
# TCP byte stream: the receiver's held ranges and the sender's retransmission queue

This file states what a Days TCP receiver does with an arriving data segment and what a Days
TCP sender's retransmission queue (the segment ledger) does when data is sent and when a
cumulative acknowledgment arrives, and which states validation admits. It is written from the
standards below and the documented Days rules, not from the Rust code.

* **Receiving data.** RFC 9293 §3.10.7.4 ("Segment Arrives", Other States): "it is assumed
  that the segment is the idealized segment that begins at RCV.NXT and does not exceed the
  window ... Segments with higher beginning sequence numbers SHOULD be held for later
  processing" (SHLD-31), and "Once the TCP endpoint takes responsibility for the data, it
  advances RCV.NXT over the data accepted". So the receiver holds the set of bytes received so
  far; RCV.NXT is the first byte not received, and every byte below it has been received.
  `Received` is that set; `receive` adds a segment's bytes to it.
* **Acknowledging data.** RFC 9293 §3.10.7.4, ESTABLISHED STATE: "If SND.UNA < SEG.ACK =<
  SND.NXT, then set SND.UNA <- SEG.ACK. Any segments on the retransmission queue that are
  thereby entirely acknowledged are removed." RFC 1122 §4.2.2.15 allows an implementation
  with a segment retransmission queue to repacketize the segments awaiting acknowledgment.
* **The retransmission queue.** RFC 9293 §3.3.1 (Send Sequence Space): the bytes from SND.UNA
  up to SND.NXT are "sent but unacknowledged", so the queue must hold every one of them.
  RFC 1122 §4.2.2.15 calls this "a segment retransmission queue", in which segments are queued
  as they are originally sent "until they are acknowledged".
* **Days rules.** Inbound predecessors (`docs/content/docs/workloads/collectives.mdx`, "Stages"):
  retransmitted or out-of-order bytes count only once the frontier covers them. Also the
  validator's finite-run bounds (`executor/src/validate.rs`, the TCP timer and attempt
  bounds): from the earliest pending event through the inclusive stop time, the serialized
  return link delivers at most one ACK per nanosecond instant; each imported ACK beyond those
  instants is one more trigger; each trigger installs at most one retransmission timer and
  adds at most one window-limited fragment and one retransmission.

Fetched texts and their SHA-256 digests are kept with the H4b evidence
(`evidence/proof/coverage/H4b/spec/rfc`).

## Differences from the standard

* Sequence numbers are 64-bit byte offsets from 0 with no wraparound, so there is no initial
  sequence number, SYN or FIN, and "a < b" is ordinary order.
* The receive window is unbounded: no segment is trimmed to a window, and an arriving segment
  is never refused. A segment ending at or below RCV.NXT, or an empty one, changes nothing.
* The receiver holds byte ranges, not the data, and keeps them in canonical form: nonempty,
  ascending, each beginning beyond the previous one's end, so at least one byte is missing
  before each range, including at RCV.NXT itself.
* The retransmission queue keeps each sent segment under its sequence number. A cumulative
  ACK inside a segment trims that segment to begin at the ACK (repacketization of only that
  segment); nothing is combined. A retransmission records the same segment again; recording
  a different length at a recorded sequence number is refused as a conflict.
* An ACK beyond SND.NXT cannot arrive (the receiver acknowledges only bytes it received), so no
  ACK-of-unsent-data rule is modelled.
* The finite-run bounds are Days' own: they size counters and identifiers for one run and have
  no counterpart in the standards. A bound that does not fit 64 bits is refused.
-/

namespace TcpStream

/-! ## The receiver -/

/-- A held range of bytes `[start, stop)`. -/
abbrev Range := ℕ × ℕ

/-- The bytes a receiver has received: all below the frontier, and those in a held range. -/
def Received (frontier : ℕ) (held : List Range) (b : ℕ) : Prop :=
  b < frontier ∨ ∃ r ∈ held, r.1 ≤ b ∧ b < r.2

/-- Canonical held ranges after the byte `after`: nonempty, ascending, and each beginning
beyond the previous end, so the byte at each previous end is missing. -/
def Canonical : ℕ → List Range → Prop
  | _, [] => True
  | after, r :: rest => after < r.1 ∧ r.1 < r.2 ∧ Canonical r.2 rest

/-- The last byte boundary of canonical held ranges after `after` (`after` itself if none). -/
def lastEnd : ℕ → List Range → ℕ
  | after, [] => after
  | _, r :: rest => lastEnd r.2 rest

/-- RFC 9293 §3.10.7.4: receiving the segment `[start, stop)` takes the receiver from
`(frontier, held)` to `(frontier', held')` when the new state is canonical and holds exactly
the old bytes and the segment's. The frontier is then the first byte not received. -/
def Receive (frontier : ℕ) (held : List Range) (start stop : ℕ)
    (frontier' : ℕ) (held' : List Range) : Prop :=
  Canonical frontier' held' ∧
    ∀ b, Received frontier' held' b ↔ Received frontier held b ∨ (start ≤ b ∧ b < stop)

/-- Validation's receiver domain for a flow of `total` bytes: a frontier within the flow and
canonical held ranges ending within it. -/
def ReceiverAdmitted (total frontier : ℕ) (held : List Range) : Prop :=
  frontier ≤ total ∧ Canonical frontier held ∧ lastEnd frontier held ≤ total

/-! ## The retransmission queue

A queue is the list of recorded segments in ascending sequence order, each under its sequence
number. A segment's payload `d` has a length `size d`; `cut d k` is the same segment without
its first `k` bytes. -/

section Queue

variable {D : Type} (size : D → ℕ) (cut : D → ℕ → D)

/-- The recorded segments tile the bytes `[from, to)`: consecutive, nonempty, without gaps or
overlaps. -/
def Tiles : ℕ → List (ℕ × D) → ℕ → Prop
  | a, [], b => a = b
  | a, (s, d) :: q, b => s = a ∧ 0 < size d ∧ Tiles (s + size d) q b

/-- RFC 9293 §3.10.7.4 with RFC 1122 §4.2.2.15: a cumulative acknowledgment `ack` removes the
segments it acknowledges entirely and trims the one it acknowledges in part to begin at `ack`.
The queue is in sequence order, so the scan stops at the first segment ending beyond `ack`. -/
def acknowledge (ack : ℕ) : List (ℕ × D) → List (ℕ × D)
  | [] => []
  | (s, d) :: q =>
      if s + size d ≤ ack then acknowledge ack q
      else if s < ack then (ack, cut d (ack - s)) :: q
      else (s, d) :: q

/-- Recording a sent segment `d` at sequence `s`: the queue holds it at `s`, replacing an
earlier record there, and keeps sequence order. -/
def record (s : ℕ) (d : D) : List (ℕ × D) → List (ℕ × D)
  | [] => [(s, d)]
  | (t, e) :: q =>
      if s < t then (s, d) :: (t, e) :: q
      else if s = t then (s, d) :: q
      else (t, e) :: record s d q

/-- A recording conflicts when a different length is already recorded at `s`. -/
def Conflicts (s : ℕ) (d : D) (q : List (ℕ × D)) : Prop :=
  ∃ e, (s, e) ∈ q ∧ size e ≠ size d

/-- Validation's queue domain for a sender with cumulative ACK `una` and next sequence `nxt`
(RFC 9293 §3.3.1): no segment lies below `una`, and the segments below `nxt` tile
`[una, nxt)`. Segments at or after `nxt` (a scheduled send) are not constrained. -/
def QueueAdmitted (una nxt : ℕ) (q : List (ℕ × D)) : Prop :=
  (∀ p ∈ q, una ≤ p.1) ∧ Tiles size una (q.filter (fun p => decide (p.1 < nxt))) nxt

end Queue

/-! ## Finite-run bounds (Days rules) -/

/-- The largest 64-bit word; a bound above it is refused. -/
def word : ℕ := 2 ^ 64 - 1

/-- Triggers from the earliest pending instant `first` through the inclusive `stop`: one per
instant, plus `extra` imported ones. No pending event within the stop gives none. -/
def triggers (stop : ℕ) (first : Option ℕ) (extra : ℕ) : ℕ :=
  match first with
  | none => 0
  | some f => stop - f + 1 + extra

/-- Whether a sender can still install a retransmission timer: it is not finished or stopped,
has unacknowledged bytes, and any scheduled send lies within the stop. -/
def installs (finishedOrStopped scheduledLate : Bool) (una total : ℕ) : Bool :=
  !finishedOrStopped && una < total && !scheduledLate

/-- The timer installations still possible: one per trigger, or none. -/
def installBound (finishedOrStopped scheduledLate : Bool) (una total trig : ℕ) : ℕ :=
  if installs finishedOrStopped scheduledLate una total then trig else 0

/-- The transmission attempts still possible: the `remaining` nominal segments, and per
trigger one window-limited fragment and one retransmission. -/
def attemptBound (remaining trig : ℕ) : ℕ := remaining + 2 * trig

end TcpStream
