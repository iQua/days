import Proof.Tcp.Spec
import Proof.Tcp.Stream

/-!
# The Days TCP v1 host

* RFC 9293 §§3.3.1 and 3.10.7.4 define the outstanding interval [SND.UNA,SND.NXT),
  the advance of its left edge by an ACK and the receiver's cumulative ACK. See
  `Stream.lean` for the byte set and the retransmission queue (RFC 1122 §4.2.2.15).
* RFC 5681 §§2, 3.1, 3.2, 4.2 give the definition of a duplicate ACK, the window
  limit on new data, fast retransmit and ACK generation. RFC 6582 §3.2 (steps 2–4)
  specifies the recovery point and retransmission of the oldest missing segment on
  partial progress. `again` states which segment is sent again, and when. The Reno and
  CUBIC response to each input is in `Spec.lean` (RFC 9438 §§4.2–4.8 for the latter).
* RFC 8257 §§3.2–3.3 supply the echo on a DCTCP advance. See `Dctcp.lean`.
* RFC 6298 §§2, 3, 5 give the estimator, timestamp samples, and start, stop,
  restart, expiry and backoff rules for the single retransmission timer.
* Days TCP v1 is described in `docs/content/docs/transport/tcp.mdx`, “Step by step”,
  and in the module documentation of `executor/src/tcp.rs`. The
  stage-release rule is in `workloads/collectives.mdx`, “Stages”. Payload numbering
  and event phases are in `design/events.mdx`. The host effects use the
  timer identity and ordered children of `lean/DaysExecutor/Transition.lean`.
  `lean/LeanGuard/Days/TcpWitness.lean` specifies the sender and receiver
  observations for a run from a fresh image.

## Differences from the standard

* The profile in `Spec.lean` and `Stream.lean` applies. Offsets start at zero.
  There is no advertised-window change, SACK, Limited Transmit or delayed ACK.
  Each segment elicits one ACK, even if the receiver made no progress. It echoes
  that attempt's size and send time. Samples are at least one nanosecond.
* Incoming ACKs are clipped at SND.NXT, including those from an imported image.
  Old ACKs count as feedback but carry no controller input. A zero recovery point
  cannot identify a missing byte. A retry uses the actual queued length, even
  after an ACK inside a segment. Only new bytes consume window space.
* Loss recovery after a timeout. RFC 5681 §3.1: "after retransmitting the dropped segment
  the TCP sender uses the slow start algorithm to increase the window", which it calls
  "slow-start-based loss recovery": an ordinary sender starts again at SND.UNA and sends
  all later data once more. Days keeps SND.NXT. As with a partial ACK in fast recovery, it
  sends one missing segment for each ACK of new data below the recovery point, and so
  never data that the receiver has acknowledged cumulatively.
* Sources are continuously backlogged. Reno may split the final segment of a
  window. CUBIC waits for the next whole segment or flow tail. Recovery allows
  at most one new segment per eligible ACK. A scheduled first packet already
  owns its bytes and payload. It blocks new sends and timer installation until
  its event, without excluding retransmission of an earlier gap.
* Every advance or fast retransmit retires the old timer. Further duplicates
  can send new data without replacing a running timer. The deadline is in
  integer nanoseconds and the timeout identifies the host, attempt and deadline.
  A stale expiry has no TCP effect. Generations increase only for new timers.
* The image may contain several flows and repeated attempts. The last equal-size
  wire copy wins at a sequence, with CE cleared. Unequal sizes conflict. Only
  the immediate predecessor of the ACK can contribute a trimmed suffix on
  import. Already present equal-size suffixes retain their own payload.
  Resource bounds and the inclusive run stop are simulator rules.
-/

namespace TcpHost

open TcpSpec

/-- Inputs have byte units. A recovery high is the exclusive end of the flight. -/
inductive Input
  | progress (bytes sample flight ack : ℕ) (ece : Bool)
  | duplicate (flight high : ℕ)
  | expiry (flight high : ℕ)
deriving DecidableEq, Repr

/-- RFC 9293 §3.10.7.4 and RFC 5681 §2. Progress covers a nonempty prefix of
the outstanding interval. A duplicate points at its left edge while it is nonempty. -/
def feedback (una nxt ack now echo : ℕ) (ece : Bool) : Option Input :=
  let edge := min ack nxt
  if una < edge then some (.progress (edge - una) (max (now - echo) 1) (nxt - una) edge ece)
  else if edge = una ∧ una < nxt then some (.duplicate (nxt - una) nxt)
  else none

/-- **Which segment is sent again, and when.** The result is its first byte. There are three
signals of a loss, and nothing else is sent again.

* An ACK of new data up to `ack`, below the recovery point `high` (the end of the data that
  was sent when the last loss was found). RFC 6582 §3.2, step 3: "If this ACK does *not*
  acknowledge all of the data up to and including recover, then this is a partial ACK. In
  this case, retransmit the first unacknowledged segment". That segment begins at `ack`.
  The rule holds in fast recovery and also after a timeout, where RFC 5681 §3.1 sends the
  data from SND.UNA in slow start (see the differences above).
* The third duplicate ACK, if no recovery point is pending (`entered`). RFC 5681 §3.2,
  step 3: "The lost segment starting at SND.UNA MUST be retransmitted".
* The expiry of the timer. RFC 6298 (5.4): "Retransmit the earliest segment that has not
  been acknowledged". -/
def again (una high : ℕ) (entered : Bool) : Input → Option ℕ
  | .progress _ _ _ ack _ => if ack < high then some ack else none
  | .duplicate .. => if entered then some una else none
  | .expiry .. => some una

/-- The controller determines whether a duplicate started recovery (`entered`), its new
phase and its recovery point `high`, which is zero if none is pending. -/
structure Response where
  retire : Option ℕ
  cancel : Bool
  retry : Option ℕ
  fill : Bool
deriving DecidableEq, Repr

def respond (una total : ℕ) (entered : Bool) (phase : Phase) (high : ℕ) :
    Option Input → Response
  | none => ⟨none, false, none, false⟩
  | some (.progress bytes sample flight ack ece) =>
    ⟨some ack, true, again una high entered (.progress bytes sample flight ack ece), decide (ack < total)⟩
  | some (.duplicate flight nxt) =>
    ⟨none, entered, again una high entered (.duplicate flight nxt), !entered && phase == .recovery⟩
  | some (.expiry flight nxt) => ⟨none, false, again una high entered (.expiry flight nxt), false⟩

/-- An ACK with a controller effect runs the sender unless the pending
reservation owns all its work. The reservation always precludes fresh fill. -/
def plan (scheduled : Bool) (input : Option Input) (r : Response) : Option (Option ℕ × Bool) :=
  if input.isSome && (!scheduled || r.retry.isSome) then some (r.retry, r.fill && !scheduled)
  else none

/-- A host packet reservation is consumed once, at its exact time and stream offset. -/
def Reserved (scheduled : Bool) (reserved departure next id now start sent : ℕ)
    (retry : Bool) : Prop :=
  scheduled = true ∧ id = reserved ∧ now = departure ∧ start = next ∧ sent = now ∧ retry = false

/-- Data carriage on the host queue. -/
structure Data where
  id : ℕ
  flow : ℕ
  size : ℕ
  start : ℕ
  sent : ℕ
  retry : Bool
deriving DecidableEq, Repr

/-- The sole reply to one segment. The receiver supplies the first missing
byte after taking the union in `TcpStream.Receive`. -/
structure Ack where
  id : ℕ
  flow : ℕ
  size : ℕ
  edge : ℕ
  echoedSize : ℕ
  echoedTime : ℕ
deriving DecidableEq, Repr

def reply (id size frontier : ℕ) (d : Data) : Ack :=
  ⟨id, d.flow, size, frontier, d.size, d.sent⟩

/-- The current window in bytes admits a prefix of the unsent data. A CUBIC
prefix ends only on a whole segment boundary or at the end of the flow. -/
def amount (cubic : Bool) (mss left room : ℕ) : ℕ :=
  if cubic ∧ room < min mss left then 0 else min (min mss left) room

/-- The maximal list of new segment lengths, with the NewReno one-segment
limit during recovery. A retry precedes this list and consumes no room. -/
def lengths (cubic recovery : Bool) (mss left room : ℕ) : List ℕ :=
  let n := amount cubic mss left room
  if _h : n = 0 then [] else
    n :: if recovery then [] else lengths cubic recovery mss (left - n) (room - n)
termination_by left
decreasing_by
  have : n ≤ left := by unfold n amount; split <;> omega
  omega

/-- Node-strided payloads in publication order. -/
def payload (owner nodes cursor : ℕ) : ℕ := owner + nodes * cursor

def fresh (owner nodes flow now : ℕ) : ℕ → ℕ → List ℕ → List Data
  | _, _, [] => []
  | seq, cursor, n :: ns =>
      ⟨payload owner nodes cursor, flow, n, seq, now, false⟩ ::
        fresh owner nodes flow now (seq + n) (cursor + 1) ns

def burst (owner nodes flow now seq cursor : ℕ) (retry : Option (ℕ × ℕ))
    (sizes : List ℕ) : List Data :=
  match retry with
  | none => fresh owner nodes flow now seq cursor sizes
  | some (start, n) =>
      ⟨payload owner nodes cursor, flow, n, start, now, true⟩ ::
        fresh owner nodes flow now seq (cursor + 1) sizes

structure Timer where
  attempt : ℕ
  sequence : ℕ
  deadline : ℕ
  generation : ℕ
  rto : ℕ
deriving DecidableEq, Repr

def matchesExpiry (id now : ℕ) (t : Timer) : Bool :=
  t.attempt == id && t.deadline == now

/-- RFC 6298 §§5.1–5.6. The previous timer is the one left after cancellation
or expiry. The output is only the new installation, if any. -/
def installation (reserved : Bool) (previous : Option Timer)
    (una nxt last generation now rto : ℕ) : Option Timer :=
  if !reserved && previous.isNone && una < nxt then
    some ⟨last, una, now + rto, generation + 1, rto⟩
  else none

/-- Timer publication precedes any transmitter wakeup, even though the
wakeup has the earlier time. Both are local to the owner. -/
inductive Child
  | expiry (attempt deadline : ℕ)
  | ready (id now : ℕ)
deriving DecidableEq, Repr

def children (now : ℕ) (timer : Option Timer) (wake : Option ℕ) : List Child :=
  (timer.map (fun t => Child.expiry t.attempt t.deadline)).toList ++
    (wake.map (fun id => Child.ready id now)).toList

/-- A checkpoint may keep a reserved first packet at the right edge of the
sent prefix. Every other data packet must start in that prefix. -/
def PacketAllowed (scheduled : Bool) (reserved next total id start size : ℕ) : Prop :=
  start + size ≤ total ∧
    (start < next ∨ scheduled = true ∧ id = reserved ∧ start = next)

/-- When there is a scheduled event its instant already has an independent
claimant. Otherwise one serialized imported ACK per instant is included in
the time bound of `TcpStream.triggers`. -/
def extra (scheduled : Bool) (within serialized : ℕ) : ℕ :=
  within - (if scheduled then 0 else serialized)

/-- Fresh packets left, before charging window splits and retries. -/
def nominal (left mss : ℕ) : ℕ := (left + (mss - 1)) / mss

/-- The last equal-sized descriptor wins when seeding from the wire. Only
a data packet supplies an entry. Each flow has its own independent queue. -/
def seed {D : Type} (size : D → ℕ) (unmark : D → D) (q : List (ℕ × D))
    (packet : Option (ℕ × D)) : Option (List (ℕ × D)) :=
  match packet with
  | none => some q
  | some (s, d) =>
    if q.any (fun e => e.1 == s && size e.2 != size d) then none
    else some (TcpStream.record s (unmark d) q)

/-- Import normalization is defined even before the coverage check. A
predecessor crossing the ACK is shortened, subject to any suffix already
recorded at the ACK. A missing flow is the empty list. -/
def normalize {D : Type} (size : D → ℕ) (cut : D → ℕ → D) (ack : ℕ)
    (q : List (ℕ × D)) : Option (List (ℕ × D)) :=
  let live := q.filter (fun p => decide (ack ≤ p.1))
  match (q.filter (fun p => decide (p.1 < ack))).getLast? with
  | none => some live
  | some (s, d) =>
    if s + size d ≤ ack then some live else
      match live.find? (fun p => decide (p.1 = ack)) with
      | none => some ((ack, cut d (ack - s)) :: live)
      | some (_, e) => if size e = s + size d - ack then some live else none

end TcpHost
