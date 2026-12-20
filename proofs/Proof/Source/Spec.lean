import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Data.Nat.Find

/-!
# Constant and rational rate sources at one Days host

This file specifies the open-loop sources of a Days host independently of
the Rust code: what each source emits, when, and in which order a sourced
packet joins the host queue. Days records the whole history of one source
in a generator; this file says which generator states are consistent and
how one emission changes them.

## Sources

* **Constant source.** ns-3 `UdpClient`
  (`src/applications/model/udp-client.cc`): packets of `PacketSize` bytes,
  one every `Interval`, and `Send()` schedules the next send only while
  `m_sent < m_count` (`MaxPackets`). Days counts the bound in bytes or as a
  duration after the first departure (`docs/content/docs/configuration/flows.mdx`,
  “Traffic”: `size` is a byte bound, `duration` is simulated time after the
  flow starts).
* **Rational rate source.** RFC 2697 §3 (“Metering”): a token bucket whose
  count rises at the committed rate; a packet of `B` bytes conforms when
  `Tc(t) - B >= 0`, and then `B` tokens are removed. Days uses bits as
  tokens and an exact rational rate (`executor/src/image.rs`,
  `RateGenerator`).
* **Host injection order.** The Days design note on the host queue
  (`executor/src/scalar/host.rs`, enqueue of a sourced packet): the queue
  is ordered by `(rank, has source time, source time, flow, payload)`, where
  RoCE ACK/NACK and CNP frames have rank 0 and every other packet rank 1,
  so control frames lead without preempting the packet in service.
* **Status vocabulary.** `GeneratorStatus` in `executor/src/image.rs`:
  `Stopped` means emission remains under the traffic termination but lies
  beyond the scenario stop.

## Differences from the standard

* Time is integer nanoseconds. The scenario stop is inclusive: a departure
  at exactly the stop time still happens; the first departure after it
  leaves the source `Stopped`, never `Finished`.
* A constant source's bound is in bytes (`k · size < B` for packet `k`)
  or a duration `D` whose end `first + D` is **exclusive**: a packet due
  exactly at `first + D` is not sent. ns-3 bounds a packet count.
* The rate source has no bucket depth (no CBS) and starts empty (RFC 2697
  starts full). Tokens are bits, the rate is an exact rational number of
  bits per second, and the bucket grows only at pacing ticks, by one
  interval's worth of bits per tick. At most one packet leaves per tick.
  Every packet has the configured size except a short last one.
* A finished generator keeps the time of its last emission in its
  `ScheduledEmission` (0 before any emission); the field carries no
  meaning then.
* A constant source's first departure is scheduled even when it lies
  beyond the scenario stop (`Constant.start`); the run never reaches it.
  A source whose bound admits no packet (a zero byte bound or duration)
  starts finished instead of scheduling a first send.
* The transmitter is claimed (a `TxReady` child at the same instant) only
  when nothing is in service and no `TxReady` is pending.
-/

namespace SourceSpec

/-- A generator's status (Days `GeneratorStatus`). -/
inductive Status
  | scheduled
  | blocked
  | finished
  | stopped
  deriving DecidableEq, Repr

/-- The status and time of a generator's next emission. -/
structure Next where
  status : Status
  time : ℕ
  deriving DecidableEq, Repr

/-! ## Constant source -/

/-- A constant source's termination. -/
inductive Limit
  | bytes (bound : ℕ)
  | duration (length : ℕ)
  deriving DecidableEq, Repr

structure Constant where
  first : ℕ
  interval : ℕ
  size : ℕ
  limit : Limit
  deriving DecidableEq, Repr

namespace Constant

variable (c : Constant)

/-- Packet `k` (from 0) leaves at `first + k · interval`. -/
def departure (k : ℕ) : ℕ := c.first + k * c.interval

/-- Whether packet `k` is sent: under a byte bound, while the bytes sent
before it are below the bound; under a duration, while it departs before
the exclusive end `first + D`. -/
def sends (k : ℕ) : Prop :=
  match c.limit with
  | .bytes bound => k * c.size < bound
  | .duration length => c.departure k < c.first + length

instance : DecidablePred c.sends := fun k => by
  unfold sends; cases c.limit <;> infer_instance

/-- The next emission after `k` emissions. `last` is the time a finished
generator keeps: the departure of its last packet, or 0 before any. -/
def after (stop k last : ℕ) : Next :=
  if c.sends k then
    if c.departure k ≤ stop then ⟨.scheduled, c.departure k⟩ else ⟨.stopped, c.departure k⟩
  else ⟨.finished, last⟩

/-- The emission of packet `k` at its departure: the counters advance by one
packet and the source moves to packet `k + 1`. -/
structure Emission where
  packets : ℕ
  bytes : ℕ
  next : Next
  deriving DecidableEq, Repr

def emit (stop k : ℕ) : Emission :=
  ⟨k + 1, (k + 1) * c.size, c.after stop (k + 1) (c.departure k)⟩

/-- A consistent generator after `k` emissions, as a checkpoint may hold it.
It can be scheduled at packet `k`'s departure, stopped there when that lies
beyond the stop time, finished once packet `k` is not sent, or blocked while
a stage waits for its predecessors. -/
def Consistent (stop k bytes : ℕ) (next : Next) : Prop :=
  bytes = k * c.size ∧
  match next.status with
  | .scheduled => c.sends k ∧ next.time = c.departure k
  | .stopped => c.sends k ∧ next.time = c.departure k ∧ stop < c.departure k
  | .finished => ¬ c.sends k
  | .blocked => c.sends k

/-- The packets a generator after `k` emissions has still to send: packet
`k + j` is sent exactly when `j < remaining`. -/
def Remaining (k remaining : ℕ) : Prop := ∀ j, c.sends (k + j) ↔ j < remaining

/-- A source before its first emission. ns-3 `UdpClient::StartApplication`
schedules the first `Send` at the application's start; Days starts the
source at its first departure (the flow's `initial_delay`) with nothing
sent, and a source that sends no packet at all starts finished at time 0. -/
def start : Next := if c.sends 0 then ⟨.scheduled, c.first⟩ else ⟨.finished, 0⟩

end Constant

/-! ## Rational rate source -/

/-- A rate source sends `total` bytes in packets of `size` bytes (a short
last one) at `rate` bits per second, ticking every `interval` ns from
`first`. -/
structure Rate where
  first : ℕ
  interval : ℕ
  size : ℕ
  total : ℕ
  rate : ℚ

namespace Rate

variable (r : Rate)

/-- Bits one tick adds to the bucket. -/
def gain : ℚ := r.rate * r.interval / 1000000000

/-- The size of the next packet after `sent` bytes. -/
def head (sent : ℕ) : ℕ := min r.size (r.total - sent)

/-- A sender between ticks: bytes sent, packets sent, and the bucket in bits. -/
structure Sender where
  sent : ℕ
  packets : ℕ
  bucket : ℚ

/-- One tick: the bucket gains one interval's bits; if it then holds the
head packet's bits, that packet leaves and its bits are removed. -/
def tick (s : Sender) : Sender × Bool :=
  let bucket := s.bucket + r.gain
  let bits : ℚ := 8 * r.head s.sent
  if bits ≤ bucket then (⟨s.sent + r.head s.sent, s.packets + 1, bucket - bits⟩, true)
  else (⟨s.sent, s.packets, bucket⟩, false)

/-- Whether the next tick, from this sender, sends. -/
def ready (s : Sender) : Bool := decide ((8 : ℚ) * r.head s.sent ≤ s.bucket + r.gain)

/-- The next emission after a tick at `now`. -/
def after (stop now : ℕ) (s : Sender) : Next :=
  if r.total ≤ s.sent then ⟨.finished, now⟩
  else if stop < now + r.interval then ⟨.stopped, now + r.interval⟩
  else ⟨if r.ready s then .scheduled else .blocked, now + r.interval⟩

/-- A consistent active or stopped sender: every packet so far was full
except possibly the one that completed the flow, its next tick lies on the
grid, a pending tick's status is the next tick's credit decision, and a
stopped one lies beyond the stop time. -/
def Consistent (stop : ℕ) (s : Sender) (next : Next) : Prop :=
  s.sent = min (s.packets * r.size) r.total ∧ 0 ≤ s.bucket ∧
  match next.status with
  | .scheduled | .blocked =>
      s.sent < r.total ∧ (∃ j, next.time = r.first + j * r.interval) ∧
      (next.status = .scheduled ↔ r.ready s = true)
  | .stopped => stop < next.time
  | .finished => r.total ≤ s.sent

/-- `n` ticks from `s`. -/
def run : ℕ → Sender → Sender
  | 0, s => s
  | n + 1, s => run n (r.tick s).1

/-- The packets still to send after `sent` bytes: the least count of full
packets that covers the rest. -/
def RemainingPackets (sent remaining : ℕ) : Prop :=
  r.total ≤ sent + remaining * r.size ∧ ∀ n < remaining, sent + n * r.size < r.total

/-- The ticks still needed to send everything from `s`. -/
def RemainingTicks (s : Sender) (ticks : ℕ) : Prop :=
  r.total ≤ (r.run ticks s).sent ∧ ∀ n < ticks, (r.run n s).sent < r.total

end Rate

/-! ## Host injection order -/

/-- The order key of a packet in a host queue. -/
structure Key where
  control : Bool
  timed : Bool
  time : ℕ
  flow : ℕ
  id : ℕ
  deriving DecidableEq, Repr

/-- Lexicographic order on `(rank, has source time, source time, flow, id)`,
with rank 0 for control frames and 1 otherwise. -/
def Key.tuple (k : Key) : List ℕ :=
  [if k.control then 0 else 1, if k.timed then 1 else 0, k.time, k.flow, k.id]

def Key.le (a b : Key) : Prop := a.tuple ≤ b.tuple

instance : DecidableRel Key.le := fun a b => by unfold Key.le; infer_instance

/-- A queue in injection order. -/
def Sorted (q : List Key) : Prop := q.Pairwise Key.le

/-- A sourced packet joins after every queued packet ordered at or before it. -/
def inject (q : List Key) (k : Key) : List Key :=
  q.takeWhile (fun a => decide (a.le k)) ++ k :: q.dropWhile (fun a => decide (a.le k))

/-- Whether a sourced packet claims the idle transmitter. -/
def claims (inService : Bool) (pending : Bool) : Bool := !inService && !pending

end SourceSpec
