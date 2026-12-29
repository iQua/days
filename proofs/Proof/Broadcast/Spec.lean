import Std

/-!
# Ring broadcast of a byte string

The MPI Forum, [MPI 4.1](https://www.mpi-forum.org/docs/mpi-4.1/mpi41-report.pdf),
2 November 2023, §6.4, pp. 196–197, specifies the intracommunicator
`MPI_Bcast` result. Every member, including the root, has the root's
buffer on return. Each byte below has a symbolic source rank.

The standard leaves the schedule open. NVIDIA NCCL v2.30.7-1,
[`src/device/broadcast.h`](https://github.com/NVIDIA/nccl/blob/73cf112295c33aee2b895f329f592f2a9b4b0f97/src/device/broadcast.h#L14-L64),
commit 73cf112295c33aee2b895f329f592f2a9b4b0f97, defines `runRing`.
Lines 14–23 select the local rank, successor, root and channel interval.
Lines 37–54 send from the root, receive without forwarding immediately
before the root, and receive then forward elsewhere. Lines 56–64 concern
the root's local copy and synchronization.

## Differences from the standard

* Use one intracommunicator and a positive whole number S of bytes. No
  MPI datatypes, tensor values, local copy costs, offload or GPU kernels.
  Each channel carries one contiguous stripe, as one reliable transfer per
  hop. Fold NCCL's internal chunks into that stripe. With c channels the
  first c−1 stripes have floor(S/c) bytes. The last takes the remainder.
  No stripe may be empty. The payload volume excludes headers and retries.
* The zero-based root rank indexes the declared sources. Each explicit
  channel orders the same distinct host IDs. Convert those IDs to ranks
  before applying this specification. Omission selects a single ring in
  source order. Omitted sources mean the configured hosts in ascending
  order and require implicit order. Reject a missing or invalid root,
  an empty list, duplicate or missing members, sinks and sizing overrides.
* Initially only the root holds the message. The root starts each channel
  at its own entry after the named groups at that host. A relay waits only
  for delivery of its stripe, with no local send or cross-channel barrier.
  A relay can therefore finish while its own named compute group still runs.
  A following group at a rank waits for its network sends to be acknowledged,
  its local send timers to fire and all its receives to arrive, including
  receipts at a terminal rank.
  One rank needs no messages and cannot gate another group.
* Emit in channel then source-rank order. Step j starts at 1 and counts
  hops from the root. Canonical group ordinals precede these keys. This
  order breaks ties in the image. Execution uses Days' event order, with
  nanosecond times, transport completion and the usual local NVLink delay.
  Independent channels can overlap. Stage counts, IDs, offsets, waits,
  join storage, times and inter-LP lookahead must fit the common image
  limits. Reject overflow rather than wrapping a coordinate or byte count.
-/

namespace BroadcastSpec

/-- The normalized, nonempty list of channels is in declaration order. -/
structure Profile where
  ranks : Nat
  total : Nat
  root : Nat
  rings : List (List Nat)
  deriving Repr, DecidableEq

def Profile.count (p : Profile) : Nat := p.rings.length * (p.ranks - 1)

def fits (n total root channels : Nat) : Bool :=
  root < n && n < 2^32 && 0 < channels && channels < 2^32 &&
    channels ≤ total && total < 2^64 && channels * (n - 1) < 2^32

def Profile.valid (p : Profile) : Bool :=
  fits p.ranks p.total p.root p.rings.length &&
    p.rings.all fun ring => decide (ring.Perm (List.range p.ranks))

def profile (n total : Nat) (root : Option Nat) (channels : Option (List (List Nat))) :
    Option Profile := do
  let r ← root
  let p : Profile := ⟨n, total, r, channels.getD [List.range n]⟩
  if p.valid then some p else none

/-- Half-open byte range represented as offset and length. -/
def stripe (total channels k : Nat) : Nat × Nat :=
  let size := total / channels
  (k * size, if k + 1 = channels then total - k * size else size)

def Profile.ring (p : Profile) (k : Nat) := p.rings.getD k []

def successor (ring : List Nat) (n r : Nat) : Nat :=
  let i := (ring.idxOf r + 1) % n
  ring.getD i i

def predecessor (ring : List Nat) (n r : Nat) : Nat :=
  let i := (ring.idxOf r + (n - 1)) % n
  ring.getD i i

def distance (ring : List Nat) (n root r : Nat) : Nat :=
  (ring.idxOf r + n - ring.idxOf root) % n

/-- Rotate the channel logically. The root is at distance zero. -/
def atHop (ring : List Nat) (n root d : Nat) : Nat :=
  let i := (ring.idxOf root + d) % n
  ring.getD i i

structure Edge where
  channel : Nat
  rank : Nat
  step : Nat
  deriving Repr, DecidableEq

def Edge.target (e : Edge) (p : Profile) := successor (p.ring e.channel) p.ranks e.rank

def Edge.chunk (e : Edge) (p : Profile) := stripe p.total p.rings.length e.channel

/-- The last recipient has no send, even when it holds the whole stripe. -/
def sent (p : Profile) (k r : Nat) : Option Edge :=
  if successor (p.ring k) p.ranks r = p.root then none
  else some ⟨k, r, distance (p.ring k) p.ranks p.root r + 1⟩

def received (p : Profile) (k r : Nat) : Option Edge :=
  if r = p.root then none else
    some ⟨k, predecessor (p.ring k) p.ranks r, distance (p.ring k) p.ranks p.root r⟩

def Edge.wait (e : Edge) (p : Profile) := received p e.channel e.rank

def sends (p : Profile) (r : Nat) : List Edge :=
  (List.range p.rings.length).filterMap fun k => sent p k r

def receipts (p : Profile) (r : Nat) : List Edge :=
  (List.range p.rings.length).filterMap fun k => received p k r

def edges (p : Profile) : List Edge :=
  (List.range p.rings.length).flatMap fun k =>
    (List.range p.ranks).filterMap (sent p k)

/-- The source of the stripe held by rank r after d successive deliveries
    along a channel. Only the receiver's buffer changes on a delivery. -/
def source (ring : List Nat) (n root : Nat) : Nat → Nat → Option Nat
  | 0, r => if r = root then some root else none
  | j + 1, r =>
    let fromRank := atHop ring n root j
    let toRank := successor ring n fromRank
    if toRank ≠ root ∧ r = toRank then source ring n root j fromRank
    else source ring n root j r

/-- At completion every channel's stripe came from the root. -/
def result (p : Profile) (k r : Nat) : Option Nat :=
  source (p.ring k) p.ranks p.root (p.ranks - 1) r

end BroadcastSpec
