import Std

/-!
# Single-domain NVLink SHARP AllReduce

Tier 1. MPI Forum, [MPI 4.1](https://www.mpi-forum.org/docs/mpi-4.1/mpi41-report.pdf),
2 November 2023, §6.9.6, pp. 240–241. Every participant in the
intracommunicator receives the same reduction of all inputs. A byte
interval below carries its set of contributing ranks.

Tier 3. No standard or paper fixes the NVLS schedule. The schedule here
comes from NVIDIA NCCL v2.30.7-1 at
[73cf112295c33aee2b895f329f592f2a9b4b0f97](https://github.com/NVIDIA/nccl/tree/73cf112295c33aee2b895f329f592f2a9b4b0f97).

* [src/graph/connect.cc](https://github.com/NVIDIA/nccl/blob/73cf112295c33aee2b895f329f592f2a9b4b0f97/src/graph/connect.cc#L75-L90)
  lines 75–90 retain distinct heads. Lines 248–270 assign each head a
  position, connect every rank up to each NVLS peer, connect the head
  down to its own peer and finish the one-node case.
* [src/device/all_reduce.h](https://github.com/NVIDIA/nccl/blob/73cf112295c33aee2b895f329f592f2a9b4b0f97/src/device/all_reduce.h#L390-L457)
  lines 390–417 select the one-node channel interval, stride and final
  alignment. Lines 418–440 scatter input to and gather output from the
  head slots. Lines 441–457 select a head's own interval for the direct
  receive and multicast send. The last partial round changes the stride
  between slots. Empty slots carry no bytes.
* [src/transport/nvls.cc](https://github.com/NVIDIA/nccl/blob/73cf112295c33aee2b895f329f592f2a9b4b0f97/src/transport/nvls.cc#L447-L459)
  lines 344–384 bind the local memory to the multicast group. Lines
  447–459 assign the unicast and multicast views of the two buffers per
  head and channel. Lines 567–603 wire their credits, including minimum
  polling for reduction. In [src/device/prims_simple.h](https://github.com/NVIDIA/nccl/blob/73cf112295c33aee2b895f329f592f2a9b4b0f97/src/device/prims_simple.h#L85-L97)
  lines 85–97 read the minimum peer progress. Lines 407–463 and 942–953
  address each peer at its own stride. A head needs all contributions
  to its interval before producing the corresponding result.

## Differences from the standard

* Traffic and dependency timing only. Use an associative commutative
  reduction with symbolic inputs, no tensor values. One NVLink domain,
  one logical channel of unregistered bytes, no NVLS_TREE, registration,
  cross-node NVLS, launch costs or simulation of CUDA instructions.
  The source list fixes zero-based ranks. Supply the ordered head ranks,
  positive chunk width in bytes and positive reduction time in ns.
  No ring, tree, pair matrix, sinks or other partition overrides.
* Use the specified chunk width in full rounds. Round the partial round's
  per-head ceiling up to a multiple of 16 KiB, as for byte elements.
  Clip each interval to the payload. With an unaligned input width the
  new stride can exceed the full-round width. Do not send padding.
* Initially each rank owns its local input. Each nonhead of an interval
  sends its contribution after its own entry. The designated head models
  the switch's join. Its own contribution needs the head's entry, with
  no message to itself. Wait for all other inputs, spend the declared
  reduction time once, then serialize the multicast once. Use a single
  local timer for those two successive costs. Only this timer releases
  the distinct return notifications. The head has the reduced interval
  locally. Other recipients of that interval finish at one common time.
* Use the C4 delay model on the immutable rail. Stripes may overlap.
  At a head, share the sender port among the stripes it owns. Each
  gather leg and each receiver's service are independent C4 transfers.
  A rank's transfers to different heads do not divide its port rate among
  the heads. With h heads they can take as little as 1/h of the time that
  one shared port would need. The same applies at the receiving port.
  Each costs two propagation delays, one serialization of the bytes and
  one final packet forwarding delay. Round each serialization up to ns
  at the NVLink rate in bits/s. Do not scale the sender by fan-out.
  A root uses its configured offset, a gated rank its release time.
  Pair-specific lane minima split the delay between sender and lane.
  Delivery, including ties, follows the Days event order.
* A direct successor at a rank needs that rank's final sends and incoming
  results across all stripes, in interval then peer order. Local sends
  finish at the sender timer. The receiver waits through the lane.
  Group and duplicate ordinals precede phase, stripe, source and peer.
  Encode stripe j as channel width+j, where width is the number of
  GPUs per server. The head's private timer occupies step one at its
  unused gather position. It is a singleton compute group with ID
  2^62 + gid·2^32 + j. Require collective ID gid < 2^30. Ordinary
  compute ordinals lie below this reserved range.
* Reject missing or repeated heads, invalid ranks, fewer than two ranks,
  zero bytes, nonlocal placement, missing rates, nonpositive remote lanes
  and unrepresentable geometry, time, byte sums or dependency counts.
  Absolute-time overflow is an error at scheduling. The usual image and
  device capacities apply at lowering, import and restart.
-/

namespace NvlsSpec

structure Profile where
  ranks : Nat
  total : Nat
  heads : List Nat
  chunk : Nat
  reduceNs : Nat
  deriving Repr, DecidableEq

structure Rail where
  gpus : Nat
  width : Nat
  rate : Nat
  prop : Nat
  mtu : Nat
  deriving Repr, DecidableEq

def ceilDiv (a b : Nat) : Nat := (a + b - 1) / b

/-- A full round advances by H chunks, one at each head. -/
def full (total heads chunk : Nat) : Nat := total / (heads * chunk) * heads

def tail (bytes heads : Nat) : Nat :=
  min bytes (ceilDiv (ceilDiv bytes heads) 16384 * 16384)

def count (total heads chunk : Nat) : Nat :=
  let m := full total heads chunk
  let r := total - m * chunk
  m + ceilDiv r (tail r heads)

/-- A nonempty half-open byte range as offset and length. -/
def stripe (total heads chunk j : Nat) : Nat × Nat :=
  let m := full total heads chunk
  let start := m * chunk
  let width := tail (total - start) heads
  if j < m then (j * chunk, chunk) else
    let off := start + (j - m) * width
    (off, min width (total - off))

def Profile.stripes (p : Profile) := count p.total p.heads.length p.chunk
def Profile.range (p : Profile) (j : Nat) := stripe p.total p.heads.length p.chunk j
def Profile.head (p : Profile) (j : Nat) := p.heads.getD (j % p.heads.length) 0

/-- The one-based index in the ordered list of ranks other than h. -/
def step (h r : Nat) : Nat := if r < h then r + 1 else r

def peer (h i : Nat) : Nat := if i ≤ h then i - 1 else i

def peers (n h : Nat) : List Nat := (List.range n).filter (· != h)

/-- Number of overlapping stripes assigned to the same sender. -/
def sharing (k heads j : Nat) : Nat := 1 + (k - 1 - j % heads) / heads

def serialize (rate bytes : Nat) : Nat := ceilDiv (8000000000 * bytes) rate

def Rail.service (a : Rail) (bytes : Nat) : Nat :=
  2 * a.prop + serialize a.rate bytes + serialize a.rate (min bytes a.mtu)

def timer (rate reduceNs bytes concurrent : Nat) : Nat :=
  reduceNs + serialize rate (concurrent * bytes)

def Profile.duration (p : Profile) (a : Rail) (j : Nat) : Nat :=
  timer a.rate p.reduceNs (p.range j).2 (sharing p.stripes p.heads.length j)

def fits (n total heads chunk reduceNs : Nat) : Bool :=
  2 ≤ n && n < 2^32 && 0 < total && total < 2^64 &&
  0 < heads && heads ≤ n && 0 < chunk && chunk < 2^64 &&
  0 < reduceNs && reduceNs < 2^64 && count total heads chunk * (2*n - 1) < 2^32

/-- Coordinates of a nonempty stripe within its group. -/
def channel (width j : Nat) := width + j

def timerId (gid j : Nat) := 2^62 + gid * 2^32 + j

def Profile.valid (p : Profile) : Bool :=
  fits p.ranks p.total p.heads.length p.chunk p.reduceNs &&
  decide p.heads.Nodup && p.heads.all (· < p.ranks)

def placed (hosts : List Nat) (width : Nat) : Bool :=
  0 < width && hosts.all (fun g => g / width == hosts.headD 0 / width)

def Profile.admitted (p : Profile) (a : Rail) (hosts : List Nat) : Bool :=
  p.valid && hosts.length == p.ranks && decide hosts.Nodup &&
  hosts.all (· < a.gpus) && placed hosts a.width && a.gpus % a.width == 0 &&
  a.gpus < 2^32 && a.width + p.stripes ≤ 2^32 &&
  0 < a.rate && a.rate < 2^64 && 0 < a.mtu && a.mtu < 2^64 && a.prop < 2^64 &&
  (List.range p.stripes).all fun j =>
    let b := (p.range j).2
    let d := a.service b
    0 < b && 1 < d && d < 2^64 && p.duration a j < 2^64 && (p.ranks - 1)*b < 2^64

/-- Logical actions use a stripe and the nonhead rank, when applicable. -/
inductive Action where
  | send (j r : Nat)
  | reduce (j : Nat)
  | deliver (j r : Nat)
  deriving Repr, DecidableEq

def Action.index : Action → Nat
  | .send j _ | .reduce j | .deliver j _ => j

def Action.source (p : Profile) : Action → Nat
  | .send _ r => r
  | .reduce j | .deliver j _ => p.head j

def Action.target (p : Profile) : Action → Nat
  | .send j _ | .reduce j => p.head j
  | .deliver _ r => r

def Profile.inputs (p : Profile) (j : Nat) : List Action :=
  (peers p.ranks (p.head j)).map (Action.send j)

def Profile.returns (p : Profile) (j : Nat) : List Action :=
  (peers p.ranks (p.head j)).map (Action.deliver j)

/-- The external wait lists of a rank precede any internal waits. Only
    the fan-out starts without a new external entry. -/
def Action.entry : Action → Bool
  | .deliver .. => false
  | _ => true

def Action.localWaits : Action → List Action
  | .deliver j _ => [.reduce j]
  | _ => []

def Action.inbound (p : Profile) : Action → List Action
  | .reduce j => p.inputs j
  | _ => []

def Profile.sends (p : Profile) (r : Nat) : List Action :=
  (List.range p.stripes).flatMap fun j =>
    if r = p.head j then p.returns j else []

def Profile.receipts (p : Profile) (r : Nat) : List Action :=
  (List.range p.stripes).filterMap fun j =>
    if r = p.head j then none else some (.deliver j r)

def Profile.gather (p : Profile) (j r : Nat) : Action :=
  if r = p.head j then .reduce j else .send j r

def Profile.actions (p : Profile) : List Action :=
  let ids := List.range p.stripes
  (ids.flatMap (fun j => (List.range p.ranks).map (p.gather j))) ++
    ids.flatMap p.returns

/-- Rank r starts with every byte of its own input. The head contributes
    locally. Every other contributor must be a sender for that stripe. -/
def Profile.contributors (p : Profile) (j : Nat) : List Nat :=
  p.head j :: (p.inputs j).map (Action.source p)

/-- At completion use the local output at the head and the delivered
    output elsewhere. Missing deliveries yield no output. -/
def Profile.result (p : Profile) (j r : Nat) : List Nat :=
  if r = p.head j ∨ Action.deliver j r ∈ p.returns j then p.contributors j else []

/-- Times in ns. The input is the head's own entry time and the receipt
    times for this stripe in the order of its other ranks. -/
def Profile.ready (p : Profile) (a : Rail) (j localNs : Nat) (arrivals : List Nat) : Option Nat :=
  if arrivals.length = p.ranks - 1 then
    let time := arrivals.foldl max localNs + p.duration a j
    if time < 2^64 then some time else none
  else none

def Profile.arrival (p : Profile) (a : Rail) (j start : Nat) : Option Nat :=
  let time := start + a.service (p.range j).2
  if time < 2^64 then some time else none

end NvlsSpec
