import Std
import LeanGuard.Days.Roce.Semantics

namespace LeanGuard.Days.Collective

/-- Exact upper bounds of the Rust integers represented by the certificate. -/
def maxU16 : Nat := 2 ^ 16 - 1

def maxU32 : Nat := 2 ^ 32 - 1

def maxU64 : Nat := 2 ^ 64 - 1

inductive Algorithm
  | allGather
  | ringAllReduce
  /-- One reduce-scatter phase on the ring. -/
  | reduceScatter
  /-- One independent message per ordered pair of distinct ranks with a nonzero payload. -/
  | allToAll
  /-- One message from rank 0 to rank 1. -/
  | sendRecv
  /-- Paired complementary trees, one disjoint stripe per channel. -/
  | treeAllReduce
  | recursiveAllReduce
  | recursiveReduceScatter
  | recursiveAllGather
  | hierarchicalAllReduce
  | broadcast
  | nvlsAllReduce
  deriving DecidableEq, Repr

inductive Phase
  | reduceScatter
  | allGather
  /-- An all-to-all's one phase; `step` is the offset `k` of the destination `rank + k`. -/
  | allToAll
  | sendRecv
  | reduce
  | broadcast
  deriving DecidableEq, Repr, Hashable

/-- How a collective divides its declared total into messages. -/
inductive ChunkPolicy
  | equalRemainderLast
  /-- Every message `floor(floor(S / n) / c)` bytes over `c` channels; an all-to-all's
  `floor(S / n)`. -/
  | uniformFloor
  /-- Per-pair bytes from the routing matrix reconstructed by `SeededMatrix`. -/
  | seeded
  deriving DecidableEq, Repr

/-- Which messages a collective sends. -/
inductive ChannelPolicy
  | ringNext
  | channels
  | allPairs
  | pair
  | tree
  | recursive
  | hierarchy
  | broadcast
  | nvls
  deriving DecidableEq, Repr

/-- Whether an algorithm runs on rings. -/
def Algorithm.isRing : Algorithm → Bool
  | .allGather | .ringAllReduce | .reduceScatter => true
  | _ => false

def Algorithm.isRecursive : Algorithm → Bool
  | .recursiveAllReduce | .recursiveReduceScatter | .recursiveAllGather => true
  | _ => false

/-- Each send after the first waits for exactly one exchange in each direction. -/
def Algorithm.isExchange (a : Algorithm) : Bool :=
  a.isRecursive || a == .hierarchicalAllReduce

/-- The phase a collective's stages start in, and the one they end in. -/
def Algorithm.firstPhase : Algorithm → Phase
  | .hierarchicalAllReduce | .ringAllReduce | .reduceScatter | .recursiveAllReduce | .recursiveReduceScatter => .reduceScatter
  | .allGather | .recursiveAllGather => .allGather
  | .allToAll => .allToAll
  | .sendRecv => .sendRecv
  | .treeAllReduce | .nvlsAllReduce => .reduce
  | .broadcast => .broadcast

def Algorithm.lastPhase : Algorithm → Phase
  | .hierarchicalAllReduce | .ringAllReduce | .allGather | .recursiveAllReduce | .recursiveAllGather => .allGather
  | .reduceScatter | .recursiveReduceScatter => .reduceScatter
  | .allToAll => .allToAll
  | .sendRecv => .sendRecv
  | .treeAllReduce | .broadcast | .nvlsAllReduce => .broadcast

/-- Number of ring or recursive exchange phases. -/
def Algorithm.phases : Algorithm → Nat
  | .ringAllReduce | .recursiveAllReduce | .hierarchicalAllReduce => 2
  | _ => 1

inductive Cause
  | localCompletion
  | inboundArrival
  deriving DecidableEq, Repr

inductive Status
  | blocked
  | scheduled
  | finished
  | stopped
  deriving DecidableEq, Repr

/-- The generator that carries a dependency-gated stage. -/
inductive StageKind
  /-- A collective stage carried by an ordinary TCP flow. -/
  | tcp
  /-- A delay-only compute interval. -/
  | compute
  /-- A collective stage carried by a RoCE queue pair. -/
  | roce
  /-- A same-server stage notify waits for the sender's lead timer, then carries the
  entire chunk across the host pair's lane in one delivery. -/
  | notify
  deriving DecidableEq, Repr, Hashable

/-- A stage that delivers a collective message: over TCP, a RoCE queue pair, or a stage notify. -/
def StageKind.isTransport : StageKind → Bool
  | .tcp | .roce | .notify => true
  | .compute => false

/-- What carries a cause flow (`cause_kind`): it decides how an arrival is replayed and how a
completion is bound. -/
inductive Carrier
  | tcp
  | roce
  | notify
  | compute
  deriving DecidableEq, Repr

/-- The carrier of a stage of kind `kind`. -/
def StageKind.carrier : StageKind → Carrier
  | .tcp => .tcp
  | .roce => .roce
  | .notify => .notify
  | .compute => .compute

/-- The owner offset in the lowering recurrence. -/
def ownerOffset : Algorithm → Phase → Nat
  | .ringAllReduce, .allGather => 2
  | _, _ => 1

/-- Owner of the chunk propagated by a collective stage. -/
def stageOwner (algorithm : Algorithm) (phase : Phase) (groupSize rank step : Nat) : Nat :=
  (rank + groupSize - step + ownerOffset algorithm phase) % groupSize

/-- EqualRemainderLast partition bounds for one owner. -/
def chunkBounds (totalBytes groupSize owner : Nat) : Nat × Nat :=
  let base := totalBytes / groupSize
  let offset := owner * base
  let bytes := if owner + 1 = groupSize then totalBytes - offset else base
  (offset, bytes)

def legalPosition
    (algorithm : Algorithm) (phase : Phase) (groupSize rank step : Nat) : Bool :=
  rank < groupSize && step > 0 &&
    (if algorithm.isRecursive then step ≤ groupSize.log2 else step < groupSize) &&
    match algorithm with
    | .allGather | .recursiveAllGather => phase = .allGather
    | .ringAllReduce | .recursiveAllReduce | .hierarchicalAllReduce =>
        phase = .reduceScatter || phase = .allGather
    | .reduceScatter | .recursiveReduceScatter => phase = .reduceScatter
    | .allToAll => phase = .allToAll
    | .broadcast => phase = .broadcast
    | .treeAllReduce | .nvlsAllReduce => phase = .reduce || phase = .broadcast
    | .sendRecv => phase = .sendRecv && groupSize = 2 && rank = 0 && step = 1

/-- A ring or recursive exchange starts at step one of its first phase. Every all-to-all or send/recv message
is a root because it has no predecessor in its own collective. -/
def rootPosition (algorithm : Algorithm) (phase : Phase) (step : Nat) : Bool :=
  match algorithm with
  | .allToAll | .sendRecv => true
  | .nvlsAllReduce => phase == .reduce
  -- A tree leaf can only be identified from the whole channel.
  | .treeAllReduce => false
  | _ => step = 1 && phase = algorithm.firstPhase

/-- Each rank has `2n - 3` non-root stages per ring all-reduce channel and `n - 2`
for AllGather or ReduceScatter. Recursive steps use the binary logarithm of n. -/
def nonRootStagesPerRank (algorithm : Algorithm) (groupSize : Nat) : Nat :=
  match algorithm with
  | .allGather | .reduceScatter => groupSize - 2
  | .ringAllReduce => 2 * groupSize - 3
  | .recursiveAllReduce | .recursiveReduceScatter | .recursiveAllGather =>
      algorithm.phases * groupSize.log2 - 1
  -- The hierarchy needs both dimensions and is counted separately in checkCoverage.
  | .allToAll | .sendRecv | .treeAllReduce | .hierarchicalAllReduce | .broadcast | .nvlsAllReduce => 0

/-- A complete ring channel logs every non-root release and, when gated, the release of
each of its `n` roots. -/
def expectedActivationCount (algorithm : Algorithm) (groupSize : Nat) (gated : Bool) : Nat :=
  groupSize * nonRootStagesPerRank algorithm groupSize + (if gated then groupSize else 0)

/-- Count releases over all ring channels. A dense all-to-all's `n (n - 1)` messages
and a send/recv's single message are roots, so only gated releases appear in the log. -/
def expectedActivationCountOf (algorithm : Algorithm) (groupSize channels : Nat) (gated : Bool) :
    Nat :=
  match algorithm with
  | .allToAll => if gated then groupSize * (groupSize - 1) else 0
  | .sendRecv => if gated then 1 else 0
  | .recursiveAllReduce | .recursiveReduceScatter | .recursiveAllGather =>
      if groupSize = 1 then 0 else expectedActivationCount algorithm groupSize gated
  | .broadcast => channels * ((groupSize - 1) - (if gated then 0 else 1))
  -- Each non-root edge carries a reduction and a broadcast.
  | .treeAllReduce | .nvlsAllReduce => 2 * (groupSize - 1) * channels
  | _ => channels * expectedActivationCount algorithm groupSize gated

/-- Under `UniformFloor`, each message has `floor(floor(S / n) / c)` bytes on a ring
with `c` channels or `floor(S / n)` bytes for an all-to-all pair. -/
def uniformFloorBytes (algorithm : Algorithm) (totalBytes groupSize channels : Nat) : Nat :=
  match algorithm with
  | .allToAll => totalBytes / groupSize
  | _ => totalBytes / groupSize / channels

/-- The largest initial congestion window of the executor's TCP controllers (Reno: two MSS). -/
def maxInitialWindowSegments : Nat := 2

/-- A released TCP stage fills its first window from sequence zero with full-MSS segments, the
last one trimmed to the chunk. The certificate omits the controller, so the window is bounded by
the largest initial window rather than fixed. -/
def tcpFirstWindow (mss chunkBytes packets bytes : Nat) : Bool :=
  packets ≥ 1 && packets ≤ maxInitialWindowSegments && (packets - 1) * mss < chunkBytes &&
    bytes = min chunkBytes (packets * mss)

/-- Releasing a RoCE stage anchors its pacing grid and arms the first tick at the release
instant. The release emits no packets. The certificate omits the controller rate, so the
checker accepts either armed status, `Scheduled` or `Blocked`. -/
def roceRelease (timeNs : Nat) (status : Status) (nextTimeNs packets bytes : Nat) : Bool :=
  packets = 0 && bytes = 0 && nextTimeNs = timeNs &&
    (status = .scheduled || status = .blocked)

/-- The Go-back-N receiver's in-order frontier after a data packet `[psn, psn + bytes)`: it
advances by the packet exactly when the PSN is the frontier. A duplicate or an out-of-order
packet leaves it where it is, and nothing is buffered, so no later packet fills a hole. -/
def goBackNFrontier (frontier psn bytes : Nat) : Nat :=
  if psn = frontier then frontier + bytes else frontier

/-- `goBackNFrontier` is the frontier of the queue-pair receiver that the RoCE checker replays
(`Roce.onData`, `roce.rs` `receive`), whatever its configuration, state and the packet's CE mark. -/
theorem goBackNFrontier_onData (config : Roce.ReceiverConfig) (state : Roce.ReceiverState)
    (timeNs : Nat) (packet : Roce.DataArrival) :
    (Roce.onData config state timeNs packet).state.expectedPsn =
      goBackNFrontier state.expectedPsn packet.psn packet.bytes := by
  -- Sending feedback resets only the ACK cadence, never the frontier.
  unfold Roce.onData goBackNFrontier
  by_cases hin : packet.psn = state.expectedPsn
  · by_cases hack : state.packetsSinceAck + 1 ≥ config.ackEveryPackets ∨
        state.expectedPsn + packet.bytes = config.totalBytes <;>
      simp [hin, hack, Roce.Action.sendsFeedback]
  · by_cases hdup : packet.psn < state.expectedPsn
    · by_cases hdupAck : config.duplicateAck = true <;>
        simp [hin, hdup, hdupAck, Roce.Action.sendsFeedback]
    · by_cases hnack : Roce.nackAdmitted config state timeNs = true <;>
        simp [hin, hdup, hnack, Roce.Action.sendsFeedback]

/-- A RoCE data packet starts at an MTU boundary inside the chunk. Its size is
`min(mtu, total - psn)` bytes, as in `Roce.packetSize`. -/
def roceSegment (mtu total psn bytes : Nat) : Bool :=
  mtu > 0 && psn % mtu = 0 && psn < total && bytes = min mtu (total - psn)

/-- Status and deadline written when a compute interval is released at `timeNs`. -/
def computeTimerAfter (timeNs durationNs stopTimeNs : Nat) : Status × Nat :=
  let deadline := timeNs + durationNs
  (if deadline ≤ stopTimeNs then .scheduled else .stopped, deadline)

end LeanGuard.Days.Collective
