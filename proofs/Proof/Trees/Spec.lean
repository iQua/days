import Proof.Collective.Spec

/-!
# Double binary tree AllReduce

* MPI Forum, [MPI 4.1, §6.9.6, All-Reduce](https://www.mpi-forum.org/docs/mpi-4.1/mpi41-report.pdf#page=282),
  p. 240. Every participant receives the same reduction over all the participants.
* P. Sanders, J. Speck and J. L. Träff, [Two-tree algorithms for full bandwidth broadcast,
  reduction and scan](https://doi.org/10.1016/j.parco.2009.09.001), Parallel Computing
  35 (2009), §3. Split the message between two trees with complementary internal nodes.
* Neither source fixes NVIDIA's numbering, node connections or device schedule. These follow
  NVIDIA/nccl v2.30.7-1, commit 73cf112295c33aee2b895f329f592f2a9b4b0f97,
  [src/graph/trees.cc, ncclGetBtree and ncclGetDtree](https://github.com/NVIDIA/nccl/blob/73cf112295c33aee2b895f329f592f2a9b4b0f97/src/graph/trees.cc#L32-L112),
  [src/graph/connect.cc, ncclTopoPreset and connectTrees](https://github.com/NVIDIA/nccl/blob/73cf112295c33aee2b895f329f592f2a9b4b0f97/src/graph/connect.cc#L48-L176)
  and [src/device/all_reduce.h, runTreeUpDown and runTreeSplit](https://github.com/NVIDIA/nccl/blob/73cf112295c33aee2b895f329f592f2a9b4b0f97/src/device/all_reduce.h#L86-L220).

## Differences from the standard

* Days models an intragroup commutative reduction by sets of contributing ranks. No tensor,
  operator cost, floating-point order, communicator search, GPU threads or hardware bandwidth
  is modelled. The output is a schedule of reliable messages and the conditions on their release.
* Ranks are positions in the declared sources, or in the ascending host list when omitted.
  Every host is a node except on a rail fabric, where a node is one participating server.
  Number the nodes by their first rank. A server's ranks must be contiguous. Use NCCL's
  TREE pattern with both inter-node child connections on the first local rank. Each further
  local rank attaches to the one before it. No topology search or single-server ring fold.
* Use a positive even number of stripes (default two), one per channel, allocated in pairs.
  Channel zero takes the original tree. On the second tree an even node count reflects
  the labels and an odd count rotates them forward by one. Every pair uses the same orders.
  Split the declared byte interval by integer division with the remainder on the final stripe.
  A stripe is sent in full on every edge in each direction, with no kernel chunk pipeline.
* At entry each rank contributes its own stripe. A reduction send and each root broadcast
  require that rank's entry waits and all its children's reductions on this channel.
  A relay requires delivery of its parent's broadcast. A rank exits after acknowledgement
  of all its sends and delivery of every stripe it receives from a parent. Local waits are
  ACKs, inbound waits are deliveries, including the final delivery at a leaf.
* Stage identities sort by group, phase (reduce before broadcast), channel, source and
  one-based cyclic distance to the target. The non-root endpoint names an edge in either
  direction. This fixes ties between siblings without imposing a sibling dependency.
  Time is in ns. The existing event order and transport or same-server notification determine
  delivery. There is no extra startup delay, global phase barrier or timer.
* Refuse fewer than two ranks, repeated or unmapped hosts, incompatible node orders,
  sinks, explicit ring channels, seeded sizes, chunk overrides, source counts different from the group size,
  odd or empty channel sets, empty stripes and unrepresentable stage counts. Group,
  stream, lookahead and time checks are the ordinary Days ones. Refuse a join if its
  delivered byte sum exceeds u64, including entry waits. Never wrap it.
-/

namespace TreeSpec

/-- Rank ordinals of the node heads, in order of appearance. -/
def headsOf (servers : List Nat) : List Nat :=
  (List.range servers.length).filter fun r => r == 0 || servers[r]? != servers[r - 1]?

/-- A server can occur in only one run. -/
def contiguous (servers : List Nat) : Bool :=
  ((headsOf servers).map fun r => servers.getD r 0).Nodup

structure Profile where
  ranks : Nat
  heads : List Nat
  channels : Nat
  total : Nat
  deriving Repr, DecidableEq

def Profile.fits (p : Profile) : Bool :=
  2 ≤ p.ranks && p.ranks < 2^32 && 2 ≤ p.channels && p.channels % 2 == 0 &&
    p.channels ≤ p.total && p.total < 2^64 && 2 * (p.ranks - 1) * p.channels < 2^32

/-- The topology and ordinary host/traffic checks supply the ordered server list. -/
def profile (servers : List Nat) (channels total : Nat) : Option Profile :=
  let p : Profile := ⟨servers.length, headsOf servers, channels, total⟩
  if contiguous servers && p.fits then some p else none

/-- Remove the odd leaves. The even positions, divided by two, form the smaller tree.
An odd position goes to the adjacent multiple of two with odd quotient, falling back
to the left neighbour when the right one does not exist. The root is its own parent. -/
def binaryParent (nodes i : Nat) : Nat :=
  if i = 0 then 0
  else if i % 2 = 0 then 2 * binaryParent ((nodes + 1) / 2) (i / 2)
  else if i % 4 = 1 ∧ i + 1 < nodes then i + 1 else i - 1
termination_by i

/-- The label of first-tree vertex i on the complementary tree. -/
def complement (m i : Nat) : Nat :=
  if m % 2 = 0 then m - 1 - i else (i + 1) % m

def unlabel (m r : Nat) : Nat :=
  if m % 2 = 0 then m - 1 - r else (r + m - 1) % m

def nodeParent (m k j : Nat) : Nat :=
  if k % 2 = 0 then binaryParent m j
  else complement m (binaryParent m (unlabel m j))

/-- A node head attaches to its parent node's head. Local chains point towards the head. -/
def parent (p : Profile) (k r : Nat) : Nat :=
  if r ∈ p.heads then
    p.heads.getD (nodeParent p.heads.length k (p.heads.idxOf r)) r
  else r - 1

def root (p : Profile) (k : Nat) : Nat :=
  p.heads.getD (if k % 2 = 0 then 0 else complement p.heads.length 0) 0

def children (p : Profile) (k r : Nat) : List Nat :=
  (List.range p.ranks).filter fun child => child != r && parent p k child == r

/-- The contributing ranks at r are the ranks whose route to the root passes r. -/
def route (p : Profile) (k r : Nat) : Nat → List Nat
  | 0 => [r]
  | t + 1 => if parent p k r = r then [r] else r :: route p k (parent p k r) t

def contributions (p : Profile) (k r : Nat) : List Nat :=
  (List.range p.ranks).filter fun source => r ∈ route p k source p.ranks

/-- A directed message on the edge joining a non-root rank to its parent. -/
structure Edge where
  down : Bool
  channel : Nat
  child : Nat
  deriving DecidableEq, Repr

def Edge.source (e : Edge) (p : Profile) : Nat :=
  if e.down then parent p e.channel e.child else e.child

def Edge.target (e : Edge) (p : Profile) : Nat :=
  if e.down then e.child else parent p e.channel e.child

def Edge.step (e : Edge) (p : Profile) : Nat :=
  (e.target p + p.ranks - e.source p) % p.ranks

def Edge.stripe (e : Edge) (p : Profile) : Nat × Nat :=
  CollectiveSpec.block p.total p.channels e.channel

/-- A broadcast carries the result at the root. -/
def Edge.carries (e : Edge) (p : Profile) : List Nat :=
  contributions p e.channel (if e.down then root p e.channel else e.child)

def Edge.entry (e : Edge) (p : Profile) : Bool :=
  !e.down || e.source p == root p e.channel

def Edge.waits (e : Edge) (p : Profile) : List Edge :=
  if e.entry p then (children p e.channel (e.source p)).map (Edge.mk false e.channel)
  else [⟨true, e.channel, e.source p⟩]

/-- Bytes the receiver counts before releasing the send. -/
def Edge.join (e : Edge) (p : Profile) (entryBytes : Nat) : Option Nat :=
  let total := (if e.entry p then entryBytes else 0) + (e.waits p).length * (e.stripe p).2
  if total < 2^64 then some total else none

/-- Edge enumeration before the canonical flow-key sort. -/
def edges (p : Profile) : List Edge :=
  (List.range p.channels).flatMap fun k =>
    ((List.range p.ranks).filter fun r => r != root p k).flatMap fun r =>
      [⟨false, k, r⟩, ⟨true, k, r⟩]

def sent (p : Profile) (r : Nat) : List Edge :=
  (edges p).filter fun e => e.source p == r

def received (p : Profile) (r : Nat) : List Edge :=
  (edges p).filter fun e => e.down && e.target p == r

end TreeSpec
