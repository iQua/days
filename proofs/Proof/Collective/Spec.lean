import Proof.Seeded.Spec
import Proof.Recursive.Spec
import Proof.Hierarchy.Spec
import Proof.Broadcast.Spec
import Proof.Nvls.Spec

/-!
# The stages of one collective, as Days lowers it

A collective among `n` ranks moves a declared total of `S` bytes as point-to-point messages.
Days lowers each message to one stage: a reliable flow (TCP or a RoCE queue pair) from the
sending rank's host to the receiving rank's host, released when the stages it waits for are
done. This file defines which stages a collective has, what each carries and what each waits
for inside its collective.

* **Operations.** AllGather, ReduceScatter, all-reduce and all-to-all follow MPI's definitions
  (MPI Forum, *MPI: A Message-Passing Interface Standard*, version 4.1, 2023, chapter 6
  "Collective Communication": §6.7 "Gather-to-all" (`MPI_Allgather`), §6.10.1
  "MPI_REDUCE_SCATTER_BLOCK", §6.9.6 "All-Reduce" (`MPI_Allreduce`) and §6.8 "All-to-All
  Scatter/Gather" (`MPI_Alltoall`)); send/recv is one point-to-point message (chapter 3
  "Point-to-Point Communication", §3.2 "Blocking Send and Receive Operations").
* **Ring algorithms.** The ranks form a ring: the rank at position `p` sends to the rank at
  position `p + 1 (mod n)`. The data is split into `n` blocks. A ring AllGather takes `n − 1`
  steps: in the first step every rank sends its own block to its successor, and in each later
  step it forwards the block it received in the previous step (R. Thakur, R. Rabenseifner and
  W. Gropp, "Optimization of Collective Communication Operations in MPICH", IJHPCA 19(1):49–66,
  2005, §4.1 "Allgather", the ring algorithm). A ring reduce-scatter has the same message
  pattern, each rank adding its own contribution before it forwards, so after `n − 1` steps
  each rank holds one fully reduced block; a ring all-reduce is that reduce-scatter followed by
  a ring AllGather of the reduced blocks, `2(n − 1)` steps (P. Patarasuk and X. Yuan,
  "Bandwidth Optimal All-reduce Algorithms for Clusters of Workstations", JPDC 69(2):117–124,
  2009, §4 "A ring-based bandwidth optimal algorithm"; Thakur et al. §4.5 "Reduce and
  Allreduce" give the same reduce-scatter-then-allgather structure with recursive halving and
  doubling). `carried` states this forwarding rule as a recursion on the step.
* **Channels.** NCCL runs a collective over several rings ("channels") at once, each carrying
  a slice of every block. SimAI's `MockNcclGroup` builds the rings (`gen_local_ring`, lines
  197–227, and `genringchannels`, lines 229–279) and sizes every ring message as
  `data_size / nranks / ringchannels.size()` with integer division (ReduceScatter lines
  429–430, all-reduce lines 1077–1078, AllGather lines 1445–1446) and every all-to-all
  message as `data_size / nranks` (lines 366–367). SimAI `f5efb5a93ea9be7db25a8843f9f7ff54044f6062`,
  `astra-sim-alibabacloud/astra-sim/system/MockNcclGroup.cc` [4daf68d5]. The documents'
  excerpts are kept in days-gpu `evidence/proof/coverage/C5c/citations`.
* **Days' semantics.** `docs/content/docs/workloads/collectives.mdx`, "Stages" and "Keys",
  `docs/content/docs/workloads/algorithms.mdx` (the steps of each algorithm, and "Ring" for
  the two chunk policies), and `docs/content/docs/workloads/order.mdx`, "What waits for what",
  on release.

The seeded all-to-all's per-pair bytes come from `SeededSpec.bytes` (the Seeded row). Its
nonempty pairs are `SeededSpec.sends`.

## Differences from the standard

* No data moves. A stage carries a byte count and an offset into the declared total; the
  reduction itself is not modelled.
* Blocks are named by the rank that sends them first. In a Days reduce-scatter the rank at
  position `p` ends with the block of the rank at position `p + 1`, not its own as in
  `MPI_Reduce_scatter_block`; the multiset of message sizes per step is the same.
* `EqualRemainderLast`: block `o` is `⌊S/n⌋` bytes at offset `o·⌊S/n⌋`, and the last block
  also carries the remainder, so the blocks tile `[0, S)`. MPI's block collectives have equal
  blocks.
* `UniformFloor` (SimAI's rule): every ring message is `m = ⌊⌊S/n⌋/c⌋` bytes over `c`
  channels, channel `k`'s slice of block `o` sits at offset `(o·c + k)·m`, and the remainder
  is not sent. Every all-to-all pair carries `⌊S/n⌋` bytes, or its seeded size.
* Channels are explicit rank orders, each a permutation of the ranks. Without `channels` a
  ring is the ranks in declared order, one channel. More than one channel requires
  `UniformFloor`; one explicit channel may use either policy here (the compiler refuses one
  `EqualRemainderLast` channel that emits stages, before it lowers the collective).
* All-to-all stages are named by `(rank, step)` with target `rank + step (mod n)`, and a pair
  with no bytes has no stage. Send/recv sends all `S` bytes from rank 0 to rank 1 in one stage.
* Release inside a collective: a ring stage waits for its own rank's previous step on the same
  channel (sent and acknowledged) and for the previous rank's previous step (the block it
  forwards, delivered), with that message's size. The first step of an all-reduce's
  AllGather waits for the last reduce-scatter step the same way. Every other stage (the first
  ring step, every all-to-all pair, the send/recv) waits for the groups its collective
  follows at its rank (`Waits.entry`), which the dependency rules decide.
* A collective of one rank, or of zero bytes, has no stage.
-/

namespace CollectiveSpec

inductive Algorithm
  | allGather
  | reduceScatter
  | allReduce
  | allToAll
  | sendRecv
  | treeAllReduce
  | recursive (op : RecursiveSpec.Op)
  | hierarchy
  | broadcast
  | nvls
  deriving DecidableEq, Repr

/-- The algorithms whose stages are specified in this file. The other schedules
and their admission rules are specified in `Proof.Trees.Spec`, `Proof.Recursive.Spec`, `Proof.Hierarchy.Spec`, `Proof.Broadcast.Spec` and `Proof.Nvls.Spec`. -/
def Algorithm.standard : Algorithm → Bool
  | .allGather | .reduceScatter | .allReduce | .allToAll | .sendRecv => true
  | .treeAllReduce | .recursive _ | .hierarchy | .broadcast | .nvls => false

inductive Phase
  | reduceScatter
  | allGather
  | allToAll
  | sendRecv
  | reduce
  | broadcast
  deriving DecidableEq, Repr

/-- How a collective divides its declared total into messages. -/
inductive Chunk
  | equalRemainderLast
  | uniformFloor
  | seeded
  deriving DecidableEq, Repr

/-- Which messages a collective sends: one ring in rank order, explicit channel rings, every
ordered pair, one pair, a pair of trees, a recursive exchange or a two-dimensional ring. -/
inductive Pattern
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

/-- The ring phases, in order. -/
def Algorithm.phases : Algorithm → List Phase
  | .allReduce => [.reduceScatter, .allGather]
  | .reduceScatter => [.reduceScatter]
  | .allGather => [.allGather]
  | .allToAll | .sendRecv | .treeAllReduce | .recursive _ | .hierarchy | .broadcast | .nvls => []

def Algorithm.ring (a : Algorithm) : Bool := !a.phases.isEmpty

theorem Algorithm.standard_of_ring {a : Algorithm} (h : a.phases ≠ []) :
    a.standard = true := by
  cases a <;> simp_all [Algorithm.phases, Algorithm.standard]

/-- Ring steps per channel, `n − 1` per phase; one exchange round for an all-to-all
(`CollectiveShape::steps` sizes the AICB adapter's rings with this). -/
def steps (a : Algorithm) (n : Nat) : Nat :=
  match a with
  | .allToAll => 1
  | _ => a.phases.length * (n - 1)

/-- One collective, as lowering sees it after admission. `channels` lists explicit rings as rank
orders; `[]` is one ring in declared rank order. `pairs` holds an all-to-all's row-major bytes
per ordered pair. For a tree it holds the channel count followed by the node heads,
as decoded by `DependencySpec.treeProfile`. For a hierarchy it holds the two
dimensions followed by the physical server width. Broadcast uses the root
followed by the normalized channel orders in row-major order. NVLS uses the server
width, chunk width and reduction time followed by the head ranks. -/
structure Collective where
  algorithm : Algorithm
  n : Nat
  total : Nat
  chunk : Chunk
  channels : List (List Nat)
  pairs : List Nat
  deriving Repr

/-- The rings: the explicit channels, or the ranks in declared order. -/
def Collective.rings (C : Collective) : List (List Nat) :=
  if C.channels = [] then [List.range C.n] else C.channels

/-- The channel count. -/
def Collective.c (C : Collective) : Nat := C.rings.length

/-- The message pattern. -/
def Collective.pattern (C : Collective) : Pattern :=
  match C.algorithm with
  | .allToAll => .allPairs
  | .sendRecv => .pair
  | .treeAllReduce => .tree
  | .recursive _ => .recursive
  | .hierarchy => .hierarchy
  | .broadcast => .broadcast
  | .nvls => .nvls
  | _ => if C.channels = [] then .ringNext else .channels

/-! ## Rings -/

/-- The rank at position `p` of a ring. -/
def rankAt (ring : List Nat) (p : Nat) : Nat := ring.getD p p

/-- The position of rank `r` on a ring. -/
def posOf (ring : List Nat) (r : Nat) : Nat := ring.idxOf r

/-- The successor and predecessor of rank `r` on a ring of `n` ranks. -/
def next (ring : List Nat) (n r : Nat) : Nat := rankAt ring ((posOf ring r + 1) % n)

def prev (ring : List Nat) (n r : Nat) : Nat := rankAt ring ((posOf ring r + (n - 1)) % n)

/-- The block rank `r` forwards in step `s ≥ 1` of a phase that starts with each rank holding
block `start r`: its starting block first, then the block its predecessor forwarded in the
previous step. -/
def carried (ring : List Nat) (n : Nat) (start : Nat → Nat) : Nat → Nat → Nat
  | r, 0 => start r
  | r, 1 => start r
  | r, s + 2 => carried ring n start (prev ring n r) (s + 1)

/-- The block each rank holds when a phase starts. A ring starts with each rank's own block; an
all-reduce's AllGather starts with the block each rank finished reducing, the one its
predecessor forwarded in the last reduce-scatter step. -/
def start (ring : List Nat) (n : Nat) (a : Algorithm) (ph : Phase) (r : Nat) : Nat :=
  match a, ph with
  | .allReduce, .allGather => carried ring n (fun r => r) (prev ring n r) (n - 1)
  | _, _ => r

/-- The block rank `r` sends in step `s` of phase `ph` on `ring`. -/
def owner (ring : List Nat) (n : Nat) (a : Algorithm) (ph : Phase) (r s : Nat) : Nat :=
  carried ring n (start ring n a ph) r s

/-! ## Message sizes -/

/-- `EqualRemainderLast`: block `o`'s offset and size. -/
def block (S n o : Nat) : Nat × Nat :=
  let base := S / n
  (o * base, if o + 1 = n then S - o * base else base)

/-- `UniformFloor`: the size of every ring message over `c` channels (SimAI). -/
def uniform (S n c : Nat) : Nat := S / n / c

/-- The offset and size of the message that carries block `o` on channel `k`. -/
def slice (C : Collective) (k o : Nat) : Nat × Nat :=
  match C.chunk with
  | .uniformFloor => ((o * C.c + k) * uniform C.total C.n C.c, uniform C.total C.n C.c)
  | _ => block C.total C.n o

/-- The size every message must have at least one byte of, per the admission rule. -/
def message (C : Collective) : Nat :=
  match C.algorithm, C.chunk with
  | .sendRecv, _ => C.total
  | _, .seeded => 1
  | .allToAll, _ => C.total / C.n
  | _, .uniformFloor => uniform C.total C.n C.c
  | _, _ => C.total / C.n

/-! ## Stages -/

/-- A stage's place in its collective: phase, channel, sending rank and step. -/
structure Position where
  phase : Phase
  channel : Nat
  rank : Nat
  step : Nat
  deriving DecidableEq, Repr

/-- What a stage waits for inside its collective. `entry` stands for the groups the collective
follows, at the stage's rank. `previous` names the local stage (the rank's own earlier send)
and the inbound stage (the message it forwards), with the inbound message's size.
`receipt` requires only the delivery on that channel, as in a broadcast relay. -/
inductive Waits
  | entry
  | previous (own inbound : Position) (bytes : Nat)
  | receipt (inbound : Position) (bytes : Nat)
  deriving DecidableEq, Repr

/-- One message: its position, the receiving rank, its offset and size, and what it waits for. -/
structure Stage where
  pos : Position
  target : Nat
  offset : Nat
  bytes : Nat
  waits : Waits
  deriving DecidableEq, Repr

/-- Step `s` of phase number `i` on channel `k` at rank `r`. -/
def ringStage (C : Collective) (i k r s : Nat) : Stage :=
  let ring := C.rings.getD k []
  let phases := C.algorithm.phases
  let ph := phases.getD i .allGather
  let place := fun ph r s => Position.mk ph k r s
  let size := fun ph r s => (slice C k (owner ring C.n C.algorithm ph r s)).2
  let waits :=
    if 1 < s then
      .previous (place ph r (s - 1)) (place ph (prev ring C.n r) (s - 1))
        (size ph (prev ring C.n r) (s - 1))
    else if 0 < i then
      let first := phases.getD (i - 1) .reduceScatter
      .previous (place first r (C.n - 1)) (place first (prev ring C.n r) (C.n - 1))
        (size first (prev ring C.n r) (C.n - 1))
    else .entry
  let (offset, bytes) := slice C k (owner ring C.n C.algorithm ph r s)
  ⟨place ph r s, next ring C.n r, offset, bytes, waits⟩

/-- A ring's stages by phase, channel, rank and step. -/
def ringStages (C : Collective) : List Stage :=
  (List.range C.algorithm.phases.length).flatMap fun i =>
    (List.range C.c).flatMap fun k =>
      (List.range C.n).flatMap fun r =>
        (List.range' 1 (C.n - 1)).map fun s => ringStage C i k r s

/-- An all-to-all's stages: each rank's nonempty pairs by step. -/
def pairStages (C : Collective) : List Stage :=
  (List.range C.n).flatMap fun r =>
    (SeededSpec.sends C.pairs C.n r).map fun (r, s, t, b) =>
      ⟨⟨.allToAll, 0, r, s⟩, t, 0, b, .entry⟩

/-- Every stage of a standard algorithm in expansion order. -/
def stages (C : Collective) : List Stage :=
  if C.n ≤ 1 ∨ C.total = 0 then []
  else match C.algorithm with
    | .allToAll => pairStages C
    | .sendRecv => [⟨⟨.sendRecv, 0, 0, 1⟩, 1, 0, C.total, .entry⟩]
    | _ => ringStages C

/-- An all-to-all's bytes per ordered pair: `⌊S/n⌋` off the diagonal (SimAI), or the seeded
matrix. -/
def uniformPairs (S n : Nat) : List Nat :=
  (List.range (n * n)).map fun i => if i / n = i % n then 0 else S / n

/-! ## Admission -/

/-- Whether `ring` orders exactly the ranks `0 … n − 1`. -/
def orders (n : Nat) (ring : List Nat) : Prop := ring.Perm (List.range n)

/-- Declared shape rules for standard algorithms: rank counts, channels only on rings and each a
permutation of the ranks, several channels only under `UniformFloor`, a seeded size only on an
all-to-all, at least `n` bytes except for a seeded all-to-all, and at least one byte per
message. -/
def admits (C : Collective) : Prop :=
  1 ≤ C.n ∧
  (C.algorithm = .allReduce → 2 ≤ C.n) ∧
  (C.algorithm = .sendRecv → C.n = 2) ∧
  (C.channels ≠ [] → C.algorithm.ring ∧ ∀ ring ∈ C.channels, orders C.n ring) ∧
  (1 < C.channels.length → C.chunk = .uniformFloor) ∧
  (C.algorithm = .allToAll → C.chunk ≠ .equalRemainderLast) ∧
  (C.chunk = .seeded → C.algorithm = .allToAll) ∧
  (C.algorithm = .allToAll → C.pairs.length = C.n * C.n) ∧
  (C.chunk = .seeded ∨ C.n ≤ C.total) ∧
  (1 < C.n → 0 < message C)

/-! ## Facts about the definitions -/

/-- `EqualRemainderLast` blocks tile `[0, S)`: each starts where the previous ends, and the last
ends at `S`. -/
theorem block_tiles (S n o : Nat) (h : o + 1 < n) :
    (block S n o).1 + (block S n o).2 = (block S n (o + 1)).1 := by
  have : ¬ (o + 1 = n) := by omega
  simp only [block, this, ite_false, Nat.add_mul, Nat.one_mul]

theorem block_last (S n : Nat) (h : 0 < n) :
    (block S n (n - 1)).1 + (block S n (n - 1)).2 = S := by
  have e : n - 1 + 1 = n := by omega
  simp only [block, e, ite_true]
  have : (n - 1) * (S / n) ≤ S :=
    Nat.le_trans (Nat.mul_le_mul_right _ (Nat.sub_le n 1)) (Nat.mul_div_le S n)
  omega

/-- `UniformFloor` slices of distinct (block, channel) pairs are disjoint and stay inside `S`. -/
theorem uniform_inside (S n c o k : Nat) (ho : o < n) (hk : k < c) :
    (o * c + k) * uniform S n c + uniform S n c ≤ S := by
  simp only [uniform]
  have h1 : (o * c + k + 1) ≤ n * c := by
    have : o * c + k + 1 ≤ o * c + c := by omega
    have : o * c + c = (o + 1) * c := by rw [Nat.add_mul, Nat.one_mul]
    have : (o + 1) * c ≤ n * c := Nat.mul_le_mul_right _ ho
    omega
  calc (o * c + k) * (S / n / c) + S / n / c = (o * c + k + 1) * (S / n / c) := by
        rw [Nat.add_mul (o * c + k) 1, Nat.one_mul]
    _ ≤ n * c * (S / n / c) := Nat.mul_le_mul_right _ h1
    _ = n * (c * (S / n / c)) := Nat.mul_assoc _ _ _
    _ ≤ n * (S / n) := Nat.mul_le_mul_left _ (Nat.mul_div_le _ _)
    _ ≤ S := Nat.mul_div_le _ _

/-- A ring stage after the first step forwards the block its inbound predecessor carried. -/
theorem carried_forwards (ring : List Nat) (n : Nat) (st : Nat → Nat) (r s : Nat) :
    carried ring n st r (s + 2) = carried ring n st (prev ring n r) (s + 1) := rfl

/-- A ring has `phases · c · n · (n − 1)` stages. -/
theorem ringStages_length (C : Collective) :
    (ringStages C).length = C.algorithm.phases.length * (C.c * (C.n * (C.n - 1))) := by
  have h : ∀ (m x : Nat), ((List.range m).map fun _ => x).sum = m * x := by
    intro m x; induction m with
    | zero => simp
    | succ m ih => rw [List.range_succ, List.map_append, List.sum_append, ih]; simp [Nat.succ_mul]
  simp [ringStages, List.length_flatMap, h]

end CollectiveSpec
