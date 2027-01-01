import Proof.Collective.Spec

/-!
# The partition a collective's stages must form

An image lists every collective stage with its collective's metadata (algorithm, rank count `n`,
declared total `S`, chunk and channel policies) and its own place and chunk (channel, rank,
phase, step, offset, size). Whatever produced the image, a collective's stages must divide its
declared total as its algorithm and policies prescribe. This file states that partition as facts
about the collective's stages, gathered into an aggregate: the channel and size of every stage,
and, on one ring under `EqualRemainderLast`, the block (owner) every stage forwards with its
bounds.

* **Ring algorithms.** On a ring of `n` ranks the data is split into `n` blocks; in each of the
  `n − 1` steps of a phase every rank forwards one block to its successor, so each block is
  forwarded `n − 1` times per phase, `n (n − 1)` messages per phase in all (R. Thakur,
  R. Rabenseifner and W. Gropp, "Optimization of Collective Communication Operations in MPICH",
  IJHPCA 19(1):49–66, 2005, §4.1 "Allgather" and §4.5 "Reduce and Allreduce"; P. Patarasuk and
  X. Yuan, "Bandwidth Optimal All-reduce Algorithms for Clusters of Workstations", JPDC
  69(2):117–124, 2009, §4). An all-reduce has two phases (reduce-scatter, then AllGather). The
  block a rank forwards is `CollectiveSpec.owner`, whose closed form on a ring in rank order is
  `(r + n − s + 1) mod n`, or `+ 2` in an all-reduce's AllGather (`owner_closed`).
* **Message sizes.** SimAI `MockNcclGroup` sizes every ring message as
  `data_size / nranks / ringchannels.size()` and every all-to-all message as
  `data_size / nranks` (SimAI `f5efb5a93ea9be7db25a8843f9f7ff54044f6062`,
  `astra-sim-alibabacloud/astra-sim/system/MockNcclGroup.cc`, lines 366–367, 429–430,
  1077–1078 and 1445–1446; excerpts in days-gpu `evidence/proof/coverage/C5c/citations`),
  which is `UniformFloor`. `EqualRemainderLast` is `CollectiveSpec.block`.
* **Days' semantics.** `docs/content/docs/workloads/algorithms.mdx` (the steps and bytes of
  each algorithm; "Ring" for the chunk policies; "All-to-all"; "Send and receive": a send/recv
  is one message of `S`). Further rules of Days: the stage counts per algorithm, and a seeded
  all-to-all sends at most one message per ordered pair.

## Differences from the standard

* The check is on the aggregate only: counts per channel and per owner, the sizes, and each
  owner's bounds. Which rank sends which message, and when, is checked per stage elsewhere.
* No data moves; a stage is a byte count at an offset.
* `UniformFloor` drops the remainder of `S` (SimAI); `EqualRemainderLast` gives it to the last
  block. Several channels need `UniformFloor`, and `EqualRemainderLast` is checked by owner on
  one ring in rank order only.
* A seeded all-to-all's pair sizes are the lowering's (the Seeded row); only their count is
  bounded here.
-/

namespace PartitionSpec

open CollectiveSpec

/-- A collective's metadata: its algorithm, rank count, declared total, chunk policy, and
whether its messages follow one ring in rank order (`RingNext`). -/
structure Shape where
  algorithm : Algorithm
  n : Nat
  total : Nat
  chunk : Chunk
  ringNext : Bool
  deriving DecidableEq, Repr

/-- What a collective's stages gather: the channel and size of every stage not checked by owner,
and the owner, offset and size of every stage on one ring under `EqualRemainderLast`. -/
structure Agg where
  channels : List Nat
  sizes : List Nat
  owned : List (Nat × Nat × Nat)
  deriving DecidableEq, Repr

/-- Checked by owner: one ring in rank order under `EqualRemainderLast`. -/
def Shape.oneRing (s : Shape) : Bool := s.chunk = .equalRemainderLast && s.ringNext

/-- Phases per ring step sequence: two for an all-reduce, one otherwise. -/
def phases (a : Algorithm) : Nat := if a = .allReduce then 2 else 1

/-- The block a ring stage at rank `r`, step `s` of phase `ph` forwards, on one ring in rank
order (the closed form of `CollectiveSpec.owner` on `List.range n`). -/
def ownerOf (a : Algorithm) (ph : Phase) (n r s : Nat) : Nat :=
  (r + n - s + (if a = .allReduce ∧ ph = .allGather then 2 else 1)) % n

/-- How many stages forwarded owner `o`'s block. -/
def copies (g : Agg) (o : Nat) : Nat := (g.owned.filter (·.1 = o)).length

/-- `l` has exactly `c` distinct members. -/
def Distinct (l : List Nat) (c : Nat) : Prop :=
  ∃ ks : List Nat, ks.Nodup ∧ ks.length = c ∧ ∀ k, k ∈ ks ↔ k ∈ l

/-- The partition. -/
def Partition (s : Shape) (g : Agg) : Prop :=
  match s.algorithm with
  | .allToAll =>
    Distinct g.channels 1 ∧ g.channels.length ≤ s.n * (s.n - 1) ∧
      (s.chunk = .uniformFloor →
        g.channels.length = s.n * (s.n - 1) ∧ ∀ b ∈ g.sizes, b = s.total / s.n)
  | .sendRecv => g.channels.length = 1 ∧ ∀ b ∈ g.sizes, b = s.total
  | a =>
    if s.chunk = .uniformFloor then
      -- every channel `0 … c − 1` carries `phases · n (n − 1)` messages of `⌊⌊S/n⌋/c⌋`
      ∃ c, Distinct g.channels c ∧ (∀ k, k ∈ g.channels ↔ k < c) ∧ (s.ringNext → c = 1) ∧
        (∀ k ∈ g.channels, g.channels.count k = phases a * (s.n * (s.n - 1))) ∧
        (∀ b ∈ g.sizes, b = uniform s.total s.n (max c 1))
    else
      -- one ring under `EqualRemainderLast`: every block `0 … n − 1` forwarded `phases (n − 1)`
      -- times, always with its `EqualRemainderLast` bounds
      s.oneRing ∧
      (∀ o, o ∈ g.owned.map (·.1) ↔ o < s.n) ∧
      (∀ o < s.n, copies g o = phases a * (s.n - 1)) ∧
      (∀ x ∈ g.owned, (x.2.1, x.2.2) = block s.total s.n x.1)

/-- The image's seeded table names exactly its seeded collectives, ascending by identity. -/
def SeededTable (table : List Nat) (seeded : List Nat) : Prop :=
  table.Pairwise (· < ·) ∧ ∀ id, id ∈ table ↔ id ∈ seeded

/-! ## Facts about the definitions -/

/-- An `EqualRemainderLast` ring's blocks are `n`, each forwarded `n − 1` times per phase: the
ring's stage count. -/
theorem ring_count (n p : Nat) : n * (p * (n - 1)) = p * (n * (n - 1)) := by
  rw [← Nat.mul_assoc, Nat.mul_comm n p, Nat.mul_assoc]

end PartitionSpec
