import Std

/-!
# Recursive halving and doubling

MPI Forum, [MPI 4.1](https://www.mpi-forum.org/docs/mpi-4.1/mpi41-report.pdf),
2 November 2023, gives the results for an intracommunicator.

* §6.10.1, pp. 243–244, MPI_Reduce_scatter_block. Reduce equal blocks from
  every participant. Rank r receives logical block r.
* §6.7, pp. 214–215, MPI_Allgather. Every rank receives block r from rank r,
  in logical rank order.
* §6.9.6, p. 240, MPI_Allreduce. Every rank receives the same full reduction.

The exchange order follows R. Rabenseifner, [Optimization of Collective Reduction
Operations](https://fs.hlrs.de/projects/rabenseifner/publ/myreduce_iccs2004_2.pdf#page=3),
ICCS 2004, §2.5, footnote 1 and Fig. 1, pp. 3–5 of the author's copy.
The distance doubles from one as the vector halves, then halves as the vector doubles.
The paper allows a permutation at the end of the scatter. Here we arrange the
logical blocks before the exchange so that each arrives at its MPI owner.

## Differences from the standard

* This is byte traffic with symbolic block and contributor identities. No tensor
  values, arithmetic cost, reduction order within a block or GPU startup model.
  Use associative, commutative reduction. Local staging and final permutation cost
  no simulated time. Offsets describe the contiguous exchange buffer, in bytes.
* The group is the ordered list of distinct host sources, or all hosts in
  ascending order. Use a power of two n = 2^k, including the identity n = 1.
  A stageless group cannot be a predecessor. No non-power-of-two preprocessing.
  S is the size of the whole vector, including for standalone gather. Require
  n equal, positive blocks. No remainder, padding, sinks, channels, tree stripes,
  all-to-all parameters or chunk override. Use a single logical channel, zero.
* At entry to scatter each rank contributes to every block. In the standalone
  gather rank r supplies just its own block. In the combined operation gather
  starts with the reduced block at each rank. Physical slot rev k b holds block b.
  At depth d the low d bits of a block's owner select its retained interval.
* Emit scatter before gather, then by ascending source rank and one-based step.
  The ordinary group and duplicate ordinals break ties between declarations.
  Rank r exchanges with r XOR 2^d. A rank's first message takes its entry waits.
  Later messages wait for the previous local send to complete and for full
  delivery from the previous peer. This applies across the phase boundary.
  Completion at each rank requires both final events. There is no global barrier.
* Time is in ns. Retain Days' ordinary traffic, stream, service-time, lookahead,
  notification and event ordering rules. There is no ring fold. Reject invalid
  ranks and dependencies, non-byte traffic and unrepresentable counts or times.
  Every inbound byte sum must fit u64. Refuse the first overflowing join.
-/

namespace RecursiveSpec

inductive Op where
  | allReduce | reduceScatter | allGather
  deriving Repr, DecidableEq

def Op.phases : Op → List Bool
  | .allReduce => [false, true]
  | .reduceScatter => [false]
  | .allGather => [true]

structure Profile where
  op : Op
  ranks : Nat
  total : Nat
  deriving Repr, DecidableEq

def Profile.depth (p : Profile) := p.ranks.log2

def Profile.count (p : Profile) : Nat :=
  p.op.phases.length * p.ranks * p.depth

def Profile.fits (p : Profile) : Bool :=
  0 < p.ranks && p.ranks < 2^32 && p.ranks == 2^p.depth &&
  0 < p.total && p.total < 2^64 && p.total % p.ranks == 0 && p.count < 2^32

/-- Admission after resolution of the declared host list. -/
def profile (op : Op) (hosts : List Nat) (total : Nat) : Option Profile :=
  let p := Profile.mk op hosts.length total
  if hosts.Nodup ∧ p.fits then some p else none

def bit (d r : Nat) : Nat := r / 2^d % 2

/-- Toggle exactly the bit for the current exchange distance. -/
def peer (d r : Nat) : Nat :=
  if bit d r = 0 then r + 2^d else r - 2^d

/-- Reverse the low d bits of a logical block number. -/
def rev : Nat → Nat → Nat
  | 0, _ => 0
  | d+1, r => 2 * rev d r + bit d r

/-- Logical block b is in rank r's interval after d scatter steps. -/
def owns (d r b : Nat) : Prop := b % 2^d = r % 2^d

/-- Rank i has contributed to r's retained blocks after d scatter steps. -/
def contributes (d r i : Nat) : Prop := i / 2^d = r / 2^d

/-- Presence of the symbolic input (block b, contributor i) during scatter. -/
def scatterData (d r b i : Nat) : Prop := owns d r b ∧ contributes d r i

/-- Gather traverses the same intervals in reverse, without merging contributors. -/
def gatherData (reduced : Bool) (d r b i : Nat) : Prop :=
  owns d r b ∧ (reduced = true ∨ i = b)

/-- The two halves are indexed at level d + 1 of the interval tree. -/
def span (k d : Nat) := 2^(k - (d + 1))

def start (k d : Nat) (gather : Bool) (r : Nat) :=
  rev (d + 1) (if gather then r else peer d r) * span k d

structure Edge where
  gather : Bool
  rank : Nat
  step : Nat
  deriving Repr, DecidableEq

def Edge.depth (e : Edge) (p : Profile) : Nat :=
  if e.gather then p.depth - e.step else e.step - 1

def Edge.target (e : Edge) (p : Profile) : Nat := peer (e.depth p) e.rank

def Edge.chunk (e : Edge) (p : Profile) : Nat × Nat :=
  let bytes := p.total / p.ranks
  (start p.depth (e.depth p) e.gather e.rank * bytes, span p.depth (e.depth p) * bytes)

/-- Which logical blocks the wire interval describes. -/
def Edge.blocks (e : Edge) (p : Profile) : List Nat :=
  let d := e.depth p
  let first := start p.depth d e.gather e.rank
  (List.range (span p.depth d)).map fun j => rev p.depth (first + j)

/-- The local predecessor, absent only on the first exchange of the operation. -/
def Edge.previous (e : Edge) (p : Profile) : Option Edge :=
  if e.step > 1 then some { e with step := e.step - 1 }
  else if e.gather && p.op == .allReduce then some ⟨false, e.rank, p.depth⟩
  else none

def Edge.opposite (e : Edge) (p : Profile) : Edge := { e with rank := e.target p }

/-- A local completion and its opposite inbound delivery, in that order. -/
def Edge.waits (e : Edge) (p : Profile) : Option (Edge × Edge) :=
  (e.previous p).map fun prior => (prior, prior.opposite p)

def Edge.join (e : Edge) (p : Profile) (entryBytes : Nat) : Option Nat :=
  let required := match e.waits p with
    | some (_, incoming) => (incoming.chunk p).2
    | none => entryBytes
  if required < 2^64 then some required else none

def last (p : Profile) (rank : Nat) : Option (Edge × Edge) :=
  if p.depth = 0 then none else
    let e : Edge := ⟨p.op != .reduceScatter, rank, p.depth⟩
    some (e, e.opposite p)

def edges (p : Profile) : List Edge :=
  p.op.phases.flatMap fun gather =>
    (List.range p.ranks).flatMap fun r =>
      (List.range p.depth).map fun j => ⟨gather, r, j + 1⟩

end RecursiveSpec
