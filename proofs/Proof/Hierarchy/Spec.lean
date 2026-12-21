import Std

/-!
# Hierarchical AllReduce on two dimensions

MPI Forum, [MPI 4.1](https://www.mpi-forum.org/docs/mpi-4.1/mpi41-report.pdf),
2 November 2023, specifies the intracommunicator results.

* §6.10.1, pp. 243–244, MPI_Reduce_scatter_block. Rank j receives reduced block j.
* §6.7, pp. 214–215, MPI_Allgather. Every rank receives all blocks in rank order.
* §6.9.6, p. 240, MPI_Allreduce. Every rank receives the same full reduction.

Use the dimension order of Cho et al., [BlueConnect](https://proceedings.mlsys.org/paper_files/paper/2019/file/0c8abcf158ed12d0dd94480681186fda-Paper.pdf#page=6),
MLSys 2019, §§3.2.2–3.2.3, Fig. 4 and Algorithm 1, pp. 6–7. Lines 1–5
define the groups, lines 6–11 reduce and scatter on successively smaller
segments, and lines 12–16 gather in reverse dimension order.

## Differences from the standard

* Model bytes and symbolic contributions to an associative commutative reduction.
  Every rank starts with its input for every block. There are no tensor values,
  arithmetic costs, padding, GPU launch costs or global barriers.
* Use exactly two dimensions and a forward ring on each. Ranks are ordered by
  increasing physical server and then increasing rail, with the same ordered
  subset of rails on every selected server. Require a rail topology. Write g
  for selected rails and s for servers. Require n = g*s ranks and positive
  S bytes divisible by n. No channel or chunk overrides, sinks or pair matrix.
  A dimension of one does no work and preserves its input. A 1×1 group emits
  nothing and cannot gate a successor.
* Undo the offset increment of Algorithm 1 line 10 using the child length,
  then restore the parent length as in §3.2.2. Literally executing lines 13–14
  in print would subtract the parent length per coordinate. For g=2, s=4,
  S=8000 and rank 2 that would give 1000−4000 instead of offset zero.
* The g local blocks of S/g bytes each contain s contiguous blocks of S/n.
  Local transfers use the ordinary NVLink delay and notification, without
  folding. The middle AllReduce runs one routed ring per rail. Within either
  dimension an owner receives its block last in scatter and sends it first
  in gather. Offsets are absolute byte offsets in the original vector.
* Keep the ordinary group and duplicate ordinals. Enumerate by phase, rank,
  then one-based step. Encode the physical width and g in the high and low
  16 bits of the existing stage channel. The first send takes the rank's entry
  waits. Each later send takes its preceding local completion and the preceding
  incoming delivery, even when changing dimensions. Both final events release
  this rank. Keep Days' event order, streams, positive lookahead and transport
  rules, with integer ns and the existing serialization rounding.
* Reject unrepresentable ranks, stage counts, widths, dependencies, byte sums
  or times. Refuse the first failing join. The physical rail inventory and
  host assignment are inputs, checked against the workload at compilation.
-/

namespace HierarchySpec

structure Profile where
  localRanks : Nat
  servers : Nat
  total : Nat
  deriving Repr, DecidableEq

def Profile.ranks (p : Profile) := p.localRanks * p.servers

def Profile.steps (p : Profile) := (p.localRanks - 1) + (p.servers - 1)

def Profile.count (p : Profile) := 2 * p.ranks * p.steps

def Profile.fits (p : Profile) : Bool :=
  0 < p.localRanks && 0 < p.servers && p.ranks < 2^32 &&
  0 < p.total && p.total < 2^64 && p.total % p.ranks == 0 && p.count < 2^32

def Profile.channel (p : Profile) (stride : Nat) := stride * 65536 + p.localRanks

/-- The first host in each row chooses a server. Column j always uses rail j
    of the selected subset. Strict host order also excludes duplicate ranks. -/
def cell (stride r host previous first column : Nat) : Bool :=
  (r == 0 || previous < host) && host / stride == first / stride &&
  host % stride == column % stride

def placement (stride g : Nat) (hosts : List Nat) : Bool :=
  0 < g && g <= stride && stride < 65536 &&
    (List.range hosts.length).all fun r =>
      cell stride r (hosts[r]?.getD 0) (hosts[r - 1]?.getD 0)
        (hosts[r - r % g]?.getD 0) (hosts[r % g]?.getD 0)

/-- After resolving every source against the host inventory. -/
def profile (p : Profile) (stride : Nat) (hosts : List Nat) : Option Profile :=
  if p.fits && hosts.length == p.ranks && placement stride p.localRanks hosts
  then some p else none

/-- After d scatter steps, the next block at coordinate r has contributions
    from exactly the preceding d coordinates and r. In gather these are
    precisely the owners of the blocks received so far, including r's own. -/
def covered (width d r i : Nat) : Prop := ∃ j ≤ d, (i + j) % width = r

/-- Symbolic reduction for segment (lane, part) at any destination. -/
def result (p : Profile) (destination lane part contributor : Nat) : Prop :=
  destination < p.ranks ∧ lane < p.localRanks ∧ part < p.servers ∧ contributor < p.ranks

structure Edge where
  gather : Bool
  rank : Nat
  step : Nat
  deriving Repr, DecidableEq

def Edge.rail (e : Edge) (p : Profile) : Bool :=
  if e.gather then e.step < p.servers else p.localRanks ≤ e.step

def Edge.width (e : Edge) (p : Profile) :=
  if e.rail p then p.servers else p.localRanks

def Edge.index (e : Edge) (p : Profile) :=
  if e.gather then
    if e.rail p then e.step else e.step - (p.servers - 1)
  else if e.rail p then e.step - (p.localRanks - 1) else e.step

def Edge.coord (e : Edge) (p : Profile) :=
  if e.rail p then e.rank / p.localRanks else e.rank % p.localRanks

def Edge.atCoord (e : Edge) (p : Profile) (j : Nat) :=
  if e.rail p then j * p.localRanks + e.rank % p.localRanks
  else e.rank / p.localRanks * p.localRanks + j

def Edge.target (e : Edge) (p : Profile) :=
  e.atCoord p ((e.coord p + 1) % e.width p)

def Edge.incoming (e : Edge) (p : Profile) : Edge :=
  { e with rank := e.atCoord p ((e.coord p + e.width p - 1) % e.width p) }

def Edge.owner (e : Edge) (p : Profile) :=
  (e.coord p + e.width p + (if e.gather then 1 else 0) - e.index p) % e.width p

def Edge.chunk (e : Edge) (p : Profile) : Nat × Nat :=
  if e.rail p then
    let bytes := p.total / p.ranks
    ((e.rank % p.localRanks * p.servers + e.owner p) * bytes, bytes)
  else
    let bytes := p.total / p.localRanks
    (e.owner p * bytes, bytes)

def Edge.previous (e : Edge) (p : Profile) : Option Edge :=
  if e.step > 1 then some { e with step := e.step - 1 }
  else if e.gather then some ⟨false, e.rank, p.steps⟩
  else none

def Edge.waits (e : Edge) (p : Profile) : Option (Edge × Edge) :=
  (e.previous p).map fun prior => (prior, prior.incoming p)

def Edge.join (e : Edge) (p : Profile) (entryBytes : Nat) : Option Nat :=
  let required := match e.waits p with
    | some (_, incoming) => (incoming.chunk p).2
    | none => entryBytes
  if required < 2^64 then some required else none

def last (p : Profile) (rank : Nat) : Option (Edge × Edge) :=
  if p.steps = 0 then none else
    let e : Edge := ⟨true, rank, p.steps⟩
    some (e, e.incoming p)

def edges (p : Profile) : List Edge :=
  [false, true].flatMap fun gather =>
    (List.range p.ranks).flatMap fun r =>
      (List.range p.steps).map fun j => ⟨gather, r, j + 1⟩

end HierarchySpec
