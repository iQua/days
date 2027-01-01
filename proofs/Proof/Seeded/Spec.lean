import Std

/-!
# The seeded expert-routing matrix of an imbalanced all-to-all

A mixture-of-experts layer sends each token to a few experts and back
(D. Lepikhin et al., "GShard: Scaling Giant Models with Conditional Computation
and Automatic Sharding", arXiv:2006.16668, 2020: top-2 gating, with tokens
resharded across devices by AllToAll). Days draws the routing instead of
computing it from activations. The Days semantics are in
`docs/content/docs/workloads/algorithms.mdx`, "All-to-all", and `executor/src/seeded_matrix.rs`.
The parts follow these definitions.

* **SplitMix64.** G. L. Steele Jr., D. Lea and C. H. Flood, "Fast Splittable
  Pseudorandom Number Generators", OOPSLA 2014, pp. 453–472
  (doi:10.1145/2660193.2660195): the state advances by an odd
  constant before each output, and the output mixes the new state. The constants
  are those of S. Vigna's reference `splitmix64.c` (2015, https://prng.di.unimi.it/splitmix64.c),
  `next()`: `z = (x += 0x9e3779b97f4a7c15); z = (z ^ (z >> 30)) * 0xbf58476d1ce4e5b9;`
  `z = (z ^ (z >> 27)) * 0x94d049bb133111eb; return z ^ (z >> 31);`.
  So the `i`-th output of a generator started at `x` is the finalizer of
  `x + i * gamma (mod 2^64)`.
* **Shuffle.** R. Durstenfeld, "Algorithm 235: Random permutation", CACM
  7(7):420, 1964 (doi:10.1145/364520.364540), popularized as Algorithm P
  (Shuffling) in D. E. Knuth, *The Art of Computer Programming*, Vol. 2: for `j`
  from `t - 1` down to `1`, choose `k` in `0..=j` and exchange positions `j` and `k`.
* **Weighted draws without replacement.** C. K. Wong and M. C. Easton, "An
  Efficient Method for Weighted Sampling without Replacement", SIAM J. Comput.
  9(1):111–113, 1980 (doi:10.1137/0209009): each draw picks one of the
  remaining items with probability proportional to its weight and removes it.
  Here a draw `u` below the remaining weight selects, by inversion, the
  remaining item whose interval holds `u`.
* **Zipf popularity.** G. K. Zipf, *Human Behavior and the Principle of Least
  Effort*, 1949: the item of popularity rank `r` (from 1) has frequency
  proportional to `1 / r`.

## Differences from the standard

* A draw below `bound` is a 64-bit output modulo `bound`, not an exact uniform
  draw. The bias is below `bound / 2^64`.
* Zipf weights are integers, `⌊2^40 / (p + 1)⌋` for popularity rank `p` from 0.
  Ranks from `2^40` on have weight zero and are never drawn. Uniform weights are 1.
* The inversion lays out the remaining experts in expert index order. A seeded
  shuffle of the experts assigns the popularity ranks.
* One stream draws the permutation of each `(seed, matrix, group)`. Each source
  rank has its own stream, continued across its tokens. Days derives every
  stream seed with `mix v`, the first output of a generator started at `v`.
* Expert `e` lives on rank `⌊e / (experts / n)⌋`. Copies a source routes to its
  own rank stay local and use no wire bytes. A combine sends the transpose.
* There is no gating network, capacity factor or token dropping.
* Words have 64 bits. The matrix is refused when the copies per source, the
  total weight, a received total or a byte entry exceed `2^64 - 1`, or when the
  dimensions exceed the platform's index range `index`.
-/

namespace SeededSpec

def word : Nat := 2 ^ 64

def gamma : Nat := 0x9e3779b97f4a7c15

/-- `splitmix64.c`'s output for an updated state `z < 2^64`. -/
def finalize (z : Nat) : Nat :=
  let z := (z ^^^ (z >>> 30)) * 0xbf58476d1ce4e5b9 % word
  let z := (z ^^^ (z >>> 27)) * 0x94d049bb133111eb % word
  z ^^^ (z >>> 31)

/-- Output `i` (from 1) of a generator whose state starts at `seed`. -/
def output (seed i : Nat) : Nat := finalize ((seed + i * gamma) % word)

/-- Days' mixer: the first output of a generator started at `v`. -/
def mix (v : Nat) : Nat := output v 1

/-- Draw `i` below `bound`. -/
def draw (seed i bound : Nat) : Nat := output seed i % bound

/-- Exchange positions `j` and `k`. -/
def exchange (xs : List Nat) (j k : Nat) : List Nat :=
  (xs.set j xs[k]!).set k xs[j]!

/-- Algorithm P on `xs`. The step at position `j` (from `t - 1` down to 1) uses
draw `t - j` below `j + 1`. -/
def shuffle (seed : Nat) (xs : List Nat) : List Nat :=
  (List.range (xs.length - 1)).foldl
    (fun acc d => let j := xs.length - 1 - d; exchange acc j (draw seed (d + 1) (j + 1))) xs

inductive Skew
  | uniform
  | zipf1
  deriving DecidableEq, Repr

structure Params where
  seed : Nat
  matrix : Nat
  group : Nat
  transpose : Bool
  experts : Nat
  topk : Nat
  tokens : Nat
  bytesPerCopy : Nat
  skew : Skew
  deriving DecidableEq, Repr

def zipfScale : Nat := 2 ^ 40

/-- The weight of popularity rank `p`. -/
def weight : Skew → Nat → Nat
  | .uniform, _ => 1
  | .zipf1, p => zipfScale / (p + 1)

def key (p : Params) : Nat := mix (mix (mix p.seed ^^^ p.matrix) ^^^ p.group)

def permutationSeed (p : Params) : Nat := mix (key p ^^^ 0x5045524d)

def sourceSeed (p : Params) (source : Nat) : Nat := mix (key p ^^^ (source + 1))

/-- The popularity rank of each expert, by expert index. -/
def popularity (p : Params) : List Nat := shuffle (permutationSeed p) (List.range p.experts)

/-- The weight of each expert, by expert index. -/
def weights (p : Params) : List Nat := (popularity p).map (weight p.skew)

/-- The weight of the remaining experts with index below `e`. -/
def massBelow (ws chosen : List Nat) (e : Nat) : Nat :=
  ((List.range e).filter (· ∉ chosen)).foldr (fun i acc => ws[i]! + acc) 0

/-- The weight of all remaining experts. -/
def remaining (ws chosen : List Nat) : Nat := massBelow ws chosen ws.length

/-- Inversion over the remaining experts in index order: the expert whose
interval holds `u`. -/
def pick (ws chosen : List Nat) (u : Nat) : Option Nat :=
  (List.range ws.length).find? fun e =>
    e ∉ chosen && massBelow ws chosen e ≤ u && u < massBelow ws chosen e + ws[e]!

/-- The experts of one token in draw order, extending `chosen` by `k` draws.
Draw number `first + j + 1` makes the token's `j`-th choice. -/
def tokenDraws (ws : List Nat) (seed first : Nat) : Nat → List Nat → Option (List Nat)
  | 0, chosen => some chosen
  | k + 1, chosen => do
    let e ← pick ws chosen (draw seed (first + chosen.length + 1) (remaining ws chosen))
    tokenDraws ws seed first k (chosen ++ [e])

/-- Every copy `source` routes, token by token. Token `t` uses draws
`t * topk + 1` to `t * topk + topk` of the source's stream. -/
def copies (p : Params) (ws : List Nat) (source : Nat) : Option (List Nat) :=
  ((List.range p.tokens).mapM fun t =>
    tokenDraws ws (sourceSeed p source) (t * p.topk) p.topk []).map List.flatten

/-- Whether the parameters describe a matrix of `n` ranks. -/
def admissible (p : Params) (n : Nat) : Bool :=
  0 < n && 0 < p.experts && p.topk ≤ p.experts && p.experts % n == 0 &&
    !(p.skew == .zipf1 && p.tokens != 0 && zipfScale < p.topk)

/-- Copies by source and target rank, row-major, including local copies. -/
def dispatch (index : Nat) (p : Params) (n : Nat) : Option (List Nat) :=
  if !admissible p n || word ≤ p.tokens * p.topk || index < n || index < p.experts ||
      index < n * n then none
  else if p.tokens = 0 || p.topk = 0 then some (List.replicate (n * n) 0)
  else if word ≤ (weights p).sum then none
  else do
    let rows ← (List.range n).mapM (copies p (weights p))
    some ((List.range (n * n)).map fun i =>
      rows[i / n]!.countP fun e => e / (p.experts / n) == i % n)

/-- The wire bytes of a dispatch matrix. -/
def wire (p : Params) (n : Nat) (counts : List Nat) : Option (List Nat) :=
  let entry s t := if s = t then 0 else counts[s * n + t]! * p.bytesPerCopy
  if (List.range n).any fun s => (List.range n).any fun t => word ≤ entry s t then none
  else some ((List.range (n * n)).map fun i =>
    if p.transpose then entry (i % n) (i / n) else entry (i / n) (i % n))

/-- Row-major wire bytes: `SeededAllToAll::bytes`. -/
def bytes (index : Nat) (p : Params) (n : Nat) : Option (List Nat) :=
  (dispatch index p n).bind (wire p n)

/-- Copies received by each rank in the forward dispatch, local copies included:
`SeededAllToAll::received_copies`. -/
def received (index : Nat) (p : Params) (n : Nat) : Option (List Nat) :=
  (dispatch index p n).bind fun counts =>
    let column t := ((List.range n).map fun s => counts[s * n + t]!).sum
    if (List.range n).any fun t => word ≤ column t then none
    else some ((List.range n).map column)

/-- The bytes each source routes, local copies included. -/
def routed (p : Params) : Option Nat :=
  if word ≤ p.tokens * p.topk || word ≤ p.tokens * p.topk * p.bytesPerCopy then none
  else some (p.tokens * p.topk * p.bytesPerCopy)

inductive Refusal
  | experts
  | choices
  | size
  deriving DecidableEq, Repr

/-- Admission for `n` ranks declaring `total` bytes per source, in this order:
experts a positive multiple of `n`, at most `experts` choices, and the declared
size equal to the routed bytes. -/
def admission (p : Params) (n total : Nat) : Option Refusal :=
  if p.experts = 0 || p.experts % n != 0 then some .experts
  else if p.experts < p.topk then some .choices
  else if routed p = some total then none
  else some .size

/-! ## Lowering

An all-to-all of `n` ranks has one stage per ordered pair with bytes. The stage
`(rank, step)` for `step` in `1..n` sends `P[rank * n + target]` bytes to
`target = (rank + step) mod n`. A pair without bytes has no stage. -/

/-- The stages `rank` sends, by step: `(rank, step, target, bytes)`. -/
def sends (P : List Nat) (n rank : Nat) : List (Nat × Nat × Nat × Nat) :=
  (List.range' 1 (n - 1)).filterMap fun step =>
    let target := (rank + step) % n
    let b := P[rank * n + target]!
    if b = 0 then none else some (rank, step, target, b)

/-- The stages that deliver to `rank`, by step: `(source, step, rank, bytes)`. -/
def receipts (P : List Nat) (n rank : Nat) : List (Nat × Nat × Nat × Nat) :=
  (List.range' 1 (n - 1)).filterMap fun step =>
    let source := (rank + n - step) % n
    let b := P[source * n + rank]!
    if b = 0 then none else some (source, step, rank, b)

/-- The number of stages. -/
def stageCount (P : List Nat) (n : Nat) : Nat :=
  ((List.range n).map fun rank => (sends P n rank).length).sum

end SeededSpec
