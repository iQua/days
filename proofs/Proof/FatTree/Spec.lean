import Proof.Rail.Spec
import Proof.Seeded.Spec

/-!
# Fat-tree equal-cost multipath routing

**The topology.** M. Al-Fares, A. Loukissas and A. Vahdat, "A Scalable,
Commodity Data Center Network Architecture", SIGCOMM 2008, §2.2 ("Clos
Networks/Fat-Trees"). A k-ary fat tree has k pods, each with two layers of k/2
switches. Each lower-layer (edge) switch connects to k/2 hosts and to every
switch of its pod's upper (aggregation) layer. There are (k/2)² core switches.
Each core switch has one port to each pod, and consecutive aggregation-layer
ports reach the cores on (k/2) strides (§2.2), so aggregation switch g of every
pod connects to row g of the core grid (§3.2 addresses the cores by their grid
coordinates). There are (k/2)² equal-cost shortest paths between hosts in
different pods (§3.1).

**Equal-cost multipath.** §2.1.3 of the same paper: "ECMP performs static load
splitting among flows". RFC 2991 §4 ("Modulo-N Hash"): "To select a next-hop
from the list of N next-hops, the router performs a modulo-N hash over the
packet header fields that identify a flow." RFC 2992 §2.2: while the next-hop
set is unchanged, "the same next-hop will be chosen for a given flow". On the
way up a fat tree every uplink is on a shortest path to any switch outside the
subtree, and on the way down the path is unique.

**The hash.** SplitMix64's output function (G. L. Steele Jr., D. Lea and
C. H. Flood, "Fast Splittable Pseudorandom Number Generators", OOPSLA 2014;
constants of S. Vigna's `splitmix64.c`), as `SeededSpec.mix`. Days hashes the
flow's semantic identity instead of header fields. The identity and its word
order are Days semantics: `docs/content/docs/network/topologies.mdx`, "Fat tree",
and `docs/content/docs/network/routing.mdx`, "One path for each flow" ("The hash
is computed from the `seed` and from everything that describes the flow"),
`docs/content/docs/reference/certificates.mdx`, "ecmp_events.csv and
ecmp_manifest.csv" (the INPUT-only ECMP manifest from which LeanGuard recomputes
the hash), and LeanGuard's checker
`lean/LeanGuard/Days/EcmpEventLog.lean` (`DcqcnInputs.seedWords`,
`mixTrafficSeed`, `fatTreeFlowHash`).

**Physical links.** `RailSpec.links`: up from the source host, across each
switch hop, down to the target host.

## Differences from the standard

* Days numbers the switches edge, aggregation, core. Edge switch i of pod p is
  `p·(k/2) + i`, aggregation switch g of pod p is `k²/2 + p·(k/2) + g`, and
  core (g, c) is `k² + g·(k/2) + c`. Host o of edge switch e is `o·(k²/2) + e`.
  Al-Fares uses the addresses `10.pod.switch.ID` and `10.k.j.i`.
* An edge switch has 1 to k/2 hosts (default 1), not exactly k/2.
* Days requires k positive and even, below `2^32`, with `k²`, the switch count
  `k² + k²/4` and the cable count `k³/2` below `2^32`, and fewer than
  `2^32 − 1` hosts: its graph numbers switches and cables in 32 bits.
* Any switch graph whose switches and cables are exactly those of a k-ary fat
  tree qualifies, in any cable order and orientation, including a custom graph.
  `FatTreeEcmp` refuses every other graph, before any flow and even without
  flows.
* Al-Fares §3 routes with two-level tables and flow classification. Days uses
  the ECMP baseline: one path per flow, chosen when the scenario is lowered.
  The edge tier picks uplink `h mod (k/2)` of its pod's aggregation switches in
  ascending order. The aggregation tier picks uplink `⌊h / 2^32⌋ mod (k/2)` of
  its core row in ascending order. `h` is one 64-bit word for the whole path,
  not a per-switch hash of header fields.
* The hash input is the flow's semantic identity, not its header. A zero
  priority, ring channel 0, random pairing and a disabled RoCE window add no
  words, so flows without these features keep their hashes. The TCP tags spell
  `TPC_RENO`, `TPC_CUBI` and `TPC_DCTC` (the per-flow DCTCP profile of RFC 8257 §4.1).
  Selective acknowledgement inserts `TCP_SACK` immediately before the controller tag.
  Swift contributes its 15 settings. Only when PLB is enabled, append the tag
  `PLB_CFG`, the target multiplier and congestion threshold in Q16, then the
  consecutive-round threshold. An NSCC pair adds the tag `NSCC_CC`, its base round trip,
  target queueing delay and quick-adapt threshold in nanoseconds, then its feedback class.
  A Falcon pair adds the tag `FALCON`, the 15 settings that it shares with Swift, 16 settings of
  its own, then the words of PLB when it is enabled.
* The feedback (ACKs and NACKs) follows the reversed forward path. A real
  fabric would hash the reverse header independently.
* A routed flow whose source or target host attaches to a switch other than an
  edge switch is refused; the first such flow in flow order names the refusal.
  Two hosts on one edge switch use that switch alone.
-/

namespace FatTreeSpec

open RailSpec (Node links)

/-! ## The k-ary fat tree (Al-Fares §2.2) -/

structure Tree where
  k : Nat
  deriving DecidableEq

namespace Tree

/-- Switches per pod and layer, and the side of the core grid. -/
def width (t : Tree) : Nat := t.k / 2

/-- Edge switches: k pods of k/2. There are as many aggregation switches. -/
def leaves (t : Tree) : Nat := t.k * t.width

def cores (t : Tree) : Nat := t.width * t.width

def nodes (t : Tree) : Nat := 2 * t.leaves + t.cores

def edge (t : Tree) (p i : Nat) : Nat := p * t.width + i

def agg (t : Tree) (p g : Nat) : Nat := t.leaves + p * t.width + g

def core (t : Tree) (g c : Nat) : Nat := 2 * t.leaves + g * t.width + c

/-- The pod of edge switch `e`. -/
def pod (t : Tree) (e : Nat) : Nat := e / t.width

/-- Every cable: each edge switch to each aggregation switch of its pod, then
each aggregation switch g to row g of the core grid. Pods, switches and ports
in ascending order, which is the order Days builds them in. -/
def cables (t : Tree) : List (Nat × Nat) :=
  ((List.range t.k).flatMap fun p => (List.range t.width).flatMap fun i =>
    (List.range t.width).map fun g => (t.edge p i, t.agg p g)) ++
  ((List.range t.k).flatMap fun p => (List.range t.width).flatMap fun g =>
    (List.range t.width).map fun c => (t.agg p g, t.core g c))

/-- `h` hosts on every edge switch: `(host, edge switch)`, host ordinal major. -/
def hosts (t : Tree) (h : Nat) : List (Nat × Nat) :=
  (List.range h).flatMap fun o => (List.range t.leaves).map fun e => (o * t.leaves + e, e)

end Tree

/-- A cable as an unordered pair. -/
def undirected (e : Nat × Nat) : Nat × Nat := (min e.1 e.2, max e.1 e.2)

/-- Switch graph `(n, edges)` is the k-ary fat tree: it has the tree's switches
and exactly its cables, each once, in any order and orientation. -/
def Tree.Is (t : Tree) (n : Nat) (edges : List (Nat × Nat)) : Prop :=
  2 ≤ t.k ∧ t.k % 2 = 0 ∧ n = t.nodes ∧ (edges.map undirected).Perm t.cables

/-! ## The FatTree builder's admission -/

def word32 : Nat := 2 ^ 32

structure Config where
  k : Nat
  /-- `hosts_per_edge`, if given. -/
  hosts : Option Nat

inductive Refusal where
  /-- k does not fit 32 bits. -/
  | wide
  | odd
  | zero
  /-- The host count per edge switch is outside `1..=k/2`. -/
  | hosts
  /-- `k²`, the switch count, the cable count or the host count is too large. -/
  | layer
  | switches
  | cables
  | hostCount
  deriving DecidableEq

/-- Days' checks in order: the first that fails names the refusal. -/
def Config.checks (c : Config) : List (Bool × Refusal) :=
  let h := c.hosts.getD 1
  let t : Tree := ⟨c.k⟩
  [(decide (c.k < word32), .wide),
   (decide (c.k % 2 = 0), .odd),
   (decide (c.k ≠ 0), .zero),
   (decide (1 ≤ h ∧ h ≤ c.k / 2), .hosts),
   (decide (c.k * c.k < word32), .layer),
   (decide (c.k * c.k + c.k * c.k / 4 < word32), .switches),
   (decide (c.k * c.k / 2 * c.k < word32), .cables),
   (decide (t.leaves * h < word32 - 1), .hostCount)]

/-- The tree and the host attachments, or the first refusal. -/
def Config.accept (c : Config) : Except Refusal (Tree × List (Nat × Nat)) :=
  match c.checks.find? (fun check => !check.1) with
  | some (_, refusal) => .error refusal
  | none => .ok (⟨c.k⟩, Tree.hosts ⟨c.k⟩ (c.hosts.getD 1))

/-! ## Equal-cost selection (RFC 2991 §4, modulo-N over ascending next hops) -/

namespace Tree

/-- The uplinks of switch `s`, ascending: an edge switch's pod aggregation
switches, or an aggregation switch's core row. -/
def uplinks (t : Tree) (s : Nat) : List Nat :=
  if s < t.leaves then (List.range t.width).map (t.agg (t.pod s))
  else (List.range t.width).map (t.core ((s - t.leaves) % t.width))

/-- Modulo-N choice among the equal-cost next hops `xs`. -/
def pick (xs : List Nat) (h : Nat) : Nat := xs[h % xs.length]!

/-- The aggregation switch of pod `p` below core `s`: the core's only port to `p`. -/
def down (t : Tree) (s p : Nat) : Nat := t.agg p ((s - 2 * t.leaves) / t.width)

/-- The switch path of a flow with hash `h` from edge switch `s` to edge switch
`d`. The edge tier hashes `h`, the aggregation tier `⌊h / 2^32⌋`. `none` when
an endpoint switch is not an edge switch. -/
def route (t : Tree) (s d h : Nat) : Option (List Nat) :=
  if s < t.leaves ∧ d < t.leaves then
    some <|
      if s = d then [s]
      else
        let up := pick (t.uplinks s) h
        if t.pod s = t.pod d then [s, up, d]
        else
          let top := pick (t.uplinks up) (h / 2 ^ 32)
          [s, up, top, t.down top (t.pod d), d]
  else none

end Tree

/-! ## The semantic hash -/

/-- ASCII mnemonic `s` (at most 8 characters), left-aligned in a 64-bit word. -/
def tag (s : String) : Nat :=
  (s.toList.map Char.toNat ++ List.replicate (8 - s.length) 0).foldl (fun n b => n * 256 + b) 0

/-- The starting word of every flow seed. -/
def iv : Nat := 0x6a09e667f3bcc909

def bit (b : Bool) : Nat := if b then 1 else 0

/-- A DCQCN controller and pacer, in its documented field order. -/
structure Dcqcn where
  initialRate : Nat
  minimumRate : Nat
  maximumRate : Nat
  additiveRate : Nat
  hyperRate : Nat
  g : Nat
  alphaInterval : Nat
  decreaseInterval : Nat
  increaseInterval : Nat
  fastRecoverySteps : Nat
  clampTargetRate : Bool
  pacingInterval : Nat
  feedbackPriority : Nat

def Dcqcn.words (d : Dcqcn) : List Nat :=
  [d.initialRate, d.minimumRate, d.maximumRate, d.additiveRate, d.hyperRate, d.g,
    d.alphaInterval, d.decreaseInterval, d.increaseInterval, d.fastRecoverySteps,
    bit d.clampTargetRate, 0, d.pacingInterval, d.feedbackPriority]

structure Swift where
  baseTarget : Nat
  hop : Nat
  flowScale : Nat
  minCwnd : Nat
  maxCwndPackets : Nat
  initialCwnd : Nat
  rxPackets : Nat
  rxBytes : Nat
  rxServiceBps : Nat
  ai : Nat
  beta : Nat
  maxCut : Nat
  ema : Nat
  rxTarget : Nat
  feedbackPriority : Nat
  plb : Option (Nat × Nat × Nat) := none

/-- The settings of PLB, if the sender has it. -/
def labelWords : Option (Nat × Nat × Nat) → List Nat
  | none => []
  | some (multiplier, threshold, attempts) => [tag "PLB_CFG", multiplier, threshold, attempts]

def Swift.words (s : Swift) : List Nat :=
  [s.baseTarget, s.hop, s.flowScale, s.minCwnd, s.maxCwndPackets, s.initialCwnd,
    s.rxPackets, s.rxBytes, s.rxServiceBps, s.ai, s.beta, s.maxCut, s.ema,
    s.rxTarget, s.feedbackPriority] ++ labelWords s.plb

structure Hpcc where
  baseRttNs : Nat
  targetPpm : Nat
  aiBytes : Nat
  maxStage : Nat
  minRateBps : Nat
  maxRateBps : Nat
  intBytesPerHop : Nat
  feedbackPriority : Nat
  deriving DecidableEq

def Hpcc.words (h : Hpcc) : List Nat :=
  [h.baseRttNs, h.targetPpm, h.aiBytes, h.maxStage, h.minRateBps, h.maxRateBps,
    h.intBytesPerHop, h.feedbackPriority]

structure Nscc where
  baseRttNs : Nat
  targetNs : Nat
  qaThresholdNs : Nat
  feedbackPriority : Nat
  deriving DecidableEq

def Nscc.words (n : Nscc) : List Nat :=
  [n.baseRttNs, n.targetNs, n.qaThresholdNs, n.feedbackPriority]

/-- Falcon's settings. `swift` has those of the controller that it shares with Swift, and PLB. -/
structure Falcon where
  swift : Swift
  firstFcwnd : Nat
  firstNcwnd : Nat
  /-- Loss detection by PSN distance, not by RACK and TLP. -/
  distance : Bool
  oooThreshold : Nat
  rackFactor : Nat
  tlpFactor : Nat
  minTlpNs : Nat
  txWindow : Nat
  rxWindow : Nat
  arThreshold : Nat
  arRate : Nat
  ackTimeoutNs : Nat
  maxTimeouts : Nat
  maxEarly : Nat
  rxPackets : Nat
  rxBytes : Nat

def Falcon.words (f : Falcon) : List Nat :=
  Swift.words { f.swift with plb := none } ++
    [f.firstFcwnd, f.firstNcwnd, bit f.distance, f.oooThreshold, f.rackFactor, f.tlpFactor, f.minTlpNs,
      f.txWindow, f.rxWindow, f.arThreshold, f.arRate, f.ackTimeoutNs, f.maxTimeouts, f.maxEarly,
      f.rxPackets, f.rxBytes] ++ labelWords f.swift.plb

inductive Control where
  | dcqcn (d : Dcqcn)
  /-- No congestion control; the feedback priority of the pair's ACKs and NACKs. -/
  | lineRate (feedback : Nat)
  | swift (s : Swift)
  | hpcc (h : Hpcc)
  | nscc (n : Nscc)
  | falcon (f : Falcon)

/-- Queue-pair recovery mode: Go-Back-N adds no hash words so existing seeds are unchanged. -/
inductive Recovery where
  | goBackN
  | selective (reorderPackets retryLimit : Nat)

/-- A RoCE queue pair: its control, then its reliability parameters. -/
structure Roce where
  control : Control
  retransmitTimeout : Nat
  ackEvery : Nat
  nackInterval : Nat
  duplicateAck : Bool
  ackSize : Nat
  window : Nat
  variableWindow : Bool
  recovery : Recovery := .goBackN

def Roce.words (r : Roce) : List Nat :=
  [tag "ROCE_QP"] ++
  (match r.control with
    | .dcqcn d => d.words
    | .lineRate fb => [tag "NOCCLINE", fb]
    | .swift s => tag "SWIFT_CC" :: s.words
    | .hpcc h => tag "HPCCINT" :: h.words
    | .nscc n => tag "NSCC_CC" :: n.words
    | .falcon f => tag "FALCON" :: f.words) ++
  [r.retransmitTimeout, r.ackEvery, r.nackInterval, bit r.duplicateAck, r.ackSize] ++
  (if r.window ≠ 0 then [r.window, bit r.variableWindow] else []) ++
  (match r.recovery with
    | .goBackN => []
    | .selective reorderPackets retryLimit => [tag "SELECTIV", reorderPackets, retryLimit])

inductive Termination where
  | bytes (n : Nat)
  | duration (ns : Nat)

/-- The transports of a fat-tree flow key. -/
inductive Kind where
  | constant
  | reno (sack : Bool)
  | cubic (sack : Bool)
  | dctcp (sack : Bool)
  | bbr (sack : Bool)
  | roce (r : Roce)

structure Traffic where
  initialDelay : Nat
  interval : Nat
  packetSize : Nat
  termination : Termination
  kind : Kind

def Traffic.words (t : Traffic) : List Nat :=
  [t.initialDelay, t.interval, t.packetSize] ++
  (match t.termination with
    | .bytes n => [tag "BYTES", n]
    | .duration ns => [tag "DURATION", ns]) ++
  (match t.kind with
    | .constant => []
    | .reno sack => (if sack then [tag "TCP_SACK"] else []) ++ [tag "TPC_RENO"]
    | .cubic sack => (if sack then [tag "TCP_SACK"] else []) ++ [tag "TPC_CUBI"]
    | .dctcp sack => (if sack then [tag "TCP_SACK"] else []) ++ [tag "TPC_DCTC"]
    | .bbr sack => (if sack then [tag "TCP_SACK"] else []) ++ [tag "TPC_BBR3"]
    | .roce r => r.words)

inductive Pairing where
  | random
  | switchOffsetHalf
  | sameSwitchNext

def Pairing.words : Pairing → List Nat
  | .random => []
  | .switchOffsetHalf => [tag "PAIR_OFF"]
  | .sameSwitchNext => [tag "PAIR_RAC"]

/-- A flow's semantic identity, with its collective or compute stage resolved. -/
inductive Key where
  | explicit (src dst priority : Nat) (traffic : Traffic) (duplicate : Nat)
  | member (flowCount priority : Nat) (pairing : Pairing) (traffic : Traffic)
      (duplicate ordinal src dst : Nat)
  /-- A collective stage: the collective's flow count and traffic, then the
  stage's phase code, ring channel, rank and step. -/
  | stage (flowCount : Nat) (traffic : Traffic) (duplicate phase channel rank step : Nat)
  /-- A compute stage: its name's bytes, duration and rank. -/
  | compute (name : List Nat) (duration rank : Nat)

def priorityWords (p : Nat) : List Nat := if p ≠ 0 then [p] else []

def Key.words : Key → List Nat
  | .explicit src dst p traffic dup =>
    [tag "EXPLICIT", src, dst] ++ priorityWords p ++ traffic.words ++ [dup]
  | .member fc p pairing traffic dup m src dst =>
    [tag "SET_MEMB", fc] ++ priorityWords p ++ pairing.words ++ traffic.words ++ [dup, m, src, dst]
  | .stage fc traffic dup phase channel rank step =>
    [tag "COLLECTI", fc, dup, phase] ++ (if channel ≠ 0 then [channel * 2 ^ 32] else []) ++
      [rank, step] ++ traffic.words
  | .compute name duration rank => [tag "COMPUTE"] ++ name ++ [duration, rank]

/-- Absorb each word into the state with SplitMix64's output function. -/
def absorb (state : Nat) (words : List Nat) : Nat :=
  words.foldl (fun s w => SeededSpec.mix (s ^^^ w)) state

/-- The seed of key `key` under image seed `seed` (also each generator's random state). -/
def Key.seed (key : Key) (seed : Nat) : Nat := absorb (SeededSpec.mix (seed ^^^ iv)) key.words

/-- The ECMP hash of a flow in a scenario with seed `seed`. -/
def Key.hash (key : Key) (seed : Nat) : Nat := key.seed (seed ^^^ tag "ECMP_HAS")

/-! ## Routes of a flow sequence -/

inductive RouteRefusal where
  | notFatTree
  /-- Flow `i` (from 0) has an endpoint on a switch that is not an edge switch. -/
  | unreachable (i : Nat)
  deriving DecidableEq

/-- Forward and feedback links of flows `i, i+1, …`. A flow is `none` when it
does not cross the fabric (a compute stage or a local notification), else its
source host, target host and hash. `attach` gives each host's switch. -/
def Tree.routesFrom (t : Tree) (attach : Nat → Nat) :
    Nat → List (Option (Nat × Nat × Nat)) →
      Except RouteRefusal (List (List (Node × Node) × List (Node × Node)))
  | _, [] => .ok []
  | i, none :: rest => (t.routesFrom attach (i + 1) rest).map (([], []) :: ·)
  | i, some (src, dst, h) :: rest =>
    match t.route (attach src) (attach dst) h with
    | none => .error (.unreachable i)
    | some path =>
      (t.routesFrom attach (i + 1) rest).map
        ((links src dst path, links dst src path.reverse) :: ·)

open Classical in
/-- The routes of a flow sequence on switch graph `(n, edges)`. -/
noncomputable def routes (n : Nat) (edges : List (Nat × Nat)) (attach : Nat → Nat)
    (flows : List (Option (Nat × Nat × Nat))) :
    Except RouteRefusal (List (List (Node × Node) × List (Node × Node))) :=
  if h : ∃ t : Tree, t.Is n edges then (Classical.choose h).routesFrom attach 0 flows
  else .error .notFatTree

end FatTreeSpec
