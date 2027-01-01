import Std

/-!
# SimAI's rail-optimized fabric and its ECMP routes

SimAI ("SimAI: Unifying Architecture Design and Performance Tuning for
Large-Scale Large Language Model Training with Scalability and Precision",
NSDI 2025, https://ennanzhai.github.io/pub/nsdi25spring-simai.pdf) simulates
NVIDIA's rail-optimized Spectrum-X fabric with ns-3. All vendor lines below are
pinned: SimAI `f5efb5a93ea9be7db25a8843f9f7ff54044f6062` and its ns-3 submodule
`ns-3-alibabacloud` `7e3cb5b88c99abcb582c5abc3919484a4805111b`.

* **The fabric.** `Rail_Opti_SingleToR` in
  `astra-sim-alibabacloud/inputs/topo/gen_Topo_Template.py`, lines 9–92.
  A segment holds `nics_per_aswitch` servers. Its GPU `r` of each server
  attaches to the segment's rail-`r` leaf (ASW). `segment_num` is the GPU count
  divided by `gpu_per_server · nics_per_aswitch`, rounded up, and
  `asw_switch_num = segment_num · gpu_per_server` (lines 12–20). Node IDs are
  the GPUs, then the NVSwitches, ASWs and PSWs (lines 43–58). The running
  counters `ind_asw` and `group_num` of lines 61–86 pick each GPU's ASW. Every
  ASW links every PSW, both in ID order (lines 88–92).
* **Addresses.** `node_id_to_ip(id) = 0x0b000001 + (id / 256) · 0x00010000 +
  (id % 256) · 0x00000100` in `uint32_t`
  (`astra-sim-alibabacloud/astra-sim/network_frontend/ns3/common.h`,
  lines 146–149).
* **Ports.** Every ordered GPU pair has a `uint16_t` counter starting at
  10000 (`common.h` lines 120 and 1017–1023). Each message takes
  `portNumber[src][dst]++` as its source port, and its destination port is 100
  (`entry.h` lines 115 and 127).
* **Equal-cost multipath.** `SwitchNode::GetOutDev` (`simulation/src/
  point-to-point/model/switch-node.cc`, lines 63–90) hashes the 12-byte buffer
  of words `(sip, dip, sport | dport << 16)` with `EcmpHash(buf, 12,
  m_ecmpSeed)`. It takes next hop `hash % nexthops.size()`. The seed is the
  switch's node ID (line 48). `EcmpHash` (lines 142–178) is MurmurHash3_x86_32
  (A. Appleby, SMHasher `MurmurHash3.cpp`, `MurmurHash3_x86_32` and `fmix32`).
* **Feedback.** The receiver builds the ACK or NACK with the addresses and the
  ports swapped (`simulation/src/point-to-point/model/rdma-hw.cc`,
  lines 429–445). So the target's ASW hashes `(dip, sip, dport | sport << 16)`
  with its own seed.

## Differences from the standard

* Each server has one NVSwitch. Days instantiates neither NVSwitches nor
  NVLink links in the switch graph. It keeps their IDs in the numbering, so
  every ASW and PSW keeps SimAI's node ID and hash seed. Days switch index `a`
  is ASW `a`, and index `A + j` is PSW `j`.
* Days refuses a ragged last segment when there is more than one segment.
  SimAI pads it. One short segment is legal in both. Days does not check
  SimAI's one-pod PSW port limit `asw_per_psw`.
* Days requires positive parameters, a one-token `gpu_type`, a GPU count that
  is a multiple of `gpus_per_server`, counts and node IDs below `2^32`, and at
  most `2^32 - 1` ASW–PSW cables (its switch graph numbers cables in 32 bits).
* SimAI's next-hop vectors list the PSWs in breadth-first discovery order
  through `nbr2if`, a `std::map` keyed by node pointer (`common.h`,
  line 130 and lines 242–300). Days fixes the descending node-ID order measured from
  SimAI's printed routing tables (days-gpu `evidence/P16/railtopo-impl/
  psw-order`: 896 and 15,360 64-way groups).
* Each routed flow is one message with one queue pair (`_QPS_PER_CONNECTION_`
  is 1, `entry.h` line 21). Days' canonical flow order stands in for runtime
  issue order.
* Only messages that cross the fabric take a port. Collective messages that
  Days lowers to NVLink notifications take none. SimAI's counter counts every
  message of the pair. A flow between two GPUs of one server on different
  ASWs crosses the fabric in Days and NVLink in SimAI.
* Every routed endpoint is a GPU of the fabric. Days refuses any other.
-/

namespace RailSpec

def word : Nat := 2 ^ 32

/-! ## MurmurHash3, as `SwitchNode::EcmpHash` writes it -/

/-- `(x << r) | (x >> (32 - r))` on a 32-bit word. -/
def rotl (x r : Nat) : Nat := ((x <<< r) % word) ||| (x >>> (32 - r))

/-- One 4-byte block (`switch-node.cc` lines 147–155). -/
def block (h k : Nat) : Nat :=
  let k := k * 0xcc9e2d51 % word
  let k := rotl k 15
  let k := k * 0x1b873593 % word
  let h := h ^^^ k
  let h := rotl h 13
  (h + ((h <<< 2) % word + 0xe6546b64) % word) % word

/-- MurmurHash3's finalizer `fmix32` (lines 172–177). -/
def fmix (h : Nat) : Nat :=
  let h := h ^^^ (h >>> 16)
  let h := h * 0x85ebca6b % word
  let h := h ^^^ (h >>> 13)
  let h := h * 0xc2b2ae35 % word
  h ^^^ (h >>> 16)

/-- `EcmpHash(key, 4 · blocks.length, seed)` of a key made of whole 32-bit
blocks. There is no tail, and the length is XORed in before the finalizer. -/
def ecmpHash (blocks : List Nat) (seed : Nat) : Nat :=
  fmix (blocks.foldl block seed ^^^ (4 * blocks.length))

/-! ## Addresses and ports -/

def nodeIp (id : Nat) : Nat :=
  (0x0b000001 + (id / 256) * 0x00010000 % word + (id % 256) * 0x00000100) % word

/-- The source port of message `k` (from 0) of an ordered pair. -/
def sport (k : Nat) : Nat := (10000 + k) % 2 ^ 16

def dport : Nat := 100

/-! ## The fabric -/

structure Fabric where
  gpus : Nat
  perServer : Nat
  nicsPerAsw : Nat
  psws : Nat

namespace Fabric

def segment (f : Fabric) : Nat := f.perServer * f.nicsPerAsw

def segments (f : Fabric) : Nat := (f.gpus + f.segment - 1) / f.segment

def asws (f : Fabric) : Nat := f.segments * f.perServer

def servers (f : Fabric) : Nat := f.gpus / f.perServer

/-- The generator's `(ind_asw, group_num, group_account)` when it reaches GPU
`i` (lines 64–86). -/
def counters (f : Fabric) : Nat → Nat × Nat × Nat
  | 0 => (0, 0, 0)
  | i + 1 =>
    let (ind, group, account) := counters f i
    let ind := if ind + 1 = f.perServer then 0 else ind + 1
    let (group, account) :=
      if account + 1 = f.perServer * f.nicsPerAsw then (group + 1, 0) else (group, account + 1)
    (ind, group, account)

/-- The Days index of GPU `i`'s ASW: `asw_switch[group_num · gpu_per_server + ind_asw]`. -/
def aswOf (f : Fabric) (i : Nat) : Nat :=
  let (ind, group, _) := f.counters i
  group * f.perServer + ind

/-- SimAI's node ID of Days switch `s`, after the GPUs and one NVSwitch per server. -/
def simaiId (f : Fabric) (s : Nat) : Nat := f.gpus + f.servers + s

/-- Every ASW–PSW cable as Days switch indices, in the generator's order. -/
def cables (f : Fabric) : List (Nat × Nat) :=
  (List.range f.asws).flatMap fun a => (List.range f.psws).map fun j => (a, f.asws + j)

/-- Each GPU and its ASW, in GPU order. -/
def attachments (f : Fabric) : List (Nat × Nat) :=
  (List.range f.gpus).map fun i => (i, f.aswOf i)

end Fabric

/-! ## Admission -/

/-- The scenario's parameters, and whether `gpu_type` is one header token. -/
structure Config where
  gpus : Nat
  perServer : Nat
  nicsPerAsw : Nat
  psws : Nat
  nicRate : Nat
  uplinkRate : Nat
  nvlinkRate : Nat
  linkDelay : Nat
  nvlinkDelay : Nat
  token : Bool

/-- The parameters that must be positive, in the documented order
(`docs/content/docs/network/rail-fabrics.mdx`, "Keys"). -/
def Config.positive (c : Config) : List Nat :=
  [c.gpus, c.perServer, c.nicsPerAsw, c.psws, c.nicRate, c.uplinkRate, c.nvlinkRate,
    c.linkDelay, c.nvlinkDelay]

inductive Count where
  | gpus | perServer | nicsPerAsw | psws | segment | asws | nodes | cables
  deriving DecidableEq

inductive Refusal where
  /-- Parameter `i` of `Config.positive` is zero. -/
  | zero (i : Nat)
  | token
  /-- The GPU count is not a multiple of `gpus_per_server`. -/
  | servers
  /-- More than one segment of this many GPUs, the last one partial. -/
  | ragged (segment : Nat)
  | overflow (count : Count)
  deriving DecidableEq

def Config.fabric (c : Config) : Fabric := ⟨c.gpus, c.perServer, c.nicsPerAsw, c.psws⟩

/-- Days' checks in their order (`src/topos/rail.rs`): the first that fails names the refusal. -/
def Config.checks (c : Config) : List (Bool × Refusal) :=
  let f := c.fabric
  (List.range 9).map (fun i => (decide (c.positive[i]! ≠ 0), Refusal.zero i)) ++
  [(c.token, Refusal.token),
   (decide (c.gpus % c.perServer = 0), Refusal.servers),
   (decide (c.gpus < word), Refusal.overflow .gpus),
   (decide (c.perServer < word), Refusal.overflow .perServer),
   (decide (c.nicsPerAsw < word), Refusal.overflow .nicsPerAsw),
   (decide (c.psws < word), Refusal.overflow .psws),
   (decide (f.segment < word), Refusal.overflow .segment),
   (decide (c.gpus % f.segment = 0 ∨ c.gpus ≤ f.segment), Refusal.ragged f.segment),
   (decide (f.asws < word), Refusal.overflow .asws),
   (decide (c.gpus + f.servers + f.asws + c.psws < word), Refusal.overflow .nodes),
   (decide (f.asws * c.psws < word), Refusal.overflow .cables)]

def Config.accept (c : Config) : Except Refusal Fabric :=
  match c.checks.find? (fun check => !check.1) with
  | some (_, refusal) => .error refusal
  | none => .ok c.fabric

/-! ## Routes -/

/-- Days' switch indices of the PSWs, in SimAI's next-hop order (descending). -/
def Fabric.nextHops (f : Fabric) : List Nat := (List.range f.psws).reverse.map (f.asws + ·)

/-- The PSW that ASW `s` picks for a packet with header words `words`. -/
def Fabric.pick (f : Fabric) (s : Nat) (words : List Nat) : Nat :=
  f.nextHops[ecmpHash words (f.simaiId s) % f.nextHops.length]!

/-- The switches of message `k` from GPU `src` to GPU `dst`. -/
def Fabric.dataPath (f : Fabric) (src dst k : Nat) : List Nat :=
  let a := f.aswOf src
  let b := f.aswOf dst
  if a = b then [a]
  else [a, f.pick a [nodeIp src, nodeIp dst, sport k ||| (dport <<< 16)], b]

/-- The switches of that message's ACK or NACK, from `dst` back to `src`. -/
def Fabric.feedbackPath (f : Fabric) (src dst k : Nat) : List Nat :=
  let a := f.aswOf src
  let b := f.aswOf dst
  if a = b then [b]
  else [b, f.pick b [nodeIp dst, nodeIp src, dport ||| (sport k <<< 16)], a]

/-! ## Physical links -/

inductive Node where
  | host (id : Nat)
  | switch (id : Nat)
  deriving DecidableEq

/-- Consecutive switch hops. -/
def hops : List Nat → List (Node × Node)
  | a :: b :: rest => (.switch a, .switch b) :: hops (b :: rest)
  | _ => []

/-- The directed links of a route from host `src` through the switches `path`
to host `dst`: up to the first switch, across each hop, down from the last. -/
def links (src dst : Nat) (path : List Nat) : List (Node × Node) :=
  match path.head?, path.getLast? with
  | some first, some last => (.host src, .switch first) :: hops path ++ [(.switch last, .host dst)]
  | _, _ => []

/-! ## A sequence of messages -/

/-- Messages per ordered pair. -/
abbrev Counts := Nat × Nat → Nat

def Counts.bump (t : Counts) (p : Nat × Nat) : Counts :=
  fun q => if q = p then t p + 1 else t q

/-- The forward and feedback links of each flow in issue order, with the
counts after them. A flow that does not cross the fabric (`none`) gets no
links and takes no port. Days refuses a routed endpoint that is not a GPU. -/
def Fabric.routes (f : Fabric) :
    Counts → List (Option (Nat × Nat)) →
      Option (List (List (Node × Node) × List (Node × Node)) × Counts)
  | t, [] => some ([], t)
  | t, none :: rest => (f.routes t rest).map fun (rs, t') => (([], []) :: rs, t')
  | t, some (src, dst) :: rest =>
    if src < f.gpus ∧ dst < f.gpus then
      let k := t (src, dst)
      (f.routes (t.bump (src, dst)) rest).map fun (rs, t') =>
        ((links src dst (f.dataPath src dst k), links dst src (f.feedbackPath src dst k)) :: rs, t')
    else none

end RailSpec
