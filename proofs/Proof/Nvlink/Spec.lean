import Std

/-!
# NVLink messages inside one server, as Days lowers them

SimAI ("SimAI: Unifying Architecture Design and Performance Tuning for Large-Scale Large
Language Model Training with Scalability and Precision", NSDI 2025) runs a server's GPUs over
NVLink through one NVSwitch per server in ns-3. All vendor lines below are pinned: SimAI
`f5efb5a93ea9be7db25a8843f9f7ff54044f6062` and its ns-3 submodule `ns-3-alibabacloud`
`7e3cb5b88c99abcb582c5abc3919484a4805111b` (git blobs in brackets).

* **The path.** `Rail_Opti_SingleToR` links every GPU to its own server's NVSwitch with one
  link of rate `nvlink_bw` and propagation delay `nv_latency`
  (`astra-sim-alibabacloud/inputs/topo/gen_Topo_Template.py` lines 66–74 [4277def7]). GPUs
  `s·g … s·g + g − 1` form server `s`. A message between two GPUs of one server crosses two
  such links: sender → NVSwitch → receiver.
* **Store and forward.** A device serializes a packet of `L` bytes in `8L / R` seconds and
  the peer receives it whole one propagation delay after the last bit leaves
  (`simulation/src/point-to-point/model/qbb-net-device.cc` lines 592–634 `TransmitStart`
  [6d191ed7]; `qbb-channel.cc` lines 92–112 [38d2fbbf]). The NVSwitch forwards each received
  packet to the egress device of its destination (`nvswitch-node.cc` lines 80–112 `SendToDev`
  and 166–169 [47b13976]). This is store-and-forward packet switching: one packet over `N`
  links of rate `R` takes `N·L/R` (J. F. Kurose and K. W. Ross, *Computer Networking: A
  Top-Down Approach*, 8th ed., 2021, store-and-forward transmission). For a message of several packets
  sent back to back, `arrival_eq` below derives the last byte's arrival over the two links:
  the message's serialization, plus the largest packet once more, plus two propagation delays.
* **A shared sender port.** A GPU's NIC serves its active queue pairs round robin, one packet
  each (`qbb-net-device.cc` lines 95–139 `RdmaEgressQueue::GetNextQindex`), so `k` concurrent
  messages share the GPU's one NVLink. Days measured this in SimAI: intra-server flow times are
  about `k` times their standalone time, with `k` the channel count of a single-server ring and
  the intra-server peer count of an all-to-all (days-gpu `evidence/P16/nvlink-contention.md`,
  section 6).
* **A shared receiver port.** In an exchange through a non-blocking switch, no schedule can
  finish before the busiest input or output port has carried its total, the largest row or
  column sum of the traffic matrix (T. Inukai, "An Efficient SS/TDMA Time Slot Assignment
  Algorithm", IEEE Trans. Communications COM-27(10), 1979). Days' opt-in load model prices an
  all-to-all message by the busier of its sender's outgoing and its receiver's incoming
  same-server bytes.
* **Ring collectives.** A ring AllGather or ReduceScatter over `n` ranks takes `n − 1` steps
  and a ring all-reduce `2(n − 1)`, each step sending one `1/n` block (P. Patarasuk and X. Yuan,
  "Bandwidth Optimal All-reduce Algorithms for Clusters of Workstations", JPDC 69(2), 2009;
  R. Thakur, R. Rabenseifner and W. Gropp, "Optimization of Collective Communication
  Operations in MPICH", IJHPCA 19(1), 2005). A `c`-channel ring splits each block over `c`
  channels that start together on the same port (P16 report, section 6).
* **Start latency.** SimAI starts every flow `AS_SEND_LAT` microseconds after it is issued
  (`astra-sim-alibabacloud/astra-sim/network_frontend/ns3/entry.h` lines 128–155 [cb43eb8c]).
* **Lanes.** Days delivers a same-server message as a stage notify: the sender's timer runs a
  lead, then the notify crosses a host-to-host lane whose latency is the channel's lookahead
  (K. M. Chandy and J. Misra, "Distributed Simulation: A Case Study in Design and Verification
  of Distributed Programs", IEEE TSE SE-5(5), 1979; R. M. Fujimoto, *Parallel and Distributed
  Simulation Systems*, 2000, conservative synchronization). Days fixes the split in its
  lowering; `docs/content/docs/network/rail-fabrics.mdx`, "Within a server", gives the delay.

## Differences from the standard

* Days instantiates no NVSwitch. A same-server message is a delay with no queue, no PFC, no
  ECN and no drop. (SimAI's NVSwitch cannot pause and never marks; it drops on buffer overflow,
  which P16 never observed.)
* Days omits SimAI's start latency `AS_SEND_LAT`, payload headers, acknowledgements and the
  congestion window. It serializes payload bytes only.
* Port model: `k` equal messages share the sender port, and Days charges each of them the
  whole port time `k·b`, the time of the last to finish. `k` is fixed at lowering, not measured
  while running: the channel count of a single-server ring, the number of same-server sends a
  rank releases in one all-to-all, and 1 for a same-server hop of a ring spanning servers and
  for a send/recv. In SimAI the spanning ring's hops overlap less than its channel count (P16,
  section 6).
* A local leg of a tree, broadcast, hierarchical or recursive exchange uses
  `k = 1`. If c stripes use a port together, each takes the time it would take
  alone. In NVLS a head shares its port among the stripes it owns. A rank's
  transfers to or from h different heads can each use the full rate, so together
  they can take as little as 1/h of the time needed at one port.
* Load model (opt-in): an all-to-all message is charged `max(R_s, C_d)`, the busier of its
  sender's outgoing and its receiver's incoming same-server bytes in that exchange, which is a
  bound for the whole exchange rather than a schedule. Rings and send/recv keep the port model.
* Every serialization term is rounded up to whole nanoseconds on its own
  (`delay_bounds`: at most 2 ns above the exact time). A delay must fit in `u64` nanoseconds,
  and a load sum in `u128` bytes; Days refuses beyond.
* A message of zero bytes, a zero concurrency or a zero MTU has no delay and is refused.
* A ring whose ranks all share one server folds into one delay per rank of `steps × d`, with
  `d` the port delay of one channel's message `⌊⌊S/n⌋/c⌋` and `k = c`. Ranks do not wait for
  one another. An ungated ring's delay counts from the collective's initial delay, a gated
  ring's from its release. This agrees with timing the steps when the ranks
  start together. With unequal releases an early rank can finish before a late
  rank starts. A ring spanning servers keeps the waits at each step.
* Locality uses GPU identities only: a GPU never sends to itself over NVLink, and an identity
  outside the fabric has no server. Only collective stages use NVLink; an explicit flow between
  two GPUs of one server is routed over the NIC fabric.
* A lane's latency is the smallest delay of its ordered host pair's messages minus 1 ns, and
  each message's lead is its delay minus that latency. The sender's timer is due at the start
  offset plus the lead, which must fit in `u64` even when a gated message ignores the offset.
  The sender counts the message as complete when the timer fires. For the shortest
  message on a lane a successor can start after 1 ns. The receiver still waits
  for the full message delay.
-/

namespace NvlinkSpec

/-- Days times are `u64` nanoseconds. -/
def word : Nat := 2 ^ 64

/-- The load sums are `u128` byte counts. -/
def wide : Nat := 2 ^ 128

/-- Nanoseconds per second times bits per byte. -/
def scale : Nat := 8 * 10 ^ 9

/-! ## The store-and-forward path -/

/-- Packets of the given sizes leave the sender back to back from time 0 over a link that takes
`unit` time units per byte, reach the NVSwitch `hop` units after their last byte leaves, and are
forwarded at the same rate. `forward` returns when the switch finishes the last packet; `sent`
is when the sender finished the packets so far and `free` when the switch did. -/
def forward (unit hop : Nat) : List Nat → Nat → Nat → Nat
  | [], _, free => free
  | s :: ps, sent, free =>
    forward unit hop ps (sent + unit * s) (max (sent + unit * s + hop) free + unit * s)

/-- The time the message's last byte reaches the receiver. -/
def arrival (unit hop : Nat) (ps : List Nat) : Nat := forward unit hop ps 0 0 + hop

/-- The largest packet. -/
def largest (ps : List Nat) : Nat := ps.foldr max 0

/-- A message of `b` bytes in packets of at most `mtu` bytes: full packets, then the rest. -/
def packets (mtu : Nat) (b : Nat) : List Nat :=
  if _ : 0 < mtu ∧ mtu < b then mtu :: packets mtu (b - mtu) else [b]
termination_by b
decreasing_by omega

private theorem forward_from (unit hop : Nat) (ps : List Nat) (sent m : Nat) :
    forward unit hop ps sent (sent + hop + unit * m) =
      sent + unit * ps.sum + hop + unit * max m (largest ps) := by
  induction ps generalizing sent m with
  | nil => simp [forward, largest]
  | cons s ps ih =>
    simp only [forward]
    have e : max (sent + unit * s + hop) (sent + hop + unit * m) + unit * s =
        (sent + unit * s) + hop + unit * max m s := by
      rcases Nat.le_total m s with h | h
      · have : unit * m ≤ unit * s := Nat.mul_le_mul_left _ h
        rw [Nat.max_eq_left (by omega), Nat.max_eq_right h]
      · have : unit * s ≤ unit * m := Nat.mul_le_mul_left _ h
        rw [Nat.max_eq_right (by omega), Nat.max_eq_left h]; omega
    rw [e, ih]
    simp only [largest, List.foldr_cons, List.sum_cons, Nat.mul_add]
    have : max (max m s) (List.foldr max 0 ps) = max m (max s (List.foldr max 0 ps)) :=
      Nat.max_assoc _ _ _
    rw [this]; omega

/-- Store and forward over two links: the last byte arrives after the whole message is
serialized, the largest packet is serialized once more, and two propagation delays pass. -/
theorem arrival_eq (unit hop : Nat) (ps : List Nat) (h : ps ≠ []) :
    arrival unit hop ps = unit * ps.sum + unit * largest ps + 2 * hop := by
  cases ps with
  | nil => exact absurd rfl h
  | cons s ps =>
    simp only [arrival, forward, Nat.zero_add]
    have e : max (unit * s + hop) 0 + unit * s = unit * s + hop + unit * s := by
      rw [Nat.max_eq_left (Nat.zero_le _)]
    rw [e, forward_from]
    simp only [largest, List.foldr_cons, List.sum_cons, Nat.mul_add]
    omega

theorem packets_sum (mtu b : Nat) : (packets mtu b).sum = b := by
  induction b using Nat.strongRecOn with
  | _ b ih =>
    rw [packets]
    split
    · rw [List.sum_cons, ih (b - mtu) (by omega)]; omega
    · simp

theorem packets_largest (mtu b : Nat) (h : 0 < mtu) : largest (packets mtu b) = min b mtu := by
  induction b using Nat.strongRecOn with
  | _ b ih =>
    rw [packets]
    split
    · rename_i hb
      simp only [largest, List.foldr_cons] at ih ⊢
      rw [ih (b - mtu) (by omega)]
      omega
    · simp only [largest, List.foldr_cons, List.foldr_nil]; omega

theorem packets_ne_nil (mtu b : Nat) : packets mtu b ≠ [] := by
  rw [packets]; split <;> simp

/-! ## The rail fabric's NVLink -/

/-- The NVLink parameters of one rail fabric: GPU count, GPUs per server, the NVLink rate in
bits per second, one NVLink hop's propagation delay in nanoseconds, and whether all-to-all
messages use the load model. -/
structure Rail where
  gpus : Nat
  perServer : Nat
  rate : Nat
  prop : Nat
  load : Bool
  deriving DecidableEq, Repr

/-- The server of GPU `h`, or `none` for an identity outside the fabric. -/
def Rail.server (R : Rail) (h : Nat) : Option Nat :=
  if h < R.gpus then some (h / R.perServer) else none

/-- Whether a message from `a` to `b` crosses NVLink: two distinct GPUs of one server. -/
def Rail.together (R : Rail) (a b : Nat) : Bool :=
  a != b && (R.server a).isSome && R.server a == R.server b

/-- `⌈a / b⌉`. -/
def ceilDiv (a b : Nat) : Nat := (a + b - 1) / b

/-- Nanoseconds to serialize `bytes` at the NVLink rate, rounded up. -/
def Rail.serialize (R : Rail) (bytes : Nat) : Nat := ceilDiv (scale * bytes) R.rate

/-- The delay of a message whose sender port carries `work` bytes up to its last byte and whose
largest packet has `packet` bytes, each serialization rounded up to whole nanoseconds. -/
def Rail.delay (R : Rail) (work packet : Nat) : Nat :=
  2 * R.prop + R.serialize work + R.serialize packet

/-- The exact store-and-forward arrival, in units of `1 / rate` nanoseconds. -/
def Rail.exact (R : Rail) (work packet : Nat) : Nat :=
  arrival scale (R.prop * R.rate) (packets packet work)

/-- A delay that fits in `u64` nanoseconds. -/
def fits (d : Nat) : Option Nat := if d < word then some d else none

/-- Port model: `k` messages of `b` bytes, this one included, share the sender's port. -/
def Rail.portDelay (R : Rail) (b k mtu : Nat) : Option Nat :=
  if b = 0 ∨ k = 0 ∨ mtu = 0 then none else fits (R.delay (k * b) (min b mtu))

/-- Load model: the sender's outgoing `row` and the receiver's incoming `col` same-server bytes
of the exchange, each at least `b`. -/
def Rail.loadDelay (R : Rail) (b row col mtu : Nat) : Option Nat :=
  if b = 0 ∨ mtu = 0 ∨ row < b ∨ col < b then none else fits (R.delay (max row col) (min b mtu))

/-- Days' rounding: the delay is at least the exact store-and-forward time of one message of
`b` bytes alone on the port and less than 2 ns above it. -/
theorem delay_bounds (R : Rail) (b mtu : Nat) (hr : 0 < R.rate) (hm : 0 < mtu) :
    R.exact b mtu ≤ R.rate * R.delay b (min b mtu) ∧
      R.rate * R.delay b (min b mtu) < R.exact b mtu + 2 * R.rate := by
  have hp := packets_largest mtu b hm
  rw [Rail.exact, arrival_eq _ _ _ (packets_ne_nil mtu b), packets_sum, hp]
  simp only [Rail.delay, Rail.serialize, ceilDiv]
  have c1 := Nat.lt_mul_div_succ (scale * b + R.rate - 1) hr
  have c2 := Nat.lt_mul_div_succ (scale * min b mtu + R.rate - 1) hr
  rw [Nat.mul_add, Nat.mul_one] at c1 c2
  have d1 := Nat.div_mul_le_self (scale * b + R.rate - 1) R.rate
  have d2 := Nat.div_mul_le_self (scale * min b mtu + R.rate - 1) R.rate
  rw [Nat.mul_comm] at d1 d2
  constructor
  · rw [Nat.mul_add, Nat.mul_add]
    have : R.rate * (2 * R.prop) = 2 * (R.prop * R.rate) := by
      rw [Nat.mul_comm, Nat.mul_assoc, Nat.mul_comm R.prop]
    omega
  · rw [Nat.mul_add, Nat.mul_add]
    have : R.rate * (2 * R.prop) = 2 * (R.prop * R.rate) := by
      rw [Nat.mul_comm, Nat.mul_assoc, Nat.mul_comm R.prop]
    omega

/-! ## Lowering a workload's same-server messages -/

/-- One collective message as lowering sees it: endpoints, whether it belongs to an all-to-all,
its collective and the sending rank's position, its bytes and the MTU of its traffic. -/
structure Message where
  source : Nat
  target : Nat
  allToAll : Bool
  collective : Nat
  rank : Nat
  bytes : Nat
  mtu : Nat
  deriving DecidableEq, Repr

/-- A flow of the canonical list is a collective message or another flow (`none`). The flows
NVLink carries are the collective messages between two GPUs of one server. -/
def Rail.carried (R : Rail) (f : Option Message) : Option Message :=
  f.filter fun m => R.together m.source m.target

/-- The NVLink messages of a workload, in flow order. -/
def Rail.messages (R : Rail) (fs : List (Option Message)) : List Message :=
  fs.filterMap R.carried

/-- The number of same-server sends rank `rank` releases together in all-to-all `c`. -/
def Rail.peers (R : Rail) (fs : List (Option Message)) (c rank : Nat) : Nat :=
  (R.messages fs).countP fun m => m.allToAll && m.collective == c && m.rank == rank

/-- `R_s`: host `h`'s outgoing same-server bytes in all-to-all `c`. -/
def Rail.outgoing (R : Rail) (fs : List (Option Message)) (c h : Nat) : Nat :=
  (((R.messages fs).filter fun m => m.allToAll && m.collective == c && m.source == h).map
    Message.bytes).sum

/-- `C_d`: host `h`'s incoming same-server bytes in all-to-all `c`. -/
def Rail.incoming (R : Rail) (fs : List (Option Message)) (c h : Nat) : Nat :=
  (((R.messages fs).filter fun m => m.allToAll && m.collective == c && m.target == h).map
    Message.bytes).sum

/-- The delay of NVLink message `m` of workload `fs`. -/
def Rail.delayOf (R : Rail) (fs : List (Option Message)) (m : Message) : Option Nat :=
  if m.allToAll then
    if R.load then
      R.loadDelay m.bytes (R.outgoing fs m.collective m.source)
        (R.incoming fs m.collective m.target) m.mtu
    else R.portDelay m.bytes (R.peers fs m.collective m.rank) m.mtu
  else R.portDelay m.bytes 1 m.mtu

/-- Why lowering refuses a workload's NVLink messages, with the flow's index. -/
inductive Refusal where
  /-- A sender's outgoing load sum leaves `u128`. -/
  | outgoing (index : Nat)
  /-- A receiver's incoming load sum leaves `u128`. -/
  | incoming (index : Nat)
  /-- The message has no delay: zero bytes or MTU, or a delay beyond `u64`. -/
  | delay (index : Nat)
  deriving DecidableEq, Repr

/-- Under the load model, the first all-to-all message at which a running load sum leaves
`u128`, its sender's sum before its receiver's. -/
def Rail.overflow (R : Rail) (fs : List (Option Message)) : Option Refusal :=
  (List.range fs.length).findSome? fun i =>
    match R.carried fs[i]! with
    | some m =>
      if R.load && m.allToAll then
        if wide ≤ R.outgoing (fs.take (i + 1)) m.collective m.source then some (.outgoing i)
        else if wide ≤ R.incoming (fs.take (i + 1)) m.collective m.target then some (.incoming i)
        else none
      else none
    | none => none

/-- Each flow's NVLink delay (`none` for flows NVLink does not carry), or the first refusal. -/
def Rail.plan (R : Rail) (fs : List (Option Message)) : Except Refusal (List (Option Nat)) :=
  match R.overflow fs with
  | some e => .error e
  | none => fs.zipIdx.mapM fun (f, i) =>
    match R.carried f with
    | none => .ok none
    | some m => match R.delayOf fs m with
      | some d => .ok (some d)
      | none => .error (.delay i)

/-- The lane of ordered host pair `pair`: the smallest delay of its messages minus 1 ns, or
`none` if the pair has no NVLink message. `ds` holds each flow's delay, as `plan` returns. -/
def lane (fs : List (Option Message)) (ds : List (Option Nat)) (pair : Nat × Nat) : Option Nat :=
  ((fs.zip ds).filterMap fun (f, d) => do
    let m ← f
    let d ← d
    if (m.source, m.target) = pair then some (d - 1) else none).min?

/-- The sender's lead: the part of the delay its timer runs before the notify takes the lane. -/
def lead (delay lane : Nat) : Nat := delay - lane

/-- A notify generator's start. -/
inductive Start where
  /-- Waiting for its predecessors. -/
  | blocked
  /-- A root whose timer falls after the stop time. -/
  | stopped (time : Nat)
  /-- A root whose timer is due at `time`. -/
  | scheduled (time : Nat)
  deriving DecidableEq, Repr

/-- The start of a notify of delay `delay` on a lane of latency `lane`, whose collective starts
at `offset`. Only a root (a message without predecessors) starts at once. -/
def timer (delay lane offset : Nat) (root : Bool) (stop : Nat) : Option Start :=
  let due := offset + lead delay lane
  if word ≤ due then none
  else if !root then some .blocked
  else if stop < due then some (.stopped due)
  else some (.scheduled due)

/-! ## Single-server rings -/

/-- A ring collective as the fold reads it: whether it is a ring (AllGather, ReduceScatter or
RingAllReduce) and an all-reduce, its ranks' hosts in rank order, its declared channel count
(0 when none is declared), total bytes, MTU, initial delay and whether it waits for other
groups. -/
structure Ring where
  ring : Bool
  allReduce : Bool
  hosts : List Nat
  channels : Nat
  bytes : Nat
  mtu : Nat
  offset : Nat
  gated : Bool
  deriving DecidableEq, Repr

/-- Whether ring `g` has at least two ranks, all on rank 0's server. -/
def Rail.singleServer (R : Rail) (g : Ring) : Bool :=
  g.ring && decide (1 < g.hosts.length) && g.hosts.tail.all (R.together g.hosts.head!)

/-- Why a single-server ring has no delay, with its index. -/
inductive FoldRefusal where
  /-- No message delay: an empty message, or a total beyond `u64`. -/
  | delay (index channels message : Nat)
  /-- The initial delay plus the ring's delay leaves `u64`. -/
  | completion (index : Nat)
  deriving DecidableEq, Repr

/-- The delay of ring `g` (index `i`) if it folds, `none` if it stays a collective. -/
def Rail.foldOne (R : Rail) (i : Nat) (g : Ring) : Except FoldRefusal (Option Nat) :=
  if !R.singleServer g then .ok none
  else
    let n := g.hosts.length
    let c := if g.channels = 0 then n else g.channels
    let steps := if g.allReduce then 2 * (n - 1) else n - 1
    let message := g.bytes / n / c
    match R.portDelay message c g.mtu with
    | none => .error (.delay i c message)
    | some d =>
      if word ≤ steps * d then .error (.delay i c message)
      else if g.gated then .ok (some (steps * d))
      else if word ≤ g.offset + steps * d then .error (.completion i)
      else .ok (some (g.offset + steps * d))

/-- Each ring's folded delay or `none`, or the first refusal. -/
def Rail.fold (R : Rail) (gs : List Ring) : Except FoldRefusal (List (Option Nat)) :=
  gs.zipIdx.mapM fun (g, i) => R.foldOne i g

end NvlinkSpec
