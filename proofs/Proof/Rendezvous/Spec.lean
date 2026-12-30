import Proof.Collective.Spec

/-!
# The receiver's clear-to-send (CTS) of a collective message (R38)

A receiver tells the sender that a buffer is free before any data may leave. The control message
is the clear-to-send (CTS). A receiver has a fixed number of buffers ("slots") for each
connection, so it bounds the data that is on its way to it.

## Normative sources

* **NCCL** v2.32.7-1 (`351f33fd087e0c4d0cfb99f1c61dc13da7996c28`), directory `src`. It decides.
  * `transport/net.cc`, `sendProxyProgress` (lines 1327–1494) and `recvProxyProgress`
    (1496–1793): the counters `posted`, `transmitted`, `received` and `done`, when a receive is
    posted, when a chunk is sent and when a slot is free again.
  * `transport/net_ib/p2p.cc`, `ncclIbIsend` (275–390, line 295 is the wait for the CTS),
    `ncclIbPostFifo` (393–457: the CTS message) and `ncclIbIrecv` (459–569: a CTS for each
    receive, line 563).
  * `transport/net_ib/common.h` lines 279–286 (`ncclIbSendFifo`, one CTS entry), 339, 526–530;
    `transport/net_ib/p2p.h` lines 22–33 (queue pair of the CTS);
    `transport/net_ib/connect.cc` lines 57–64 and 1335–1337 (traffic class of the CTS).
  * `include/device.h` line 26 (`NCCL_STEPS`), `include/coll_sizes.h` lines 15–28,
    `init.cc` line 1011 (buffer size), `proxy.cc` lines 434–476 and 768–799 (one operation at a
    time on a connection) and 601–619 (order of receive and send).
* **Meta**: A. Gangidi et al., *RDMA over Ethernet for Distributed AI Training at Meta Scale*,
  ACM SIGCOMM 2024, §5.2.2 with Figure 14 (p. 9: "can only post an RDMA write request after
  receiving a clear-to-send (CTS) packet"; "sends another CTS packet once the channel buffer is
  ready"; "high priority queuing at switches for CTS packets") and §6.1 (p. 10, "Rendezvous
  message performance impact").

The messages of a collective and what each of them waits for are those of
`Proof.Collective.Spec` and `Proof.Collective.DependencySpec`. This file adds to them.

## The rule in short

A **connection** is one channel from one rank to another inside one collective. Its messages, in
the order in which the sender sends them, are cut into **chunks**, numbered `0, 1, …` over the
whole connection. With `k` slots:

* the receiver posts the CTS of chunk `i` when it has entered the collective and has consumed
  the chunks before `i + 1 − k`;
* the sender starts chunk `i` when it has started the chunks before `i`, the data of `i` is
  there, the CTS of `i` has arrived, and the chunks before `i + 1 − k` are acknowledged.

A CTS waits for nothing at the sender, so a CTS needs no CTS (its target is memory that is
registered when the connection is set up, `common.h` lines 525–530).

## Differences from the source

1. **A chunk is a Days message.** It is a flow of its own, with its own window or rate, path and
   recovery, as every collective message in Days. In NCCL the chunks of a connection share one
   queue pair by default, or go round-robin over several (`common.h` line 479). So here the
   chunks that have a CTS share the link and arrive together, where on one queue pair they arrive
   one after the other. The next CTS messages then leave in groups, and later than on one queue
   pair. A message of more than `slots` chunks can take longer, the more the longer the round
   trip. Meta's setting, each message on another queue pair in turn (§4.2.4, p. 6), interleaves
   the chunks as Days does.
2. **Cut.** A message of `b` bytes gives chunks of `chunk_bytes`, the last one shorter. NCCL's
   ring cuts each chunk of the algorithm into two slices, aligned, and also sends empty ones. It
   runs a large buffer in several rounds of the whole ring. Days sends each step once.
3. **Entry.** The receiver enters when the groups that its collective follows are done at its
   host, or at the collective's initial delay when none of them runs there. This is NCCL's rule
   for a registered user buffer ("Wait until CUDA kernel has started", `net.cc` lines 1571–1575).
   With NCCL's own channel buffers the first CTS messages can leave earlier, as soon as the host
   program has launched the operation. Days does not model the host program.
4. **One collective, one set of slots.** All slots are free at the entry. NCCL starts the next
   operation of a connection when the one before it is done (`proxy.cc` lines 768–783), which
   gives the same state. Two collectives that overlap in time do not share slots.
5. **The proxy threads take no time.** NCCL polls. Here each rule acts at the instant at which its
   last condition is met. NCCL's order of posting (one chunk for each connection in a pass)
   decides ties only: see `Task.order`.
6. **Consumption.** The time in which the GPU empties a slot is `consume_ns` for each chunk, one
   chunk after the other, whatever its size. It includes NCCL's flush. In a ring NCCL's GPU also
   waits for a free slot of its own next send before it empties one. Days does not.
7. **Slots of the sender.** NCCL's sender has as many slots as the receiver, freed when the send
   is complete. A CTS in a faster class can overtake the acknowledgement, so this is a rule here
   too. The step in which the GPU fills a free slot of the sender takes no time.
8. **Slots are counted in chunks.** NCCL counts buffer steps, `min(8, 16 / subs)` of them, and a
   ring of the Simple protocol takes two for each slice in an all-reduce, an all-gather and a
   reduce-scatter: four slots of 1 MiB. These are the default values. A ring broadcast and a tree
   take one step for each slice (`coll_sizes.h` lines 24–25 and 107–109): eight slots of 512 KiB.
   Point-to-point messages use up to eight slots of at most 128 KiB. Set the two keys there.
9. **One CTS for one chunk.** NCCL can announce up to eight receives of one connection of a
   proxy in one message. Left out.
10. **The CTS is a flow of its own** from receiver to sender, with the transport of the
    collective, one device and its own path. NCCL sends it on the first queue pair of the
    connection. So here a later CTS can arrive before an earlier one. The sender looks only at
    the entry of its next chunk, as NCCL does, and starts chunks in order.
11. **Size.** 64 bytes is the size of NCCL's entry. As for other Days packets, the headers of
    lower layers are not counted. The content (address, keys, tag) is not modelled.
12. **Priority.** By default the CTS has the class of the data, as in NCCL (`NCCL_IB_FIFO_TC`
    is AUTO). Meta uses a higher class: set `cts_priority`. Acknowledgements keep their class.
13. **Loss.** The reliable transport repeats a lost CTS or chunk. NCCL gives up after seven
    retries. Its recovery on another device is left out.
14. **Later stages.** They wait for a message as before: at its sender until its last byte is
    acknowledged, at its receiver until it is delivered, here until it is consumed. With several
    chunks this means all chunks up to the last of the message.
15. **Left out:** the LL and LL128 protocols, one-sided transfers, CollNet, other network plugins,
    the split of a chunk over several queue pairs or devices, and the extra message under
    adaptive routing. Messages inside a server use no network and no CTS, as in NCCL.

## Units and ranges

Bytes, chunk numbers and nanoseconds are natural numbers. `slots` is in `1 ..= 32`, `chunk_bytes`
and `cts_bytes` are positive, `cts_priority` is in `0 ..= 7`, and all fit in 64 bits.
-/

namespace RendezvousSpec

open CollectiveSpec (Stage)

/-! ## Configuration -/

/-- `[collective.rendezvous]`. Without the table a collective has no CTS and nothing changes. -/
structure Config where
  /-- Slots of a connection at each of its two ends. -/
  slots : Nat
  /-- Bytes of a slot, hence of a full chunk. -/
  chunkBytes : Nat
  /-- Bytes of a CTS message. -/
  ctsBytes : Nat
  /-- Class of a CTS message; `none` is the class of the data. -/
  ctsPriority : Option Nat
  /-- Time in which the receiver empties one slot. -/
  consumeNs : Nat
  deriving DecidableEq, Repr

/-- NCCL's ring all-reduce, all-gather and reduce-scatter (Simple): `NCCL_STEPS = 8` steps, two
for each slice of `4 MiB / 8 · 2` bytes. CTS: `sizeof(ncclIbSendFifo) = 8 + 8 + 8·4 + 4 + 4 + 8`. -/
def Config.default : Config := ⟨4, 1048576, 64, none, 0⟩

/-- `NCCL_NET_MAX_REQUESTS` (`plugin/nccl_net.h` line 37), which bounds the steps in flight on a
connection (`net.cc` line 1325). -/
def maxSlots : Nat := 32

def Config.valid (c : Config) : Bool :=
  1 ≤ c.slots && c.slots ≤ maxSlots && 1 ≤ c.chunkBytes && c.chunkBytes < 2 ^ 64 &&
  1 ≤ c.ctsBytes && c.ctsBytes < 2 ^ 64 && c.ctsPriority.getD 0 ≤ 7 && c.consumeNs < 2 ^ 64

/-- The class of a CTS message, given the class of the data. -/
def Config.priority (c : Config) (data : Nat) : Nat := c.ctsPriority.getD data

/-! ## Chunks of a message -/

/-- The number of chunks of a message, `⌈bytes / chunk_bytes⌉`. -/
def chunkCount (c : Config) (bytes : Nat) : Nat := (bytes + c.chunkBytes - 1) / c.chunkBytes

/-- The bytes of chunk `j` of a message. -/
def chunkSize (c : Config) (bytes j : Nat) : Nat := min c.chunkBytes (bytes - j * c.chunkBytes)

def chunks (c : Config) (bytes : Nat) : List Nat :=
  (List.range (chunkCount c bytes)).map (chunkSize c bytes)

/-! ## Connections -/

/-- One channel from one rank to another. The two directions are two connections. -/
structure Connection where
  channel : Nat
  source : Nat
  target : Nat
  deriving DecidableEq, Repr

def connectionOf (s : Stage) : Connection := ⟨s.pos.channel, s.pos.rank, s.target⟩

/-- The connections of a collective's `stages`, in order of first use. `crosses a b` tells
whether a message from rank `a` to rank `b` uses the network. -/
def connections (crosses : Nat → Nat → Bool) (stages : List Stage) : List Connection :=
  ((stages.filter fun s => crosses s.pos.rank s.target).map connectionOf).eraseDups

/-- The messages of a connection, in the order of the collective's stages. For the messages of
one rank on one channel this is the order of phase and step, the order in which it sends. -/
def messages (stages : List Stage) (k : Connection) : List Stage :=
  stages.filter fun s => decide (connectionOf s = k)

/-- The first chunk of message `m`, where `sizes` are the bytes of the messages of a connection:
the number of chunks of the messages before it. -/
def first (c : Config) (sizes : List Nat) (m : Nat) : Nat :=
  ((sizes.take m).map (chunkCount c)).sum

/-- The number of chunks of a connection. -/
def total (c : Config) (sizes : List Nat) : Nat := first c sizes sizes.length

/-- The message to which chunk `i` belongs. -/
def messageOf (c : Config) (sizes : List Nat) (i : Nat) : Nat :=
  ((List.range sizes.length).find? fun m => i < first c sizes (m + 1)).getD 0

/-- The bytes of chunk `i` of a connection. -/
def sizeOf (c : Config) (sizes : List Nat) (i : Nat) : Nat :=
  let m := messageOf c sizes i
  chunkSize c (sizes.getD m 0) (i - first c sizes m)

/-! ## The two ends of a connection -/

/-- What an end does at the instant of an event. -/
inductive Action
  /-- The receiver sends the CTS of chunk `i` (`p2p.cc` line 563). -/
  | cts (i : Nat)
  /-- The receiver starts to empty the slot of chunk `i`, which takes `ns`. -/
  | copy (i ns : Nat)
  /-- The sender starts chunk `i` (`p2p.cc` line 382). -/
  | send (i : Nat)
  deriving DecidableEq, Repr

/-- Completions are used in order (`net.cc` lines 1462 and 1646–1652 test only the oldest).
`drain` moves a frontier over the numbers that follow it in `seen` and removes them. -/
def drain : Nat → Nat → List Nat → Nat × List Nat
  | 0, n, seen => (n, seen)
  | fuel + 1, n, seen => if n ∈ seen then drain fuel (n + 1) (seen.erase n) else (n, seen)

/-! ### Receiver (`recvProxyProgress`) -/

structure Receiver where
  /-- The rank has entered the collective. -/
  opened : Bool
  /-- CTS messages sent: chunks `0 … posted − 1` have a slot. NCCL's `posted`. -/
  posted : Nat
  /-- Chunks that are complete in their slot and not consumed. -/
  arrived : List Nat
  /-- Chunks `0 … consumed − 1` have left their slot. NCCL's `done`. -/
  consumed : Nat
  /-- The slot of chunk `consumed` is being emptied. -/
  copying : Bool
  deriving DecidableEq, Repr

/-- `net.cc` line 1534: all counters are zero. -/
def Receiver.init : Receiver := ⟨false, 0, [], 0, false⟩

/-- Sends a CTS for each chunk that gets a slot: `posted < nsteps` (line 1557) and
`posted < done + maxDepth` (line 1558). -/
def Receiver.post (c : Config) (count : Nat) (r : Receiver) : Receiver × List Action :=
  let limit := if r.opened then max r.posted (min count (r.consumed + c.slots)) else r.posted
  ({ r with posted := limit }, (List.range' r.posted (limit - r.posted)).map .cts)

/-- Empties the slots, oldest first: at once without a consumption time, else one at a time. -/
def Receiver.consume (c : Config) (r : Receiver) : Receiver × List Action :=
  if c.consumeNs = 0 then
    let (n, rest) := drain r.arrived.length r.consumed r.arrived
    ({ r with consumed := n, arrived := rest }, [])
  else if !r.copying ∧ r.consumed ∈ r.arrived then
    ({ r with copying := true }, [.copy r.consumed c.consumeNs])
  else (r, [])

def Receiver.settle (c : Config) (count : Nat) (r : Receiver) : Receiver × List Action :=
  let (r, copies) := r.consume c
  let (r, posts) := r.post c count
  (r, copies ++ posts)

inductive Receiver.Event
  /-- The groups that the collective follows are done at the receiver's host. -/
  | enter
  /-- The last byte of chunk `i` is delivered in order on its flow. -/
  | delivered (i : Nat)
  /-- The consumption time of the oldest slot is over (lines 1757–1772). -/
  | copied
  deriving DecidableEq, Repr

/-- One event at the receiver of a connection of `count` chunks. An event that no run produces,
a chunk without a slot or a second delivery, changes nothing. -/
def Receiver.step (c : Config) (count : Nat) (r : Receiver) : Receiver.Event →
    Receiver × List Action
  | .enter => { r with opened := true }.settle c count
  | .delivered i =>
      if r.consumed ≤ i ∧ i < r.posted ∧ i ∉ r.arrived then
        { r with arrived := i :: r.arrived }.settle c count
      else (r, [])
  | .copied =>
      if r.copying ∧ r.consumed ∈ r.arrived then
        { r with arrived := r.arrived.erase r.consumed, consumed := r.consumed + 1,
                 copying := false }.settle c count
      else (r, [])

/-! ### Sender (`sendProxyProgress` and `ncclIbIsend`) -/

structure Sender where
  /-- The data of chunks `0 … ready − 1` is there (`net.cc` line 1385). -/
  ready : Nat
  /-- CTS messages that have arrived and are not used (`ctsFifo`). -/
  granted : List Nat
  /-- Chunks `0 … started − 1` are started. NCCL's `transmitted` and `fifoHead`. -/
  started : Nat
  /-- Chunks whose last byte is acknowledged, beyond `done`. -/
  acked : List Nat
  /-- Chunks `0 … done − 1` are acknowledged. NCCL's `done`. -/
  done : Nat
  deriving DecidableEq, Repr

/-- `net.cc` line 1337. -/
def Sender.init : Sender := ⟨0, [], 0, [], 0⟩

/-- The next chunk can start: its data is there (line 1385), its CTS has arrived
(`p2p.cc` line 295) and the sender has a slot (lines 1358 and 1381). -/
def Sender.clear (c : Config) (s : Sender) : Prop :=
  s.started < s.ready ∧ s.started ∈ s.granted ∧ s.started < s.done + c.slots

instance (c : Config) (s : Sender) : Decidable (s.clear c) := by
  unfold Sender.clear; infer_instance

/-- Starts chunks in order while the next one can start. -/
def Sender.start (c : Config) : Nat → Sender → Sender × List Action
  | 0, s => (s, [])
  | fuel + 1, s =>
      if s.clear c then
        let next := { s with started := s.started + 1, granted := s.granted.erase s.started }
        ((next.start c fuel).1, .send s.started :: (next.start c fuel).2)
      else (s, [])

inductive Sender.Event
  /-- The waits of a message are met, and `n` is the number of chunks up to its last one. -/
  | data (n : Nat)
  /-- The CTS of chunk `i` has arrived. -/
  | cts (i : Nat)
  /-- The last byte of chunk `i` is acknowledged. -/
  | acked (i : Nat)
  deriving DecidableEq, Repr

/-- One event at the sender of a connection of `count` chunks. An event that no run produces
changes nothing. -/
def Sender.step (c : Config) (count : Nat) (s : Sender) : Sender.Event → Sender × List Action
  | .data n => { s with ready := max s.ready (min n count) }.start c count
  | .cts i =>
      if s.started ≤ i ∧ i < count ∧ i ∉ s.granted then
        { s with granted := i :: s.granted }.start c count
      else (s, [])
  | .acked i =>
      if s.done ≤ i ∧ i < s.started ∧ i ∉ s.acked then
        let (n, rest) := drain (s.acked.length + 1) s.done (i :: s.acked)
        { s with done := n, acked := rest }.start c count
      else (s, [])

/-! ## What later stages see -/

/-- Message `m` is delivered for the stages that wait for it at its receiver. -/
def Receiver.has (c : Config) (sizes : List Nat) (r : Receiver) (m : Nat) : Prop :=
  first c sizes (m + 1) ≤ r.consumed

/-- Message `m` is complete for the stages that wait for it at its sender. -/
def Sender.has (c : Config) (sizes : List Nat) (s : Sender) (m : Nat) : Prop :=
  first c sizes (m + 1) ≤ s.done

/-! ## The same rule as lists of predecessors

Days starts a stage when all its predecessors are complete. The rules above say "all chunks
before `e`". By `through_enough` the last `slots` of them are enough, so every list is short. -/

/-- The last `slots` chunks before `e`. -/
def through (slots e : Nat) : List Nat := List.range' (e - slots) (e - (e - slots))

inductive Task
  /-- The CTS of chunk `i`: a flow of `cts_bytes` from receiver to sender. -/
  | cts (i : Nat)
  /-- Chunk `i`: a flow of its bytes from sender to receiver. -/
  | data (i : Nat)
  /-- The consumption of chunk `i`: a delay of `consume_ns` at the receiver. -/
  | copy (i : Nat)
  deriving DecidableEq, Repr

/-- What a task waits for. All lists are chunks of the same connection, except `messages`. -/
structure Needs where
  /-- What the collective's own entry waits for, at the receiver's host. -/
  enter : Bool := false
  /-- Messages of this connection: what each of them waits for by the collective's rules. -/
  messages : List Nat := []
  /-- CTS messages delivered to the sender. -/
  granted : List Nat := []
  /-- Chunks acknowledged to the sender. -/
  acked : List Nat := []
  /-- Chunks delivered to the receiver. -/
  delivered : List Nat := []
  /-- Chunks consumed. -/
  copied : List Nat := []
  deriving DecidableEq, Repr

/-- The predecessors that stand for "the chunks before `e` are consumed". -/
def consumedNeeds (c : Config) (e : Nat) : Needs :=
  if c.consumeNs = 0 then { delivered := through c.slots e }
  else { copied := through 1 e }

/-- What each task of a connection waits for. `sizes` are the bytes of its messages. -/
def needs (c : Config) (sizes : List Nat) : Task → Needs
  | .cts i => { consumedNeeds c (i + 1 - c.slots) with enter := decide (i < c.slots) }
  | .data i =>
      { messages := ((through c.slots (i + 1)).map (messageOf c sizes)).eraseDups
        granted := through c.slots (i + 1)
        acked := through c.slots (i + 1 - c.slots) }
  | .copy i => { delivered := [i], copied := through 1 i }

/-- A stage that waits for the delivery of message `m` waits for this instead. -/
def deliveryNeeds (c : Config) (sizes : List Nat) (m : Nat) : Needs :=
  consumedNeeds c (first c sizes (m + 1))

/-- A stage that waits for the acknowledgement of message `m` waits for this instead. -/
def completionNeeds (c : Config) (sizes : List Nat) (m : Nat) : Needs :=
  { acked := through c.slots (first c sizes (m + 1)) }

/-- The tasks of a connection. -/
def tasks (c : Config) (sizes : List Nat) : List Task :=
  let all := List.range (total c sizes)
  all.map .cts ++ all.map .data ++ (if c.consumeNs = 0 then [] else all.map .copy)

/-- Bytes of a task on the wire. -/
def Task.bytes (c : Config) (sizes : List Nat) : Task → Nat
  | .cts _ => c.ctsBytes
  | .data i => sizeOf c sizes i
  | .copy _ => 0

/-- The order of the tasks of one collective that start at one host at the same instant, as a
key that is compared from left to right. CTS messages come before data (`proxy.cc` lines 612 and
619: a rank's receive is served before its send). Then a pass of the proxy takes one chunk of
each connection (`net.cc` lines 1346–1380 and 1546–1641), and `connection` is the place in
`connections`. A delay sends nothing and comes last. For the first CTS messages of a ring this is
NCCL's order. For other ties, and for CTS before data across connections, it is chosen by us. -/
def Task.order (connection : Nat) : Task → List Nat
  | .cts i => [0, i, connection]
  | .data i => [1, i, connection]
  | .copy i => [2, i, connection]

/-! ## Admission -/

/-- The flows and delays that take the place of the messages of a collective. -/
def flowCount (c : Config) (crosses : Nat → Nat → Bool) (stages : List Stage) : Nat :=
  let (routed, inside) := stages.partition fun s => crosses s.pos.rank s.target
  inside.length +
    (if c.consumeNs = 0 then 2 else 3) * (routed.map fun s => chunkCount c s.bytes).sum

/-- The collective must have a message on the network; an NVLS all-reduce has none. Its flows
and delays must fit in Days' stage numbers. -/
def admits (c : Config) (crosses : Nat → Nat → Bool) (stages : List Stage) : Bool :=
  c.valid && stages.any (fun s => crosses s.pos.rank s.target) &&
    flowCount c crosses stages < 2 ^ 32

/-! ## Facts about the definitions -/

/-- Every chunk but the last is full, and the last one ends the message. -/
theorem chunk_full (c : Config) (b j : Nat) (hc : 1 ≤ c.chunkBytes)
    (h : j + 1 < chunkCount c b) : chunkSize c b j = c.chunkBytes := by
  have h1 : (j + 2) * c.chunkBytes ≤ b + c.chunkBytes - 1 :=
    (Nat.le_div_iff_mul_le hc).1 h
  have h2 : (j + 2) * c.chunkBytes = j * c.chunkBytes + 2 * c.chunkBytes := Nat.add_mul ..
  simp only [chunkSize]
  omega

theorem chunk_last (c : Config) (b : Nat) (hc : 1 ≤ c.chunkBytes) (hb : 1 ≤ b) :
    0 < chunkSize c b (chunkCount c b - 1) ∧
      (chunkCount c b - 1) * c.chunkBytes + chunkSize c b (chunkCount c b - 1) = b := by
  have hn : 1 ≤ chunkCount c b := (Nat.le_div_iff_mul_le hc).2 (by omega)
  obtain ⟨n, h⟩ : ∃ n, chunkCount c b = n + 1 := ⟨chunkCount c b - 1, by omega⟩
  have h1 : (n + 1) * c.chunkBytes ≤ b + c.chunkBytes - 1 :=
    (Nat.le_div_iff_mul_le hc).1 (by simp only [chunkCount] at h; omega)
  have h2 : b + c.chunkBytes - 1 < (n + 2) * c.chunkBytes :=
    (Nat.div_lt_iff_lt_mul hc).1 (by simp only [chunkCount] at h; omega)
  have e1 : (n + 1) * c.chunkBytes = n * c.chunkBytes + c.chunkBytes := Nat.succ_mul ..
  have e2 : (n + 2) * c.chunkBytes = n * c.chunkBytes + 2 * c.chunkBytes := Nat.add_mul ..
  simp only [h, Nat.add_sub_cancel, chunkSize]
  omega

theorem drain_bound {p : Nat} : ∀ (fuel n : Nat) (seen : List Nat), n ≤ p →
    (∀ x ∈ seen, x < p) → n ≤ (drain fuel n seen).1 ∧ (drain fuel n seen).1 ≤ p ∧
      ∀ x ∈ (drain fuel n seen).2, x < p
  | 0, _, _, hn, hs => ⟨Nat.le_refl _, hn, hs⟩
  | fuel + 1, n, seen, hn, hs => by
      unfold drain
      split
      · rename_i hm
        have ih := drain_bound (p := p) fuel (n + 1) (seen.erase n) (hs n hm)
          (fun x hx => hs x (List.mem_of_mem_erase hx))
        exact ⟨by omega, ih.2⟩
      · exact ⟨Nat.le_refl _, hn, hs⟩

/-- The receiver never promises more than its slots: `posted − consumed ≤ slots`. -/
structure Receiver.Valid (c : Config) (count : Nat) (r : Receiver) : Prop where
  order : r.consumed ≤ r.posted
  fits : r.posted ≤ count
  slots : r.posted ≤ r.consumed + c.slots
  arrived : ∀ i ∈ r.arrived, i < r.posted

theorem Receiver.init_valid (c : Config) (count : Nat) : Receiver.init.Valid c count :=
  ⟨Nat.le_refl _, Nat.zero_le _, Nat.zero_le _, by simp [Receiver.init]⟩

theorem Receiver.post_valid {c : Config} {count : Nat} {r : Receiver} (h : r.Valid c count) :
    (r.post c count).1.Valid c count := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  have hle : r.posted ≤ (r.post c count).1.posted := by
    simp only [Receiver.post]; split <;> omega
  refine ⟨Nat.le_trans h1 hle, ?_, ?_, fun i hi => Nat.lt_of_lt_of_le (h4 i hi) hle⟩ <;>
    (simp only [Receiver.post]; split <;> omega)

theorem Receiver.consume_valid {c : Config} {count : Nat} {r : Receiver}
    (h : r.Valid c count) : (r.consume c).1.Valid c count := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  simp only [Receiver.consume]
  split
  · have hd := drain_bound r.arrived.length r.consumed r.arrived h1 h4
    exact ⟨hd.2.1, h2, by simp only; omega, hd.2.2⟩
  · split <;> exact ⟨h1, h2, h3, h4⟩

theorem Receiver.settle_valid {c : Config} {count : Nat} {r : Receiver}
    (h : r.Valid c count) : (r.settle c count).1.Valid c count :=
  Receiver.post_valid (Receiver.consume_valid h)

theorem Receiver.step_valid {c : Config} {count : Nat} {r : Receiver} (h : r.Valid c count)
    (e : Receiver.Event) : (r.step c count e).1.Valid c count := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  cases e with
  | enter => exact Receiver.settle_valid ⟨h1, h2, h3, h4⟩
  | delivered i =>
    simp only [Receiver.step]
    split
    · rename_i hi
      refine Receiver.settle_valid ⟨h1, h2, h3, fun x hx => ?_⟩
      rcases List.mem_cons.1 hx with rfl | hx
      · exact hi.2.1
      · exact h4 x hx
    · exact ⟨h1, h2, h3, h4⟩
  | copied =>
    simp only [Receiver.step]
    split
    · rename_i hi
      exact Receiver.settle_valid ⟨h4 _ hi.2, h2, by simp only; omega,
        fun x hx => h4 x (List.mem_of_mem_erase hx)⟩
    · exact ⟨h1, h2, h3, h4⟩

/-- The sender keeps to its slots and to the data that is there. -/
structure Sender.Valid (c : Config) (count : Nat) (s : Sender) : Prop where
  order : s.done ≤ s.started
  data : s.started ≤ s.ready
  fits : s.ready ≤ count
  slots : s.started ≤ s.done + c.slots
  acked : ∀ i ∈ s.acked, i < s.started

theorem Sender.init_valid (c : Config) (count : Nat) : Sender.init.Valid c count :=
  ⟨Nat.le_refl _, Nat.le_refl _, Nat.zero_le _, Nat.zero_le _, by simp [Sender.init]⟩

theorem Sender.start_valid {c : Config} {count : Nat} : ∀ (fuel : Nat) {s : Sender},
    s.Valid c count → (s.start c fuel).1.Valid c count
  | 0, _, h => h
  | fuel + 1, s, h => by
      unfold Sender.start
      split
      · rename_i hc
        exact Sender.start_valid fuel ⟨Nat.le_succ_of_le h.order, hc.1, h.fits, hc.2.2,
          fun i hi => Nat.lt_succ_of_lt (h.acked i hi)⟩
      · exact h

theorem Sender.step_valid {c : Config} {count : Nat} {s : Sender} (h : s.Valid c count)
    (e : Sender.Event) : (s.step c count e).1.Valid c count := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  cases e with
  | data n =>
    exact Sender.start_valid _ ⟨h1, by simp only; omega, by simp only; omega, h4, h5⟩
  | cts i =>
    simp only [Sender.step]
    split
    · exact Sender.start_valid _ ⟨h1, h2, h3, h4, h5⟩
    · exact ⟨h1, h2, h3, h4, h5⟩
  | acked i =>
    simp only [Sender.step]
    split
    · rename_i hi
      have hd := drain_bound (p := s.started) (s.acked.length + 1) s.done (i :: s.acked) h1
        (fun x hx => by
          rcases List.mem_cons.1 hx with rfl | hx
          · exact hi.2.1
          · exact h5 x hx)
      exact Sender.start_valid _ ⟨hd.2.1, h2, h3, by simp only; omega, hd.2.2⟩
    · exact ⟨h1, h2, h3, h4, h5⟩

/-- A chunk starts only if its CTS has arrived. -/
theorem Sender.start_granted (c : Config) (i : Nat) : ∀ (fuel : Nat) (s : Sender),
    .send i ∈ (s.start c fuel).2 → i ∈ s.granted
  | 0, _, h => by simp [Sender.start] at h
  | fuel + 1, s, h => by
      unfold Sender.start at h
      split at h
      · rename_i hc
        rcases List.mem_cons.1 h with h | h
        · cases h; exact hc.2.1
        · exact List.mem_of_mem_erase (Sender.start_granted c i fuel _ h)
      · simp at h

/-- The last `slots` chunks stand for all chunks before `e`. `T i` is the instant at which a
condition on chunk `i` is met. The premise holds for every condition used in `needs`: chunk `i`
gets its CTS only after chunk `i − slots` was started and consumed, and starts only after chunk
`i − slots` was acknowledged. -/
theorem through_enough {slots : Nat} (hs : 1 ≤ slots) {T : Nat → Nat}
    (h : ∀ i j, j + slots ≤ i → T j ≤ T i) (e t : Nat) :
    (∀ j ∈ through slots e, T j ≤ t) ↔ ∀ j < e, T j ≤ t := by
  simp only [through, List.mem_range'_1]
  constructor
  · intro hw j hj
    by_cases hlow : e - slots ≤ j
    · exact hw j (by omega)
    · exact Nat.le_trans (h (e - 1) j (by omega)) (hw (e - 1) (by omega))
  · intro hall j hj
    exact hall j (by omega)

end RendezvousSpec
