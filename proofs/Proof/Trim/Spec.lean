import Proof.Queue.MarkAtDeparture
import Proof.Selective.Spec
import Proof.Spray.Spec

/-!
# Packet trimming (R31)

A switch that has no room for a data packet cuts it down to its headers and sends these on in a class of their own. The
receiver answers with a NACK that names the packet, and the sender sends this packet again. So a loss costs about one round
trip and not a timeout.

## Normative source

Ultra Ethernet Consortium, *Ultra Ethernet Specification*, version 1.1 (October 12, 2026). Page numbers are the printed ones.

* **When a switch trims.** §4.1, p. 591: "Packet trimming MUST only be performed on valid IP packets that fail buffer
  admission checks"; "Only packets belonging to the TRIMMABLE category SHALL be trimmed"; "When an incoming packet with a DSCP
  that is DSCP_TRIMMABLE fails buffer admission, the switch MUST trim the incoming packet."
* **The new size.** §4.1, p. 591: "The trimmed packet size MUST NOT be larger than the original packet size." A packet that is
  already smaller: "the switch MAY treat the packet as trimmed (without updating its length but updating its DSCP [...]), or
  it MAY drop the packet." Table 4-1, p. 595: the smallest IP payloads.
* **What becomes of a trimmed packet.** §4.1, p. 592: it "MUST be treated as a new incoming packet for DSCP_TRIMMED", "it obeys
  buffer admission rules for the queue associated with DSCP_TRIMMED codepoint on the appropriate egress port", and if this
  fails, "typically the packet will be dropped"; pseudocode `OnRX(pkt)` and `trim(pkt)`, pp. 592–593. §3.6.4.4, p. 443: it
  "cannot be trimmed again". §4.1, p. 593: it "SHOULD follow the same path".
* **Classes.** §4.1.4.1, p. 596: `DSCP_TRIMMABLE` maps to `TC_low` and `DSCP_CONTROL` to `TC_high`; "Switches MUST place trimmed
  packets into a different traffic class than untrimmed data packets". Tables 3-86 and 3-87, pp. 446–448: the kinds of packets
  and the mapping to two or to three classes. §3.6.4.7, p. 445: each class has its own buffer. §3.6.4.7.2, p. 447: priority.
* **Marks.** §4.1.1, p. 594: "A switch SHOULD NOT perform ECN marking on trimmed packets"; they "carry the ECN bits of the
  original data packet". §3.6.17, p. 515: "ECN SHOULD be disabled for queue_med and queue_high."
* **The last hop.** §4.1.4.1, p. 596: `DSCP_TRIMMED_LAST_HOP` "SHOULD be set on packets that are trimmed at the last hop switch
  [...] and are destined to directly connected hosts". §3.6.4.4, p. 444: a switch treats it as `DSCP_TRIMMED`.
* **The receiver.** §3.5.8.2, step 2, p. 313: a NACK, and "Drop the received trimmed packet". Table 3-66, p. 368: "Trimmed packet
  is received", MUST; "outside Expected_PSN window", MUST NOT. §3.5.12.7, p. 367: the NACK repeats the `retx` flag and the
  entropy value. §3.5.11.8.5, p. 351: the `m` flag if and only if the packet has a mark. §3.5.15.1 and Table 3-71, p. 377: the
  headers "are not used for any purpose beyond generating a NACK". §3.6.12.4, p. 476: `OnRX(pkt)`.
* **The code of the NACK.** Table 3-68, p. 371: `UET_TRIMMED` = 0x01, `UET_TRIMMED_LASTHOP` = 0x02, action "Retransmit".
* **The sender.** Table 3-70, p. 376: "accept NACK and process associated PSN as lost". §3.5.12.7, pp. 370 and 373: what a NACK
  does to the timer and to the count of retries; a trimmed packet "may be retransmitted immediately (within the constraints of
  the window/credit [...])"; "If an ACK arrives for a packet before it is retransmitted, retransmission is not done." §3.5.15.3,
  p. 378: the timer starts again without a longer time.
* **The choice of paths.** §3.6.12.3, p. 473, `OnNACK`: the entropy value of a trimmed packet is reported as congested; at the
  last hop only with a mark. §3.6.4.4, p. 444: a trim at the last hop is no input to the choice of paths. §3.6.10.5, p. 470: no
  action for a packet that was acknowledged before. §3.6.16.4, p. 511: what the sender does with a congested value.
* **Networks without loss.** §3.6.4.5, p. 444: "PFC SHOULD NOT be used anywhere in a best-effort network"; §3.6.4.6, p. 445: the
  same for link credits.

*Multipath Reliable Connection* 1.0 (Open Compute Project, March 21, 2026) agrees, except on retries, and fills one gap: Table 7-8,
p. 45, puts trimmed packets and control packets into one class, "High". Table 7-3, p. 33: each such NACK counts as a retry, unlike
here (13). §7.5.3, pp. 41–42: the NACK. §9.3.1, p. 62: TRIMMED, "not TRIMMED_LASTHOP", moves the entropy value to `SKIP`.

What a repair is, when it leaves, and how a NACK, an ACK and the timeout change a sender, is R25
(`LeanGuard.Days.RoceSelective`). The admission of data and the ramp of marks is `QueueSpec`. The feedback mode of spraying is
`SpraySpec`. This file uses them unchanged.

## Differences from the source

1. **Two classes and not three.** Trimmed packets share the class `high` with control packets. The source recommends three classes
   and allows two (Table 3-87). MRC 1.0 and the simulator of the consortium use two. To protect control packets, they have a
   limit of their own, which is not lower than the one of trimmed packets (§4.1.4.2, p. 597, "SHOULD have a lower drop threshold").
2. **The whole packet must fit.** The pseudocode compares the size of the queue before the packet, `size < drop_threshold`. Here the
   packet is kept if the size with the packet is at most the limit, as every other queue of Days does with its limit. A limit is
   then never exceeded. For packets of `b` bytes, a threshold `T` of the pseudocode is the limit `T + b - 1` here.
3. **The threshold of data is the limit that the queue has already**: `capacity` in packets, or `ecn_capacity_bytes` with the ramp of
   marks. With trimming it counts data only. There is no second threshold. It is static. The source also asks for dynamic
   thresholds (SHOULD).
4. **The packet in service does not count** in any limit, as everywhere in Days. The source does not say what `size` contains.
5. **A packet that is not larger than a trimmed packet** is treated as trimmed and keeps its length: the first of the two MAY.
   The receiver sends a NACK for it too. The source lets a receiver accept such a packet if its checksum is intact (§3.5.15.1,
   "can be accepted"). Days has no checksum.
6. **Strict priority** of `high` over data, without preemption. The source leaves the scheduler open (p. 447) and allows weights
   (p. 515). So headers alone can fill a link: with more senders at the rate of this link than the time of a data packet divided
   by the time of a trimmed one. At 100 Gb/s with 4,096 and 64 bytes this is 328 / 6, so 55 senders are too many. Then no data
   leaves, all new data is trimmed, and this lasts as long as the senders do not slow down. Pairs at a fixed rate do not. DCQCN
   would not either, and is refused (15).
7. **Sizes are those of whole frames.** `sizeBytes` contains Ethernet and IP. `MIN_TRIM_SIZE` is an IP payload: at least 20 bytes, so
   with IPv4 (20) and Ethernet (18) 58 bytes, and an Ethernet frame has at least 64. Hence the smallest value and the default, 64.
8. **Kinds and not code points.** Packets carry a kind, not a DSCP number. No checksum, IP length or time to live is computed.
9. **No code point for retransmitted packets.** `DSCP_TRIMMABLE_RTX` with a higher threshold is optional (p. 447).
10. **Only data of pairs with selective recovery is trimmed.** The source also trims ordered delivery (Table 3-71, "ROD Request"),
    where the NACK starts Go-back-N. Here such data is `DSCP_NO_TRIM`. ACKs, NACKs and CNPs are never trimmed: the source has
    trimmable ACKs only for the data of reads, which Days does not have.
11. **A NACK is never held back** for its rate (the informative text on p. 368 allows it) and takes the usual route of
    feedback, not the path of its entropy value. It carries this value as a field, as the ACKs of Days do.
12. **No NACK outside the reorder window**, as Table 3-66 demands. Step 2 on p. 313 sends the NACK of a trimmed packet before
    any look at its number, and step 4d on p. 314 asks for `UET_PSN_OOR_WINDOW` there. The source contradicts itself, and R25
    follows the table too. P. 377 allows this for a trimmed packet that cannot be validated: the rules for NACKs "MUST be
    used or the packet may be dropped".
13. **The number of retries and the timer are those of R25.** `retry_limit` counts timeouts only: Days behaves like UE with the
    optional `Max_NACK_Retx_Cnt` at its largest value, "infinite retry". So a packet that is trimmed every time never makes the
    pair give up, and trimming needs no high `retry_limit`. MRC counts each such NACK as a retry (Table 7-3). Every NACK that
    queues a repair starts the one timer of the pair again, also when it names another packet than the first, with its present
    value ("without exponential increase", p. 378): only a timeout doubles it.
14. **No waiting time before a repair** (`NACK_Retx_Time` = 0), which the source allows for a trimmed packet.
15. **A pair with selective recovery and DCQCN is refused.** No source says what DCQCN does at a trim: UE pairs trimming with its own
    controllers, MRC with NSCC. DCQCN reads only marks, so a trim without a mark would not slow it down, repairs do not wait for
    the window, and the headers would fill the link of an incast for good (6). So pairs with trimming have a fixed rate, until
    there is a controller that reads the reason of the NACK (NSCC). Data with Go-back-N is never trimmed (10), so such pairs may
    use DCQCN beside them.
16. **Marks are set when a packet joins the queue**, as in `QueueSpec`. The source wants them when it leaves (p. 68; p. 441, SHOULD).
    That is an option of the switch, `Proof/Queue/MarkAtDeparture.lean`, which says what it does with trimming.
17. **Only switches trim and only they have the class `high`.** At a host, RoCE ACKs, NACKs and CNPs already go before all others
    (`CardSpec`). ACKs of TCP do not.
18. Not taken over: trimming back to the sender, one common queue ("cut payload"), several instances with own classes, tunnels,
    encryption, congestion tags (CSIG), counters of unexpected trims, and the receiver-controlled controller.

## Units and ranges

Sizes and limits are bytes, times nanoseconds, natural numbers. Limits are at most `2^64 - 1`. Trimming makes no random choice and
has no tag of its own for the seed. The variate `u` belongs to the ramp of marks.
-/

namespace TrimSpec

open SelectiveSpec (totalPackets mem)

/-! ## Configuration -/

/-- The smallest Ethernet frame. It holds Ethernet (18), IPv4 (20), and the entropy and request headers (20, Table 4-1). -/
def minSizeBytes : Nat := 64

/-- The table `[switch.trim]`. It holds for every egress queue of every switch. -/
structure Config where
  /-- The size of a trimmed packet (`PKT_TRIM_SIZE`), at least 64. Default 64. -/
  sizeBytes : Nat
  /-- `queue_trimmed.drop_threshold`: with a trimmed packet, the class `high` holds at most this. No default. -/
  trimmedCapacityBytes : Nat
  /-- With a control packet, the class `high` holds at most this. Default: `trimmedCapacityBytes` (§3.6.17 recommends the same
  value for both). -/
  controlCapacityBytes : Nat
  deriving DecidableEq, Repr

/-- What the rest of the scenario must tell for the checks. -/
structure Scenario where
  /-- `link.mode` is `Pfc` or `Credit`. -/
  lossless : Bool
  /-- The discipline of the switches is `WFQ`. -/
  weightedFair : Bool
  /-- Some RoCE pair with selective recovery has the controller DCQCN, which is the default of RoCE pairs. -/
  dcqcn : Bool
  /-- The limit of the data queues. With one ramp for each rate, the smallest capacity. -/
  data : QueueSpec.Policy
  /-- The packet sizes of the RoCE pairs with selective recovery. -/
  trimmableMtus : List Nat
  /-- The largest data packet of all flows. -/
  largestData : Nat
  /-- The largest packet without data of all flows: ACK, NACK, CNP. -/
  largestControl : Nat

inductive Refusal
  /-- Queues that never lose a packet never trim. The source rules PFC and credits out. -/
  | losslessLinks
  /-- The clock of WFQ assumes the whole link. The class `high` takes a part of it. -/
  | weightedFairQueue
  /-- No sender could use a trimmed packet. -/
  | noSelectivePair
  /-- DCQCN does not see a trim (difference 15). -/
  | dcqcnPair
  /-- The headers do not fit. -/
  | sizeTooSmall
  /-- Trimming would not make the packets of some pair smaller. -/
  | sizeNotSmaller
  /-- `capacity = 0` has no limit, so nothing is ever trimmed. -/
  | unlimitedData
  /-- Some data packet would not fit even into an empty queue. -/
  | dataNeverFits
  /-- No trimmed packet would ever fit. -/
  | trimmedNeverFits
  /-- The limit of control packets is below the one of trimmed packets, or below the largest control packet. -/
  | controlTooSmall
  /-- A limit is above `2^64 - 1`. -/
  | tooLarge
  deriving DecidableEq, Repr

/-- The checks, in this order. -/
def refusal (s : Scenario) (c : Config) : Option Refusal :=
  if s.lossless then some .losslessLinks
  else if s.weightedFair then some .weightedFairQueue
  else if s.trimmableMtus.isEmpty then some .noSelectivePair
  else if s.dcqcn then some .dcqcnPair
  else if c.sizeBytes < minSizeBytes then some .sizeTooSmall
  else if s.trimmableMtus.any (· ≤ c.sizeBytes) then some .sizeNotSmaller
  else if (match s.data with | .tailDrop capacity => capacity == 0 | .ramp _ => false) then some .unlimitedData
  else if (match s.data with | .tailDrop _ => false | .ramp r => r.capacity < s.largestData) then some .dataNeverFits
  else if c.trimmedCapacityBytes < c.sizeBytes then some .trimmedNeverFits
  else if c.controlCapacityBytes < max c.trimmedCapacityBytes s.largestControl then some .controlTooSmall
  else if QueueSpec.maxWord < c.controlCapacityBytes then some .tooLarge
  else none

/-! ## The switch -/

/-- The kinds of packets, in the place of the DSCP code points. -/
inductive Kind
  /-- `DSCP_TRIMMABLE` if `trimmable`: data of a RoCE pair with selective recovery, new or sent again. Otherwise
  `DSCP_NO_TRIM`: all other data. -/
  | data (trimmable : Bool)
  /-- `DSCP_TRIMMED`, or `DSCP_TRIMMED_LASTHOP` if `lastHop`. -/
  | trimmed (lastHop : Bool)
  /-- `DSCP_CONTROL`: every packet without data (ACK, NACK, CNP, other feedback). -/
  | control
  deriving DecidableEq, Repr

/-- A packet at a switch. The flow, the sequence number, the `retx` flag and the choice of the path never change on the way, so
they are not here. -/
structure Packet where
  payload : Nat
  /-- The bytes on the wire. -/
  bytes : Nat
  kind : Kind
  /-- The mark. -/
  ce : Bool
  deriving DecidableEq, Repr

/-- A data packet as `QueueSpec` sees it. All data can be marked. -/
def Packet.asData (x : Packet) : QueueSpec.Packet := ⟨x.payload, x.bytes, true, x.ce⟩

/-- `trim(pkt)`, pp. 592–593: a new code point and a smaller size. The mark stays. -/
def trim (c : Config) (lastHop : Bool) (x : Packet) : Packet :=
  { x with bytes := min x.bytes c.sizeBytes, kind := .trimmed lastHop }

/-- One egress queue. Both classes are in the order of arrival. `data` is `queue_trimmable` (`TC_low`), `high` is
`queue_trimmed` and the queue of control packets (`TC_high`). -/
structure Port where
  data : List Packet
  high : List Packet
  busy : Option Packet
  /-- The packets that this port trimmed and kept. -/
  trimmed : Nat
  /-- The packets that this port dropped, also after trimming them. -/
  dropped : Nat
  /-- The packets that left. -/
  departed : Nat
  deriving DecidableEq, Repr

/-- An empty, idle port. -/
def Port.empty : Port := ⟨[], [], none, 0, 0, 0⟩

/-- The bytes that wait in a class. -/
def bytesOf (q : List Packet) : Nat := (q.map Packet.bytes).sum

/-- The one result of an arrival. -/
inductive Outcome
  /-- Kept as it came. -/
  | queued
  /-- Kept, with a new mark. -/
  | marked
  /-- Trimmed here and kept. -/
  | trimmed
  /-- Gone. -/
  | dropped
  deriving DecidableEq, Repr

/-- The limit of the class `high` for a trimmed or a control packet. -/
def Config.highLimit (c : Config) : Kind → Nat
  | .control => c.controlCapacityBytes
  | _ => c.trimmedCapacityBytes

/-- `if queue_trimmed.size < queue_trimmed.drop_threshold: enqueue else: drop` (difference 2). -/
def toHigh (c : Config) (p : Port) (x : Packet) (kept : Outcome) : Port × Outcome :=
  if bytesOf p.high + x.bytes ≤ c.highLimit x.kind then ({ p with high := p.high ++ [x] }, kept)
  else ({ p with dropped := p.dropped + 1 }, .dropped)

/-- **`OnRX(pkt)`, p. 592.** One arrival. `lastHop`: the link of this port ends at a host. `u`: the variate of the ramp of marks. A
trimmed packet and a control packet go to `high`: never trimmed (again), never marked. Data meets the usual decision of the queue,
which counts data only. If this says "drop", a trimmable packet is trimmed and goes to `high`. `none` is the error of `QueueSpec` for a
count without a successor. `m`: where the switch marks. With `.departure` nothing is marked here, but by `leave` after `serve`. -/
def arrive (c : Config) (policy : QueueSpec.Policy) (lastHop : Bool) (u : Nat) (p : Port) (x : Packet)
    (m : QueueSpec.MarkPoint := .arrival) : Option (Port × Outcome) :=
  match x.kind with
  | .trimmed _ | .control => some (toHigh c p x .queued)
  | .data trimmable =>
    (policy.decide p.data.length (bytesOf p.data) { x.asData with capable := m = .arrival } u).map fun
      | .enqueue => ({ p with data := p.data ++ [x] }, .queued)
      | .mark => ({ p with data := p.data ++ [{ x with ce := true }] }, .marked)
      | .drop =>
        if trimmable then
          let (p', outcome) := toHigh c p (trim c lastHop x) .trimmed
          (if outcome = .trimmed then { p' with trimmed := p'.trimmed + 1 } else p', outcome)
        else ({ p with dropped := p.dropped + 1 }, .dropped)

/-- First come, first served: the discipline `FIFO` for the data. -/
def fifo (q : List Packet) : Option Nat := if q.isEmpty then none else some 0

/-- **The next packet** of an idle port: the oldest one of `high`. Only if `high` is empty, the discipline of the port chooses a data
packet (its place), and only then its state changes. A port asks for it as in `QueueSpec`: when a packet joins an idle port, and
at the end of a packet if another one waits. A busy port is an error (`none`): a packet that has begun always ends. -/
def serve (discipline : List Packet → Option Nat) (p : Port) : Option (Port × Option Packet) :=
  match p.busy, p.high with
  | some _, _ => none
  | none, x :: rest => some ({ p with high := rest, busy := some x }, some x)
  | none, [] =>
    match (discipline p.data).bind fun i => (p.data[i]?).map (i, ·) with
    | none => some (p, none)
    | some (i, x) => some ({ p with data := p.data.eraseIdx i, busy := some x }, some x)

/-- The end of the packet in service. Its time on the wire is `QueueSpec.serviceTimes` with its present bytes. -/
def complete (p : Port) : Option Port :=
  p.busy.map fun _ => { p with busy := none, departed := p.departed + 1 }

/-! ## The receiver -/

/-- `pds.nack_code` of Table 3-68. -/
inductive Reason
  | trimmed
  | trimmedLastHop
  deriving DecidableEq, Repr

def Reason.code : Reason → Nat
  | .trimmed => 0x01
  | .trimmedLastHop => 0x02

/-- What the receiver reads in a trimmed packet. `choice` is its entropy value or path under spraying. -/
structure TrimmedArrival where
  psn : Nat
  ce : Bool
  retransmission : Bool
  lastHop : Bool
  choice : Option Nat
  deriving DecidableEq, Repr

/-- The NACK: the one of R25 with three more fields. Its size on the wire is the size of an ACK (`ack_size_bytes`). It is a control
packet. -/
structure Nack where
  target : SelectiveSpec.SelectiveNack
  reason : Reason
  /-- The packet had the `retx` flag (p. 367, MUST). -/
  retransmission : Bool
  /-- The entropy value of the packet (p. 367, MUST). -/
  choice : Option Nat
  deriving DecidableEq, Repr

structure ReceiverResult where
  state : SelectiveSpec.ReceiverState
  /-- The bytes that a stage of a collective may count. -/
  frontierAdvance : Nat
  reply : Option Nack
  deriving DecidableEq, Repr

/-- **A trimmed packet at its receiver.** It is not delivered, also not in the counts of a run. No state changes, no ACK. Inside the
window the answer is one NACK at once, also for a packet that is there already: the headers serve no other purpose, and the sender
ignores a NACK for what is acknowledged. The window is the one of `onData` in R25. `none`: no packet of the flow begins at `psn`. -/
def onTrimmed (mtu total reorderPackets : Nat) (r : SelectiveSpec.ReceiverState) (x : TrimmedArrival) :
    Option ReceiverResult :=
  if mtu = 0 || total ≤ x.psn || x.psn % mtu ≠ 0 then none
  else
    let ord := x.psn / mtu
    let outside := r.expectedOrd + reorderPackets ≤ ord || ord + reorderPackets < r.expectedOrd
    some
      { state := r
        frontierAdvance := 0
        reply :=
          if outside then none
          else some
            { target := { targetOrd := ord, targetPsn := x.psn, ceEcho := x.ce }
              reason := if x.lastHop then .trimmedLastHop else .trimmed
              retransmission := x.retransmission
              choice := x.choice } }

/-! ## The sender

At the arrival of a NACK, in the order of `OnNACK` (p. 473): the choice of paths learns (`penalized`, `onPathFeedback`), then the
controller of the rate reads the NACK (none yet, difference 15), then the packet is queued for its repair (`onNack`). The repair
leaves later, at its turn, and chooses its path like every packet, so it already avoids the congested one. -/

/-- The packet is on its way: sent, and not acknowledged. For all others, "CMS takes no further action" (p. 470). -/
def outstanding (s : SelectiveSpec.SelectiveSenderState) (ord : Nat) : Bool :=
  s.unaOrd ≤ ord && ord < s.highOrd && !mem ord s.acked

/-- `process_ev` in `OnNACK`, p. 473: a trim before the last hop reports its entropy value as congested, with or without a mark. A trim
at the last hop reports it only with a mark. -/
def penalized (s : SelectiveSpec.SelectiveSenderState) (n : Nack) : Option Nat :=
  if outstanding s n.target.targetOrd && (n.reason == .trimmed || n.target.ceEcho) then n.choice else none

/-- The feedback mode of spraying (`SpraySpec`): the value is blocked for `holdNs`, as after a marked ACK. The other modes keep
no state. `none` is the error of `onMarkedFeedback`. -/
def onPathFeedback (entropyCount holdNs nowNs : Nat) (s : SelectiveSpec.SelectiveSenderState) (n : Nack)
    (st : SpraySpec.FeedbackState) : Option SpraySpec.FeedbackState :=
  match penalized s n with
  | none => some st
  | some ev => SpraySpec.onMarkedFeedback entropyCount holdNs nowNs ev st

/-- The repair: the targeted NACK of R25, for both reasons alike. `rateBps` is the rate of the pair, with a controller the
one after it has read the NACK. -/
def onNack (c : SelectiveSpec.Config) (rateBps nowNs stopNs : Nat) (n : Nack) (s : SelectiveSpec.SelectiveSenderState) :
    Option (SelectiveSpec.SelectiveSenderState × SelectiveSpec.TimerChange) :=
  SelectiveSpec.onNack c rateBps nowNs stopNs n.target s

/-! ## Facts -/

/-- A trimmed packet is not larger than before, and not larger than `sizeBytes`. -/
theorem trim_bytes (c : Config) (l : Bool) (x : Packet) :
    (trim c l x).bytes ≤ x.bytes ∧ (trim c l x).bytes ≤ c.sizeBytes :=
  ⟨Nat.min_le_left _ _, Nat.min_le_right _ _⟩

/-- A trimmed packet keeps its mark. -/
theorem trim_ce (c : Config) (l : Bool) (x : Packet) : (trim c l x).ce = x.ce := rfl

/-- A trimmed packet at a later switch is either kept as it came or dropped. -/
theorem trimmed_once (c : Config) (policy : QueueSpec.Policy) (last l : Bool) (u : Nat) (p : Port) (x : Packet) (m : QueueSpec.MarkPoint)
    (h : x.kind = .trimmed l) :
    arrive c policy last u p x m = some ({ p with high := p.high ++ [x] }, .queued) ∨
      arrive c policy last u p x m = some ({ p with dropped := p.dropped + 1 }, .dropped) := by
  simp only [arrive, h, toHigh]
  split <;> simp

private theorem toHigh_bound (c : Config) (p : Port) (x : Packet) (k : Outcome)
    (h : c.trimmedCapacityBytes ≤ c.controlCapacityBytes) (hp : bytesOf p.high ≤ c.controlCapacityBytes) :
    bytesOf (toHigh c p x k).1.high ≤ c.controlCapacityBytes := by
  unfold toHigh
  split
  · next fits =>
    have limit : c.highLimit x.kind ≤ c.controlCapacityBytes := by
      cases x.kind <;> simp [Config.highLimit, h]
    simp only [bytesOf, List.map_append, List.sum_append, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at fits ⊢
    omega
  · exact hp

/-- The class `high` never holds more than its limit. -/
theorem high_bound (c : Config) (policy : QueueSpec.Policy) (last : Bool) (u : Nat) (p p' : Port) (x : Packet) (o : Outcome)
    (m : QueueSpec.MarkPoint) (h : c.trimmedCapacityBytes ≤ c.controlCapacityBytes) (hp : bytesOf p.high ≤ c.controlCapacityBytes)
    (step : arrive c policy last u p x m = some (p', o)) : bytesOf p'.high ≤ c.controlCapacityBytes := by
  unfold arrive at step
  split at step
  · have := toHigh_bound c p x .queued h hp
    simp_all
  · have := toHigh_bound c p x .queued h hp
    simp_all
  · next trimmable _ =>
    simp only [Option.map_eq_some_iff] at step
    obtain ⟨a, _, e⟩ := step
    have bound := toHigh_bound c p (trim c last x) .trimmed h hp
    cases a with
    | enqueue => simp only [Prod.mk.injEq] at e; rw [← e.1]; exact hp
    | mark => simp only [Prod.mk.injEq] at e; rw [← e.1]; exact hp
    | drop =>
      cases trimmable with
      | false => simp at e; rw [← e.1]; exact hp
      | true =>
        simp only [ite_true, Prod.mk.injEq] at e
        rw [← e.1]
        split <;> exact bound

/-- A trimmed packet changes nothing at the receiver and gives a stage no bytes. -/
theorem receiver_unchanged (mtu total w : Nat) (r : SelectiveSpec.ReceiverState) (x : TrimmedArrival) (out : ReceiverResult)
    (h : onTrimmed mtu total w r x = some out) : out.state = r ∧ out.frontierAdvance = 0 := by
  unfold onTrimmed at h
  split at h
  · simp at h
  · simp only [Option.some.injEq] at h
    subst h
    exact ⟨rfl, rfl⟩

end TrimSpec
