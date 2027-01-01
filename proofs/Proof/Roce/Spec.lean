import LeanGuard.Days.Roce.Semantics
import LeanGuard.Days.Dcqcn.Semantics

/-!
# A reliable queue pair

IBTA, *InfiniBand Architecture*, vol. 1, release 1.2.1, §§9.7.1–2
(PSN and ACK/NAK), 9.7.4–5 (responder, including coalesced and
duplicate acknowledgements and PSN sequence errors) and 9.7.6
(requester, retries). See also IBTA, *RoCEv2*, Annex A17 §§A17.3–4
(packet format and applicability of the InfiniBand transport).
The vendor model is HPCC ns-3, alibaba-edu/High-Precision-Congestion-Control
at 9f4be2a9, simulation/src/point-to-point/model/rdma-hw.cc
(ReceiverCheckSeq and RecoverQueue) and rdma-queue-pair.cc:120–136
(GetWin and IsWinBound).

Days defines its profile in docs/content/docs/transport/roce.mdx,
“Step by step” and “Keys”, and the executable LeanGuard.Days.Roce semantics.
See days-gpu evidence/P15/qp-design.md §§1, 5 and 7, and evidence/P18/ackfix/qp-schema-amendment-8.md for ACK
clocking. When a pair sends its next packet is the matter of `LeanGuard.Days.Turn`, which has its own sources.

## Differences from the standard

* One unidirectional byte transfer per pair. PSNs are nonwrapping byte
  offsets. The cumulative frontier names the first missing byte. Replay
  uses the same byte range with a new payload identity and send time.
* No wire headers, IP/UDP processing, CRC, memory operations, queue-pair
  management, RNR or retry limit. The receiver discards gaps. ACK cadence,
  duplicate replies, NACK suppression and a fixed optional RTO are explicit.
  A lost tail can stall indefinitely with the timer disabled. After a
  timeout the timer starts again at once, also while the repeated packet
  waits for its turn; the standard says nothing about a retry that still waits.
* The triggering packet's CE is echoed on the reply. A pair sends no CNP.
  The sender uses either a fixed line rate or Mellanox-form DCQCN, and
  an optional configured byte window. The product in a variable window
  is exact.
* Time is integral in ns, with arrivals before timers and timers before frames. A frame is built with the rate as the
  last step of the sender has left it. Then the controller is brought up to the present, and the next turn counts with
  the new rate. The stop is inclusive.
-/

namespace RoceSpec

open LeanGuard.Days LeanGuard.Days.Roce

/-- Number of packets needed to cover a byte interval. -/
def packets (bytes mtu : Nat) : Nat := (bytes + mtu - 1) / mtu

/-- The time of a full packet at the largest rate of a flow. The last packet must have its time within the clock, even if the run
stops earlier. -/
def interval (mtu total start rate : Nat) : Option Nat :=
  let period := Turn.frameNs mtu rate
  if period ≤ maxU64 ∧ start + (packets total mtu - 1) * period ≤ maxU64 then some period else none

/-- A flow with a fixed rate. The controller refuses a rate below 3 bit/s. -/
def lineInterval (mtu total start rate : Nat) : Option Nat := if 3 ≤ rate then interval mtu total start rate else none

/-- Without congestion control the rate is invariant and the reaction
point is inert. The device representation uses dormant clock sentinels. -/
def inert (rate : Nat) : Dcqcn.Config :=
  ⟨rate, rate, rate, 0, 0, 0, maxU64, maxU64, maxU64, 0, false⟩

/-- A stage that waits for others has a token, but no tick and no clock origin until its release. -/
def opening (start : Nat) (gated : Bool) : SenderState :=
  if gated then { initialSender 0 with pacer := .resting } else initialSender start

/-- Exact interval [UNA,high). A rewind changes the retransmit cursor,
never this interval's upper endpoint. -/
def outstanding (s : SenderState) : Nat := s.bytesEmitted - s.sndUna

def aligned (mtu total pos : Nat) : Bool :=
  pos ≤ total && (pos = total || pos % mtu = 0)

/-- Imports need the *extent* of the emitted prefix. At the final byte,
the extent alone need not determine the recorded number of packets. -/
def prefixBytes (mtu total count : Nat) := min (count * mtu) total

def sequence (c : SenderConfig) (s : SenderState) : Bool :=
  s.sndUna ≤ s.nextPsn && s.nextPsn ≤ s.bytesEmitted && s.bytesEmitted ≤ c.totalBytes &&
  boundary c s.sndUna && boundary c s.nextPsn && boundary c s.bytesEmitted

def eligibleReceiver (c : SenderConfig) (s : SenderState) (rc : ReceiverConfig)
    (r : ReceiverState) : Bool :=
  rc.totalBytes = c.totalBytes && rc.ackEveryPackets > 0 && rc.ackSizeBytes > 0 &&
  (rc.duplicateAck || c.rtoNs = 0) && validReceiverState rc r &&
  boundary c r.expectedPsn && s.sndUna ≤ r.expectedPsn && r.expectedPsn ≤ s.bytesEmitted

/-- A timer token stays resident through every rest and rewind. -/
def token (owner flow size : Nat) (pacing marked : Bool) (scheduled actual : Nat) : Bool :=
  owner = flow && size = 0 && pacing && !marked && scheduled = actual

/-- A packet may *cross* a window. Only the start of the last required
packet must be reachable. The second group can face the minimum rate. -/
def enough (mtu demand : Nat) (w : Option Nat) : Bool :=
  w.all fun size => decide (demand ≤ packets size mtu)

def cadence (c : SenderConfig) (minimum every : Nat) : Bool :=
  let n := packets c.totalBytes c.mtuBytes
  let initial := window c c.initialRateBps
  let slow := window c (2 * ((minimum - 1) / 2))
  c.rtoNs ≠ 0 || every = 1 ||
    (enough c.mtuBytes (min every n) initial &&
      (!c.variableWindow || n ≤ every || enough c.mtuBytes (min every (n - every)) slow))

def dataAllowed (c : SenderConfig) (high psn bytes : Nat) : Bool :=
  aligned c.mtuBytes c.totalBytes psn && psn < high && bytes = packetSize c psn

def replyAllowed (c : SenderConfig) (frontier ack : Nat) : Bool :=
  aligned c.mtuBytes c.totalBytes ack && ack ≤ frontier

/-- The timer multiset for one owner and token is empty or a singleton
at the recorded deadline. A disabled timer stores the sentinel zero. -/
def timerInventory (rto outstandingBytes deadline count atDeadline : Nat) : Bool :=
  if rto > 0 ∧ outstandingBytes > 0 then count = 1 && atDeadline = 1
  else count = 0 && deadline = 0

/-- Cardinality of a finite inclusive progression. -/
def slots (start stop period : Nat) : Nat :=
  if period > 0 ∧ start ≤ stop then (stop - start) / period + 1 else 0

inductive Timer where
  | pace (time : Nat)
  | timeout (time : Nat)
  deriving Repr, DecidableEq

/-- Child allocation order, including coincident time stamps. -/
def children (tick deadline : Option Nat) : List Timer :=
  (tick.map Timer.pace).toList ++ (deadline.map Timer.timeout).toList

def liveTimeout (s : SenderState) (token payload now : Nat) : Bool :=
  token = payload && s.rtoDeadlineNs = some now

/-- The timer that a reply removes, and the one that it sets. A stale reply leaves the timer alone. -/
structure Replacement where
  remove : Option Nat
  install : Option Nat
  deriving Repr, DecidableEq

def replace (c : SenderConfig) (s : SenderState) (ack now : Nat) (nack : Bool) :
    Replacement :=
  if fresh s ack nack then
    ⟨s.rtoDeadlineNs, if c.rtoNs ≠ 0 ∧ ack < s.bytesEmitted then some (now + c.rtoNs) else none⟩
  else ⟨none, none⟩

/-- ACKs run at phase zero. A completed controller is frozen. Echoes
affect only an incomplete DCQCN pair, even on stale replies. -/
def control (c : SenderConfig) (s : SenderState) (config : Dcqcn.Config)
    (state : Dcqcn.State) (now ack : Nat) (echo : Bool) : Dcqcn.State × Dcqcn.Counts :=
  if c.congestionControl = .none ∨ c.totalBytes ≤ s.sndUna then (state, {})
  else if c.totalBytes ≤ ack then Dcqcn.settle config state now
  else if echo then Dcqcn.onFeedback config state now
  else Dcqcn.materialize config state now

structure Reply where
  nack : Bool
  ack : Nat
  ce : Bool
  echoedTime : Nat
  bytes : Nat
  deriving Repr, DecidableEq

/-- Reply metadata comes from the triggering packet, including for a
gap or duplicate. Neither a suppressed gap nor a silent duplicate
consumes a payload identity. -/
def reply (packet : DataArrival) (sent : Nat) (out : ReceiverResult) : Option Reply :=
  if out.action.sendsFeedback then
    some ⟨decide (out.action = .nack), out.state.expectedPsn, packet.ce, sent, packet.bytes⟩
  else none

end RoceSpec
