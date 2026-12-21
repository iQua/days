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

Days defines its profile in docs/content/docs/configuration/flows.mdx,
“RoCE queue pairs”, and the executable LeanGuard.Days.Roce semantics.
See days-gpu evidence/P15/qp-design.md §§1, 5 and 7, the QP record schema
(plans/briefs/p15/qp-schema.md), and evidence/P18/ackfix/qp-schema-amendment-8.md
and evidence/P18/f2park-impl/qp-schema-amendment-9.md for ACK clocking,
the pacing floor and the two cases that keep a closing tick armed.

## Differences from the standard

* One unidirectional byte transfer per pair. PSNs are nonwrapping byte
  offsets. The cumulative frontier names the first missing byte. Replay
  uses the same byte range with a new payload identity and send time.
* No wire headers, IP/UDP processing, CRC, memory operations, queue-pair
  management, RNR or retry limit. The receiver discards gaps. ACK cadence,
  duplicate replies, NACK suppression and a fixed optional RTO are explicit.
  A lost tail can stall indefinitely with the timer disabled.
* The triggering packet's CE is echoed on the reply. A pair sends no CNP.
  The sender uses either a fixed line rate or Mellanox-form DCQCN, and
  an optional configured byte window. The product in a variable window
  is exact. One tick funds at most one packet. Parking earns no credit.
* Time is integral in ns, with arrivals before timers. PFC or credit
  blocking precedes a window test. A window floor is distinct from a
  pending tick and from the PFC parked index. The stop is inclusive.
-/

namespace RoceSpec

open LeanGuard.Days LeanGuard.Days.Roce

/-- Number of packets needed to cover a byte interval. -/
def packets (bytes mtu : Nat) : Nat := (bytes + mtu - 1) / mtu

/-- Fresh fixed-rate pacing funds an MTU at line rate. Check the
nominal last emission even when the run's stop precedes that time. -/
def lineInterval (mtu total start rate : Nat) : Option Nat :=
  let period := noccPacingIntervalNs mtu rate
  if 3 ≤ rate ∧ period ≤ maxU64 ∧ start + (packets total mtu - 1) * period ≤ maxU64
  then some period else none

/-- Without congestion control the rate is invariant and the reaction
point is inert. The device representation uses dormant clock sentinels. -/
def inert (rate : Nat) : Dcqcn.Config :=
  ⟨rate, rate, rate, 0, 0, 0, maxU64, maxU64, maxU64, 0, false⟩

/-- A gated stage has a token but no tick or clock origin until release. -/
def opening (c : SenderConfig) (start : Nat) (gated : Bool) : SenderState :=
  if gated then { initialSender c 0 c.initialRateBps with
    status := .blocked, pacer := .parked, nextTickNs := none }
  else initialSender c start c.initialRateBps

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

/-- The parked floor is carried separately from the visible tick. -/
def parked (c : SenderConfig) (s : SenderState) : Bool :=
  c.windowBytes ≠ 0 && s.pacer = .parked && s.status = .blocked &&
  s.sndUna < s.nextPsn && s.nextPsn < c.totalBytes

def eligibleReceiver (c : SenderConfig) (s : SenderState) (rc : ReceiverConfig)
    (r : ReceiverState) : Bool :=
  rc.totalBytes = c.totalBytes && rc.ackEveryPackets > 0 && rc.ackSizeBytes > 0 &&
  (rc.duplicateAck || c.rtoNs = 0) && validReceiverState rc r &&
  boundary c r.expectedPsn && s.sndUna ≤ r.expectedPsn && r.expectedPsn ≤ s.bytesEmitted

/-- A timer token stays resident through every park and rewind. -/
def token (owner flow size : Nat) (pacing marked : Bool) (scheduled actual : Nat) : Bool :=
  owner = flow && size = 0 && pacing && !marked && scheduled = actual

/-- A live prediction is relevant only with data left. An already
armed tick can outlive the last ACK. A parked pair needs a reason
to be idle while work remains. -/
def schedule (c : SenderConfig) (s : SenderState) (rate departure atTime pending : Nat)
    (gated held linkBlocked : Bool) : Bool :=
  let grid := onGrid c s.gridAnchorNs departure
  let funded := s.creditQuanta + tickCredit c rate ≤ maxU128
  if s.pacer = .armed then
    atTime = 1 && grid && s.status ≠ .stopped &&
    (c.totalBytes ≤ s.nextPsn || c.totalBytes ≤ s.sndUna ||
      (funded && s.status = armedStatus c rate s))
  else
    pending = 0 && s.status ≠ .scheduled && (!held || grid) &&
    (s.status ≠ .blocked || c.totalBytes ≤ s.nextPsn || gated || held || linkBlocked)

/-- No ordinary-grid restart can spend a tick that a stopped pair
did not reserve. A future window floor can also become a stop. -/
def stopSafe (c : SenderConfig) (s : SenderState) (departure stop : Nat)
    (first : Option Nat) (held : Bool) : Bool :=
  (s.status ≠ .stopped || stop < departure) &&
  ((s.status ≠ .stopped && !held) || departure ≤ stop ||
    first.all fun t =>
      let next := restartTime c s.gridAnchorNs t
      decide (stop < next ∧ next ≤ maxU64))

/-- Space for all remaining credits, even with no debit. -/
def creditRoom (c : SenderConfig) (s : SenderState) (ticks : Nat) : Bool :=
  decide (s.creditQuanta + ticks * tickCredit c c.maximumRateBps ≤ maxU128)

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

/-- An unreleased stage can first earn credit on release. A waiting
window can restart immediately at or after its floor. Other restarts
must respect the first strictly later grid point. -/
def opportunities (c : SenderConfig) (s : SenderState) (departure stop : Nat)
    (first : Option Nat) (gated atFloor : Bool) : Nat :=
  let count := fun start => slots start stop c.pacingIntervalNs
  if s.pacer = .armed then count departure
  else if s.status = .blocked then
    match first with
    | none => 0
    | some t =>
      count (if gated || (atFloor && t ≥ departure) then t else restartTime c s.gridAnchorNs t)
  else 0

/-- Reserve one extra restart per grid slot, one per still
unacknowledged packet and one for an imported window park. -/
def extra (windowBytes total una mtu ticks : Nat) (held : Bool) : Nat :=
  if windowBytes = 0 ∨ ticks = 0 then 0
  else min maxU64 (ticks + packets (total - una) (max mtu 1) + held.toNat)

/-- Installation budget. A pre-existing deadline can fire before the
first local renewal. Without one the first slot pays for a new timer.
Every subsequent firing needs at least a full RTO. -/
def installations (first due : Option Nat) (stop rto ticks replies : Nat) : Nat :=
  match first with
  | none => 0
  | some t =>
    if rto = 0 ∨ (due = none ∧ ticks = 0) then 0
    else
      let earliest := match due with
        | none => t
        | some d => min d (min maxU64 (t + rto))
      ticks + replies + slots earliest stop rto

inductive Timer where
  | pace (time : Nat)
  | timeout (time : Nat)
  deriving Repr, DecidableEq

/-- Child allocation order, including coincident time stamps. -/
def children (tick deadline : Option Nat) : List Timer :=
  (tick.map Timer.pace).toList ++ (deadline.map Timer.timeout).toList

def liveTimeout (s : SenderState) (token payload now : Nat) : Bool :=
  token = payload && s.rtoDeadlineNs = some now

/-- A NACK at UNA requests replay, while an ACK at UNA is stale. -/
def fresh (una ack : Nat) (nack : Bool) : Bool :=
  una < ack || (nack && una = ack)

structure Replacement where
  remove : Option Nat
  install : Option Nat
  deriving Repr, DecidableEq

def replace (c : SenderConfig) (s : SenderState) (ack now : Nat) (nack : Bool) :
    Replacement :=
  if fresh s.sndUna ack nack then
    ⟨s.rtoDeadlineNs, if c.rtoNs ≠ 0 ∧ ack < s.bytesEmitted then some (now + c.rtoNs) else none⟩
  else ⟨none, none⟩

/-- The tick's independent floor. A pause has no window floor. A
closing send that parks with work left stores the next grid point. -/
def tickFloor (c : SenderConfig) (now : Nat) (paused blocked : Bool) (out : SenderResult) :
    Option Nat :=
  if paused then none
  else if blocked then some now
  else if out.state.pacer = .parked ∧ out.state.nextPsn < c.totalBytes then out.stopQuery
  else none

/-- Exactly one path may earn credit. The controller supplied its rate
at phase one. The first unsent byte is tested before credit is added. -/
def tick (c : SenderConfig) (s : SenderState) (rate now due stop : Nat)
    (paused : Bool) : SenderResult :=
  if paused then onPausedTick c rate s
  else if s.nextPsn < c.totalBytes ∧ windowBound c rate s then onWindowBlockedTick c rate s
  else onTick c rate rate now due (decide (now + c.pacingIntervalNs ≤ stop)) s

/-- ACKs run at phase zero. A completed controller is frozen. Echoes
affect only an incomplete DCQCN pair, even on stale replies. -/
def control (c : SenderConfig) (s : SenderState) (config : Dcqcn.Config)
    (state : Dcqcn.State) (now ack : Nat) (echo : Bool) : Dcqcn.State × Dcqcn.Counts :=
  if c.congestionControl = .none ∨ c.totalBytes ≤ s.sndUna then (state, {})
  else if c.totalBytes ≤ ack then Dcqcn.settle config state now
  else if echo then Dcqcn.onFeedback config state now
  else Dcqcn.materialize config state now

/-- Feedback and timeout use LeanGuard's onFeedback and onTimeout.
The queried stop comparison concerns precisely the newly requested
tick. A skipped restart has no stop constraint. -/
def consistentStop (stop : Nat) (within : Bool) (result : SenderResult) : Prop :=
  ∀ t, result.stopQuery = some t → (within = true ↔ t ≤ stop)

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
