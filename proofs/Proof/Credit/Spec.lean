import Proof.Pfc.Host
import Proof.Pfc.Scope

/-!
# Hop-by-hop credit flow control

NVIDIA, "How NVIDIA NVLink 6 Delivers Multi-Layer Resiliency for AI Factories",
[Ensuring lossless delivery at the Link Layers, Fig. 2](https://developer.nvidia.com/blog/how-nvidia-nvlink-6-delivers-multi-layer-resiliency-for-ai-factories/),
requires space at the next hop before injection. For the buffer accounting see
Dally and Towles, *Principles and Practices of Interconnection Networks*
(2004), §13.3.1, Fig. 13.12, and Enright Jerger,
[Flow Control, slides 38–39](https://www.eecg.utoronto.ca/~enright/ece1749h11/interconnects-flowcontrol-2011-3up.pdf#page=13).
The sender spends a credit for space it reserves. The receiver frees the space
on dequeue. The sender can reuse it when the credit returns. For the channel
dependency criterion see Dally and Seitz (1987), §II, Theorem 1, as in
`Proof.Pfc.Scope`.

Days fixes the abstraction in days-gpu `plans/briefs/directions/reports/fabrics.md`
§4 option (b) and D4, and `plans/briefs/fabrics/reports/b.md` §1, "Scalar
transitions" (rule Y), "Lowering" and "Validation". For a parked sender we
use the pacing grid and transport specifications cited in `Proof.Pfc.Host`.

## Differences from the standard

* Days models whole packets, a configured credit quantum and pool depth.
  Neither is an estimate of proprietary parameters. It omits flits, replay,
  physical errors and virtual channels. The same-server NVLink delay of
  `Proof.Nvlink.Spec` has no packet hops or credits.
* One directed input link shares one grant across **all** its downstream
  egress queues. Each packet reserves a whole number of units, including
  its last, possibly short unit. In-service packets have left their input
  queue and already hold space on the next controlled hop.
* Each downstream queue batches its own returns to a fixed threshold,
  flushing any remainder when that input drains. The reverse control lane
  carries a 64-byte message with its own delay and no credit charge.
* A ready token only requests a fresh nonpreemptive selection. A shortage
  never lets a smaller packet bypass the winner. A credit return can also
  restart several RoCE pairs. Each tests the same new balance.
* Credit and pause control are exclusive. Days restricts lowering to a
  forest or up/down routes and checks the dependency graph at admission.
  This is a single-hop safety specification. Event delivery, progress and
  induction across an execution require separate arguments.
-/

namespace CreditSpec

open LeanGuard.Days LeanGuard.Days.Semantics

structure Grant where
  units : Nat
  quantum : Nat
  deriving DecidableEq, Repr

def Grant.valid (g : Grant) (threshold : Nat) : Prop :=
  0 < g.units ∧ 0 < g.quantum ∧ 0 < threshold ∧ threshold ≤ g.units

/-- Charge each packet separately. The grant has a positive quantum. -/
def cost (quantum bytes : Nat) : Nat := DaysExecutor.ceilDiv bytes quantum

def reserved (quantum : Nat) (packets : List Nat) : Nat :=
  (packets.map (cost quantum)).sum * quantum

def fits (quantum free bytes : Nat) : Prop := bytes ≤ free * quantum

/-- One return tracker. Occupied units belong to waiting packets only. -/
structure Pool where
  held : Nat
  owed : Nat
  deriving DecidableEq, Repr

def Pool.valid (p : Pool) (quantum threshold : Nat) (waiting : List Nat) : Prop :=
  p.held = (waiting.map (cost quantum)).sum ∧ p.owed < threshold ∧ (p.held = 0 → p.owed = 0)

def Pool.accept (p : Pool) (units : Nat) : Pool := ⟨p.held + units, p.owed⟩

/-- On a drain or a full batch the message carries the entire debt.
The released units must belong to a packet in this pool. -/
def Pool.release (p : Pool) (threshold units : Nat) : Pool × Option Nat :=
  let left := p.held - units
  let amount := p.owed + units
  if 0 < left ∧ amount < threshold then (⟨left, amount⟩, none)
  else (⟨left, 0⟩, some amount)

/-- All owners of a directed link at one cut. Forward traffic includes
the reservation from service start until reception, counted exactly once.
A TxComplete contributes nothing. -/
structure Ledger where
  free : Nat
  forward : Nat
  waiting : Nat
  batched : Nat
  returning : Nat
  deriving DecidableEq, Repr

def inventory (quantum free : Nat) (data : List Nat) (pools : List Pool)
    (returns : List Nat) : Ledger :=
  ⟨free, (data.map (cost quantum)).sum, (pools.map Pool.held).sum,
    (pools.map Pool.owed).sum, returns.sum⟩

def Ledger.total (s : Ledger) : Nat :=
  s.free + s.forward + s.waiting + s.batched + s.returning

def Ledger.conserved (s : Ledger) (g : Grant) : Prop := s.total = g.units

def initial (g : Grant) : Ledger := ⟨g.units, 0, 0, 0, 0⟩

/-- Local event deltas. `rest` lets a proof focus on one of several
return trackers without granting a separate pool of credits to each. -/
def Ledger.withPool (rest : Ledger) (p : Pool) : Ledger :=
  { rest with waiting := rest.waiting + p.held, batched := rest.batched + p.owed }

def Ledger.send (s : Ledger) (units : Nat) : Ledger :=
  { s with free := s.free - units, forward := s.forward + units }

def Ledger.arrive (s : Ledger) (units : Nat) : Ledger :=
  { s with forward := s.forward - units, waiting := s.waiting + units }

def Ledger.issue (s : Ledger) (amount : Option Nat) : Ledger :=
  { s with returning := s.returning + amount.getD 0 }

def Ledger.receive (s : Ledger) (amount : Nat) : Ledger :=
  { s with free := s.free + amount, returning := s.returning - amount }

/-- The same gate applies to hosts and switches. A return cannot mint
credit or replenish another link. -/
def refund (g : Grant) (link controlled free amount : Nat) : Option Nat :=
  if controlled = link ∧ 0 < amount ∧ free + amount ≤ g.units then some (free + amount)
  else none

/-- The discipline chooses a physical
position before testing the grant. `none` as the balance means an open
output (e.g. a final hop to a host). -/
structure Balance where
  quantum : Nat
  free : Nat
  deriving DecidableEq, Repr

def charge (b : Balance) (bytes : Nat) : Option Balance :=
  if bytes ≤ b.free * b.quantum then some { b with free := b.free - cost b.quantum bytes }
  else none

def eligible (b : Balance) (winner : Option (Nat × Nat)) : Option Nat :=
  winner.bind fun (id, bytes) => if bytes ≤ b.free * b.quantum then some id else none

def claim (busy pending : Bool) (candidate : Option Nat) : Option Nat :=
  if busy || pending then none else candidate

/-- A token is spent even on a shortage. While busy, service must first
complete. Only a grant commits the scheduler's trial and removes a packet. -/
structure Port (σ : Type) where
  line : List Nat
  serving : Option Nat
  pending : Bool
  balance : Option Balance
  scheduler : σ

def Port.start {σ : Type} (p : Port σ) (winner : Option (Nat × Nat × σ)) : Option (Port σ) :=
  let idle := { p with pending := false }
  if p.serving.isSome then none else
  match winner with
  | none => some idle
  | some (pos, bytes, next) => do
    let id ← p.line[pos]?
    let sent := { idle with line := p.line.eraseIdx pos, serving := some id, scheduler := next }
    match p.balance with
    | none => some sent
    | some b =>
      match charge b bytes with
      | none => some idle
      | some after => some { sent with balance := some after }

/-- A release creates a control descriptor at the current sequence.
Publish it before the local completion and the forward arrival. -/
def frameBytes : Nat := 64

structure Return where
  id : Nat
  flow : Nat
  link : Nat
  amount : Nat
  target : Nat
  time : Nat
  deriving DecidableEq, Repr

def message (source nodes seq flow link amount target now delay : Nat) : Return :=
  ⟨seq * nodes + source, flow, link, amount, target, now + delay⟩

/-- The next payload of a pair may be shorter than an MTU. No sender
spends a link credit at restart. The input list is in generator order. -/
def wakes (b : Balance) (q : PfcControl.Host.Pair) : Bool :=
  decide (Roce.packetSize q.config q.before.nextPsn ≤ b.free * b.quantum)

def restarts (b : Balance) (now stop : Nat) (parked : List PfcControl.Host.Pair) :
    List PfcControl.Host.Effect :=
  (parked.filter (wakes b)).map fun q => q.resume now stop

def member (active windowPark : Bool) (b : Balance) (config : Roce.SenderConfig)
    (s : Roce.SenderState) : Bool :=
  active && !windowPark && s.pacer == .parked &&
    decide (s.nextPsn < config.totalBytes ∧ s.sndUna < config.totalBytes ∧
      b.free * b.quantum < Roce.packetSize config s.nextPsn)

/-! ## Admission and lowering -/

/-- A queue must cover the sum of the full grants of its input links.
An absent packet limit is encoded by zero. The byte depth still has
to be representable even with no packet limit (decision 1055). -/
def capacity (bytes : Bool) (limit : Nat) (inputs : List Grant) : Prop :=
  if bytes then (inputs.map fun g => g.units * g.quantum).sum ≤ limit
  else (limit = 0 ∨ (inputs.map Grant.units).sum ≤ limit) ∧
    (inputs.map fun g => g.units * g.quantum).sum ≤ 2 ^ 64 - 1

/-- Return traffic is out of band. A checkpoint needs exactly one
arrival for each control packet and a declared lane for that triple. -/
def validFrame (bytes amount arrivals : Nat) (lane : Bool) : Prop :=
  bytes = frameBytes ∧ 0 < amount ∧ arrivals = 1 ∧ lane = true

/-- At most one new control message per remaining crossing, plus an
imported batch. Include both data and feedback. -/
def returnBound (crossings : List Nat) (owed : Nat) : Nat :=
  crossings.sum + if owed = 0 then 0 else 1

def extraHostEvents (transmissions : Nat) (importedReturns : List Nat) : Nat :=
  transmissions + importedReturns.sum

def covers (g : Grant) (maxFrame : Nat) : Prop := fits g.quantum g.units maxFrame

/-- Each controlled input and downstream queue must agree on the
monitor for each consecutive pair, including used feedback paths. -/
def monitored (hasGrant hasMonitors hasPair : Bool) : Prop :=
  (hasGrant || hasMonitors) = true → hasPair = true

/-- A downlink with credit trackers but no grant of its own can
signal readiness with any waiting label. On a controlled output only
the actual discipline winner can signal readiness. -/
def next (balance : Option Balance) (head : Option Nat) (winner : Option (Nat × Nat)) :
    Option Nat :=
  match balance with
  | none => head
  | some b => eligible b winner

def monitors (route : List Nat) (source : Nat → Nat) (isSwitch : Nat → Bool) :
    List (Nat × Nat) :=
  (route.zip route.tail).filterMap fun (first, second) =>
    let downstream := source second
    if isSwitch downstream then some (first, downstream) else none

/-- A lane goes from the downstream queue to the upstream owner on
a physical reverse link, with the delay of a whole return frame. -/
structure Lane where
  source : Nat
  target : Nat
  fromPlace : Nat
  toPlace : Nat
  remoteArrival : Bool
  delay : Nat

def Lane.valid (lane : Lane) (owner upstream here there reverseDelay : Nat) : Prop :=
  lane.source = owner ∧ lane.target = upstream ∧ lane.remoteArrival = true ∧
    lane.fromPlace = here ∧ lane.toPlace = there ∧ lane.delay = reverseDelay

/-- With more than one node, a custom undirected graph must be a forest.
The built-in fabrics with a tier function are fat trees and rails. -/
def topology (nodes edges components : Nat) (tiered custom : Bool) : Prop :=
  nodes ≤ 1 ∨ tiered = true ∨ (custom = true ∧ edges + components = nodes)

def fatTier (edge aggregation switch : Nat) : Nat :=
  if switch < edge then 0 else if switch < edge + aggregation then 1 else 2

/-- A switch-only path is strictly increasing up to a peak, then
strictly decreasing. A custom forest path may visit no switch twice. -/
def upDown (tiers : List Nat) : Prop :=
  ∃ up down, tiers = up ++ down ∧ up.Pairwise (· < ·) ∧ down.Pairwise (· > ·) ∧
    (∀ a ∈ up.getLast?, ∀ b ∈ down.head?, b < a)

def simple (switches : List Nat) : Prop := switches.Nodup

/-- All directed links are single resources, irrespective of priority.
Both declared routes count even when the source has stopped. -/
def dependency (forward reverse : List Nat) : PfcControl.Scope.Path :=
  ⟨forward, 0, reverse, 0, []⟩

def acyclic (links : List Nat) (paths : List PfcControl.Scope.Path) : Prop :=
  PfcControl.Scope.Ranked (links.map fun l => (l, 0)) (PfcControl.Scope.relation paths)

end CreditSpec
