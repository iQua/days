import Std

import LeanGuard.Shared.Check
import LeanGuard.Days.SplitMix

namespace LeanGuard.Days.Semantics

open LeanGuard.Shared

namespace Aqm

open LeanGuard.Days.SplitMix

def maxQueueBytes : Nat := 2 ^ 64 - 1

inductive Action
  | enqueue
  | mark
  | drop
  deriving DecidableEq, Repr

/-- The ECN ramp of one queue (`EcnRampPolicy`): tail drop past `capacityBytes`; for ECN-capable
data, no mark below `kminBytes`, a mark at or above `kmaxBytes`, and in between a mark with
probability `Pmax * (d - kmin) / (kmax - kmin)`, `Pmax = pmaxNumerator / pmaxDenominator`. -/
structure RampConfig where
  capacityBytes : Nat
  kminBytes : Nat
  kmaxBytes : Nat
  pmaxNumerator : Nat
  pmaxDenominator : Nat
  deriving DecidableEq, Repr

/-- `ecn_ramp_policy_check`: a positive capacity, `1 ≤ kmin ≤ kmax ≤ capacity`, `0 < Pmax ≤ 1` in
lowest terms, `Pmax = 1` on a step, and a span `pmaxDenominator * (kmax - kmin)` within a `u64`. -/
def RampConfig.wellFormed (config : RampConfig) : Bool :=
  config.capacityBytes > 0 &&
    1 ≤ config.kminBytes && config.kminBytes ≤ config.kmaxBytes &&
    config.kmaxBytes ≤ config.capacityBytes &&
    0 < config.pmaxNumerator && config.pmaxNumerator ≤ config.pmaxDenominator &&
    Nat.gcd config.pmaxNumerator config.pmaxDenominator = 1 &&
    (config.kminBytes ≠ config.kmaxBytes || config.pmaxNumerator = config.pmaxDenominator) &&
    config.pmaxDenominator * (config.kmaxBytes - config.kminBytes) ≤ maxU64

/-- `ECN_RAMP_DOMAIN`, `"ECN_RAMP"` in ASCII. -/
def rampDomain : Nat := 0x45434e5f52414d50

/-- `ecn_queue_key`: the draw's per-queue key. -/
def queueKey (seed node queue : Nat) : Nat :=
  mix (mix (mix (seed ^^^ rampDomain) ^^^ node) ^^^ queue)

/-- `ecn_draw`: the draw of one arrival (its payload id) at the queue with key `key`. -/
def draw (key payload : Nat) : Nat := mix (key ^^^ payload)

def queueByteSumRepresentable (queuedBytes packetSizeBytes : Nat) : Bool :=
  queuedBytes + packetSizeBytes ≤ maxQueueBytes

/-- `ecn_ramp_decision`, line for line: the post-admission byte depth `d` drops past the capacity;
a packet that is not ECN-capable data is admitted unmarked; below `kmin` no mark, at or above
`kmax` a mark; in between a mark iff `⌊u · span / 2^64⌋ < pmaxNumerator · (d − kmin)`. -/
def rampDecision
    (config : RampConfig) (isData : Bool) (queuedBytes packetSizeBytes u : Nat) : Action :=
  let depth := queuedBytes + packetSizeBytes
  if !queueByteSumRepresentable queuedBytes packetSizeBytes then
    .drop
  else if config.capacityBytes < depth then
    .drop
  else if !isData || depth < config.kminBytes then
    .enqueue
  else if config.kmaxBytes ≤ depth then
    .mark
  else
    let span := config.pmaxDenominator * (config.kmaxBytes - config.kminBytes)
    if (u * span) / modulus < config.pmaxNumerator * (depth - config.kminBytes) then
      .mark
    else
      .enqueue

end Aqm

namespace Rate

inductive Status
  | scheduled
  | blocked
  | finished
  | stopped
  deriving DecidableEq, Repr

structure State where
  rateNumeratorBitsPerSecond : Nat
  rateDenominator : Nat
  pacingIntervalNs : Nat
  packetSizeBytes : Nat
  totalBytes : Nat
  emittedBytes : Nat
  creditQuanta : Nat
  deriving DecidableEq, Repr

structure TickResult where
  state : State
  emittedBytes : Nat
  nextPacketBytes : Nat
  nextStatus : Status
  nextTimeNs : Option Nat
  deriving DecidableEq, Repr

def packetCost (state : State) (sizeBytes : Nat) : Nat :=
  sizeBytes * 8 * state.rateDenominator * 1_000_000_000

def tickCredit (state : State) : Nat :=
  state.rateNumeratorBitsPerSecond * state.pacingIntervalNs

def tick
    (state : State)
    (currentPacketBytes timeNs stopTimeNs : Nat) : TickResult :=
  let credit := state.creditQuanta + tickCredit state
  let emitted := if packetCost state currentPacketBytes ≤ credit then currentPacketBytes else 0
  let credit := if emitted = 0 then credit else credit - packetCost state emitted
  let emittedTotal := state.emittedBytes + emitted
  let state := { state with emittedBytes := emittedTotal, creditQuanta := credit }
  if state.totalBytes ≤ emittedTotal then
    { state
      emittedBytes := emitted
      nextPacketBytes := 0
      nextStatus := .finished
      nextTimeNs := none }
  else
    let nextBytes := min state.packetSizeBytes (state.totalBytes - emittedTotal)
    let nextTime := timeNs + state.pacingIntervalNs
    if stopTimeNs < nextTime then
      { state
        emittedBytes := emitted
        nextPacketBytes := nextBytes
        nextStatus := .stopped
        nextTimeNs := some nextTime }
    else
      let nextCredit := credit + tickCredit state
      { state
        emittedBytes := emitted
        nextPacketBytes := nextBytes
        nextStatus :=
          if packetCost state nextBytes ≤ nextCredit then .scheduled else .blocked
        nextTimeNs := some nextTime }

end Rate

namespace Pfc

structure ThresholdState where
  xonBytes : Nat
  xoffBytes : Nat
  asserted : Bool
  deriving DecidableEq, Repr

inductive Control
  | pause
  | resume
  deriving DecidableEq, Repr

def occupancyTransition (state : ThresholdState) (occupancyBytes : Nat) :
    ThresholdState × Option Control :=
  if !state.asserted && state.xoffBytes ≤ occupancyBytes then
    ({ state with asserted := true }, some .pause)
  else if state.asserted && occupancyBytes ≤ state.xonBytes then
    ({ state with asserted := false }, some .resume)
  else
    (state, none)

abbrev PauseMask := Std.HashMap Nat (List Nat)

def applyControl (mask : PauseMask) (priority controller : Nat) : Control → PauseMask
  | .pause =>
      let controllers := mask.getD priority []
      if controllers.contains controller then mask
      else mask.insert priority ((controller :: controllers).mergeSort)
  | .resume => mask.insert priority ((mask.getD priority []).erase controller)

def eligible (mask : PauseMask) (priority : Nat) : Bool :=
  (mask.getD priority []).isEmpty

end Pfc

structure Packet where
  id : Nat
  flow : Nat
  sizeBytes : Nat
  deriving DecidableEq, Repr

def packetClass (packet : Packet) (classCount : Nat) : Nat :=
  packet.flow % classCount

/-- First *eligible* packet per class, preserving physical FIFO order through a pause. -/
private def classHeads (count : Nat) (eligible : List Packet) : Array (Option Packet) :=
  eligible.foldr (fun p heads => heads.setIfInBounds (packetClass p count) (some p))
    (Array.replicate count none)

/-- Shreedhar–Varghese DRR. The first visit able to pay a head is determined
by its shortfall in quanta and the cursor. Across a wrap a paused class keeps
its credit and a class that can already pay its head gets no further grant.
The selected class loses any residual credit only on physical drain. -/
def Drr.schedule (line : Nat) (quanta deficits : List Nat) (cursor : Nat)
    (waiting eligible : List Packet) : Except String (Packet × Nat × List Nat × Nat) := do
  let n := quanta.length
  require line (cursor < n && deficits.length == n && quanta.all (· > 0)) "invalid DRR state"
  let heads := classHeads n eligible
  let quanta := quanta.toArray
  let credit := deficits.toArray
  let mut first : Option (Nat × Packet) := none
  for i in [:n] do
    let some p := heads[i]! | continue
    let grants := (p.sizeBytes - credit[i]! + quanta[i]! - 1) / quanta[i]!
    let wraps := max grants (if i < cursor then 1 else 0)
    let visit := wraps * n + i
    if first.all (fun (best, _) => visit < best) then first := some (visit, p)
  let some (visit, p) := first | throw s!"line {line}: DRR schedule with no eligible packet"
  let wraps := visit / n
  let selected := visit % n
  let mut after := credit
  for i in [:n] do
    let some head := heads[i]! | continue
    if credit[i]! < head.sizeBytes then
      let available := credit[i]! + wraps * quanta[i]!
      require line (available < 2^64) "DRR deficit overflow before service"
      after := after.set! i available
  let nonempty := waiting.any (fun q => q.id != p.id && packetClass q n == selected)
  after := after.set! selected (if nonempty then after[selected]! - p.sizeBytes else 0)
  return (p, selected, after.toList, visit - cursor)

/-- WRR visits classes cyclically, resetting the packet quota on leaving a
class. Even if every quota has been spent, one more cycle suffices. -/
def Wrr.schedule (line : Nat) (weights counts : List Nat) (cursor : Nat)
    (eligible : List Packet) : Except String (Packet × Nat × List Nat) := do
  let n := weights.length
  require line (cursor < n && counts.length == n && weights.all (· > 0)) "invalid WRR state"
  let heads := classHeads n eligible
  let weights := weights.toArray
  let mut sent := counts.toArray
  for offset in [:2*n] do
    let i := (cursor + offset) % n
    if let some p := heads[i]! then
      if sent[i]! < weights[i]! then
        return (p, i, (sent.set! i (sent[i]! + 1)).toList)
    sent := sent.set! i 0
  throw s!"line {line}: WRR schedule with no eligible packet"

/-!
Days AGO's exact Weighted Fair Queueing (P16 L2), after Demers, Keshav and Shenker. Virtual time
and finish tags are rationals normalized by the egress link's rate (bits rather than seconds), as
in the executor's `WfqSchedulerState`: a packet's service is `size_bytes * 8 / weight`, and virtual
time advances by `elapsed_ns * rate_bps / (10^9 * W)` over the active classes' weight sum `W`.
A packet's class is `flow % class_count`.
-/
namespace Wfq

/-- The scheduler state one transition reads and writes. -/
structure State where
  virtualTime : Rat
  lastUpdatedNs : Nat
  /-- Each class's last finish tag. -/
  finishTimes : List Rat
  /-- Each class's queued plus in-service packets. -/
  activePackets : List Nat
  deriving DecidableEq, Repr

def initial (classCount : Nat) : State :=
  { virtualTime := 0
    lastUpdatedNs := 0
    finishTimes := List.replicate classCount 0
    activePackets := List.replicate classCount 0 }

/-- Parekh–Gallager GPS clock. Integrate through fluid departures in finish
order. A class contributes its weight up to its last finish, independently
of which packets have physically departed. Stop when no fluid work remains. -/
def advance (rateBps : Nat) (weights : List Nat) (state : State) (timeNs : Nat) : Rat := Id.run do
  let active := (state.finishTimes.zip weights).filter (fun (f, _) => state.virtualTime < f)
  let mut total := active.foldl (fun sum (_, w) => sum + w) 0
  let mut work := (((timeNs - state.lastUpdatedNs) * rateBps : Nat) : Rat) / 1_000_000_000
  let mut v := state.virtualTime
  for (finish, weight) in active.mergeSort (fun a b => a.1 ≤ b.1) do
    let cost := (finish - v) * total
    if work ≤ cost then return v + work / total
    v := finish
    work := work - cost
    total := total - weight
  return v

/--
Admit a packet of `classId` at `timeNs`: an idle scheduler resets virtual time and every class's
finish tag to zero; otherwise virtual time advances. The packet starts at the later of virtual time
and its class's last finish tag. Returns the state after, the virtual start and the finish tag.
-/
def enqueue (lineNo rateBps : Nat) (weights : List Nat) (state : State)
    (classId sizeBytes timeNs : Nat) : Except String (State × Rat × Rat) := do
  require lineNo (state.lastUpdatedNs ≤ timeNs) "WFQ time went backwards"
  let weight := weights.getD classId 0
  require lineNo (weight > 0) s!"WFQ weight of class {classId} must be positive"
  let idle := state.activePackets.all (· = 0)
  let virtualTime := if idle then 0 else advance rateBps weights state timeNs
  let finishTimes := if idle then List.replicate weights.length 0 else state.finishTimes
  let previous := finishTimes.getD classId 0
  let start := if virtualTime < previous then previous else virtualTime
  let finish := start + ((sizeBytes * 8 : Nat) : Rat) / (weight : Rat)
  pure
    ({ virtualTime
       lastUpdatedNs := timeNs
       finishTimes := finishTimes.set classId finish
       activePackets :=
         state.activePackets.set classId (state.activePackets.getD classId 0 + 1) },
      start, finish)

/--
Complete the service of a packet of `classId` at `timeNs`: update the fluid clock and
decrement the physical count. An idle scheduler resets its virtual time
and that class's finish tag to zero.
-/
def complete (lineNo rateBps : Nat) (weights : List Nat) (state : State)
    (classId timeNs : Nat) : Except String State := do
  require lineNo (state.lastUpdatedNs ≤ timeNs) "WFQ time went backwards"
  let active := state.activePackets.getD classId 0
  require lineNo (active > 0) s!"WFQ class {classId} completes a packet it does not hold"
  let virtualTime := advance rateBps weights state timeNs
  let activePackets := state.activePackets.set classId (active - 1)
  if activePackets.all (· = 0) then
    pure
      { virtualTime := 0
        lastUpdatedNs := timeNs
        finishTimes := state.finishTimes.set classId 0
        activePackets }
  else
    pure { state with virtualTime, lastUpdatedNs := timeNs, activePackets }

/-- A waiting packet: its finish tag and its enqueue ordinal at the queue. -/
structure Waiting where
  payload : Nat
  finish : Rat
  order : Nat
  deriving Repr

/-- The served packet: the least finish tag, the earliest enqueue among equal tags. -/
def least : List Waiting → Option Waiting
  | [] => none
  | first :: rest =>
      some <| rest.foldl
        (fun best packet =>
          if packet.finish < best.finish ||
              (packet.finish = best.finish && packet.order < best.order) then
            packet
          else
            best)
        first

end Wfq

end LeanGuard.Days.Semantics
