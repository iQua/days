import LeanGuard.Days.CollectiveEventLog
import LeanGuard.Days.RoceEventLog

namespace LeanGuard.Days.RoceStages

/-!
In trace mode, `--collective` joins a run's collective progress log with its RoCE sender
and receiver logs.

`RoceEventLog` checks each stage's queue pair using the same sender, receiver and DCQCN
rules as any other pair. The joint check connects each pair to its stage and successors.

* **Release.** The pair's first sender row must be a pacing tick, even if its data class is
  paused. Its `time_ns` and grid anchor `first_pacing_time_ns` must both equal the release
  time. The sender's chunk size, packet size and pacing interval must match the stage.
  The release status must equal the tick's `before_status`. The collective log alone can
  only narrow this to `Scheduled` or `Blocked`. The sender log ties it to the pacing rate.
  A DCQCN controller starts unarmed and has no separate timer to anchor at release.
* **No early start.** A logged RoCE stage that is never released has no sender rows.
* **Completion.** A local completion caused by a RoCE queue pair (including an ungated root)
  shares its event key with that pair's sender row
  at the successor's node, which is an ACK (never a NACK, timeout or tick) that takes `snd_una`
  from below the pair's total to it, and whose acknowledgment is the row's `ack_number`.
* **Inbound progress.** Each credit is the frontier change of the receiver at the same dispatch.

The checker indexes the relevant sender and receiver rows by hash key and scans the
collective log twice, so the check is linear in the logs' lengths.
-/

open LeanGuard.Days
open LeanGuard.Days.RoceEventLog (SenderRow ReceiverRow requireAt)

/-- A queue pair: `(node_id, flow_id)`. -/
abbrev Pair := Nat × Nat

/-- A row of one queue pair at one event key: `(time, phase, origin node, origin sequence,
node_id, flow_id)`. -/
abbrev KeyedPair := Nat × Nat × Nat × Nat × Nat × Nat

def keyedPair (key : DaysExecutor.EventKey) (node flow : Nat) : KeyedPair :=
  (key.timeNs, key.phase, key.originNode, key.originSeq, node, flow)

/-- The generator status a collective row records, as the RoCE sender log writes it. -/
def senderStatus : Collective.Status → Roce.Status
  | .blocked => .blocked
  | .scheduled => .scheduled
  | .finished => .finished
  | .stopped => .stopped

def checkStages (stop horizonNs : Option Nat) (collective : List CollectiveEventLog.Row)
    (sender : List SenderRow) (receiver : List ReceiverRow) : Except String Unit := do
  -- A run without collective progress writes just the companion header.
  if collective.isEmpty then return
  -- Keep just the events named by a successor.
  let mut wanted : Std.HashSet KeyedPair := ∅
  let mut released : Std.HashSet Pair := ∅
  for row in collective do
    requireAt "collective" row.srcLine
      (stop = some row.stopTimeNs && row.key.timeNs ≤ row.stopTimeNs) "inconsistent stop time"
    if let some horizon := horizonNs then
      requireAt "collective" row.srcLine (row.key.timeNs < horizon)
        s!"event at or after horizon_ns={horizon}"
    if row.causeKind = .roce then
      wanted := wanted.insert (keyedPair row.key row.nodeId row.causeFlowId)
    if row.stageKind = .roce && row.activated then
      released := released.insert (row.nodeId, row.flowId)
  let mut firstSender : Std.HashMap Pair SenderRow := ∅
  let mut senderFlows : Std.HashSet Nat := ∅
  let mut atKey : Std.HashMap KeyedPair SenderRow := ∅
  let mut deliveries : Std.HashMap KeyedPair ReceiverRow := ∅
  for row in sender do
    if !firstSender.contains (row.nodeId, row.flowId) then
      firstSender := firstSender.insert (row.nodeId, row.flowId) row
    senderFlows := senderFlows.insert row.flowId
    let keyed := keyedPair row.key row.nodeId row.flowId
    if wanted.contains keyed then
      atKey := atKey.insert keyed row
  for row in receiver do
    let keyed := keyedPair row.key row.nodeId row.flowId
    if wanted.contains keyed then deliveries := deliveries.insert keyed row
  for row in collective do
    let at_ := requireAt "collective" row.srcLine
    let pair := (row.nodeId, row.flowId)
    at_ (senderFlows.contains row.causeFlowId == (row.causeKind = .roce))
      "RoCE predecessor missing or given another transport"
    let key := keyedPair row.key row.nodeId row.causeFlowId
    if row.causeKind = .roce && row.cause = .inboundArrival then
      let some rx := deliveries.get? key
        | throw s!"collective: line {row.srcLine}: missing RoCE data arrival"
      at_ (rx.packet.psn = row.segmentSequence && rx.packet.bytes = row.segmentBytes &&
        rx.config.totalBytes = row.causeTotalBytes &&
        rx.after.expectedPsn - rx.before.expectedPsn = row.arrivalBytes)
        "RoCE inbound segment or frontier mismatch"
    if row.causeKind = .roce && row.cause = .localCompletion then
      match atKey.get? key with
      | none =>
          throw s!"collective: line {row.srcLine}: RoCE local completion without a sender row of its predecessor queue pair at its event key (node_id={row.nodeId}, flow_id={row.causeFlowId})"
      | some ack =>
          at_
            (ack.kind = .ack && ack.config.totalBytes = row.causeTotalBytes &&
              ack.before.sndUna < ack.config.totalBytes &&
              ack.after.sndUna = ack.config.totalBytes &&
              ack.inputAcknowledgment = some row.ackNumber)
            s!"RoCE local completion is not the ACK that completes its predecessor queue pair (node_id={row.nodeId}, flow_id={row.causeFlowId}, sender line {ack.srcLine})"
    if row.stageKind = .roce then
      if row.activated then
        match firstSender.get? pair with
        | none =>
            throw s!"collective: line {row.srcLine}: RoCE stage released without a pacing tick of its queue pair (node_id={row.nodeId}, flow_id={row.flowId})"
        | some first =>
            at_ (first.config.totalBytes = row.chunkBytes && first.config.mtuBytes = row.packetSizeBytes &&
              first.config.pacingIntervalNs = row.intervalNs) "RoCE stage sender configuration mismatch"
            at_
              (first.kind = .tick && first.key.timeNs = row.key.timeNs &&
                first.before.gridAnchorNs = row.key.timeNs)
              s!"RoCE stage queue pair's first pacing tick is not at its release instant, on a grid anchored there (node_id={row.nodeId}, flow_id={row.flowId})"
            at_ (first.before.status = senderStatus row.afterStatus)
              s!"RoCE stage release status is not its queue pair's armed status at its first tick (node_id={row.nodeId}, flow_id={row.flowId})"
      else if !released.contains pair then
        at_ (!firstSender.contains pair)
          s!"unreleased RoCE stage has queue-pair rows (node_id={row.nodeId}, flow_id={row.flowId})"

end LeanGuard.Days.RoceStages
