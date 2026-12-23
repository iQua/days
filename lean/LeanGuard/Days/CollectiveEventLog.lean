import DaysExecutor.Event
import LeanGuard.Days.Collective.Tree
import LeanGuard.Days.Collective.Hierarchy
import LeanGuard.Days.Collective.Broadcast
import LeanGuard.Days.Collective.Nvls
import LeanGuard.Days.Collective.SeededMatrix
import LeanGuard.Shared.Check
import LeanGuard.Shared.Csv

namespace LeanGuard.Days.CollectiveEventLog

open LeanGuard.Shared
open LeanGuard.Days

def parseAlgorithm : String → Except String Collective.Algorithm
  | "allgather" => pure .allGather
  | "ring_allreduce" => pure .ringAllReduce
  | "reduce_scatter" => pure .reduceScatter
  | "all_to_all" => pure .allToAll
  | "send_recv" => pure .sendRecv
  | "tree_allreduce" => pure .treeAllReduce
  | "recursive_allreduce" => pure .recursiveAllReduce
  | "recursive_reduce_scatter" => pure .recursiveReduceScatter
  | "recursive_allgather" => pure .recursiveAllGather
  | "hierarchical_allreduce" => pure .hierarchicalAllReduce
  | "broadcast" => pure .broadcast
  | "nvls_allreduce" => pure .nvlsAllReduce
  | other => throw s!"invalid collective algorithm: '{other}'"

def parsePhase : String → Except String Collective.Phase
  | "reduce_scatter" => pure .reduceScatter
  | "allgather" => pure .allGather
  | "all_to_all" => pure .allToAll
  | "send_recv" => pure .sendRecv
  | "reduce" => pure .reduce
  | "broadcast" => pure .broadcast
  | other => throw s!"invalid collective phase: '{other}'"

def parseChunkPolicy : String → Except String Collective.ChunkPolicy
  | "equal_remainder_last" => pure .equalRemainderLast
  | "uniform_floor" => pure .uniformFloor
  | "seeded" => pure .seeded
  | other => throw s!"invalid chunk policy: '{other}'"

def parseChannelPolicy : String → Except String Collective.ChannelPolicy
  | "ring_next" => pure .ringNext
  | "channels" => pure .channels
  | "all_pairs" => pure .allPairs
  | "pair" => pure .pair
  | "tree" => pure .tree
  | "recursive" => pure .recursive
  | "hierarchy" => pure .hierarchy
  | "broadcast" => pure .broadcast
  | "nvls" => pure .nvls
  | other => throw s!"invalid channel policy: '{other}'"

def parseCarrier : String → Except String Collective.Carrier
  | "tcp" => pure .tcp
  | "roce" => pure .roce
  | "notify" => pure .notify
  | "compute" => pure .compute
  | other => throw s!"invalid cause kind: '{other}'"

def parseCause : String → Except String Collective.Cause
  | "local_completion" => pure .localCompletion
  | "inbound_arrival" => pure .inboundArrival
  | other => throw s!"invalid collective activation cause: '{other}'"

def parseStatus : String → Except String Collective.Status
  | "blocked" => pure .blocked
  | "scheduled" => pure .scheduled
  | "finished" => pure .finished
  | "stopped" => pure .stopped
  | other => throw s!"invalid post-activation status: '{other}'"

def parseStageKind : String → Except String Collective.StageKind
  | "tcp" => pure .tcp
  | "compute" => pure .compute
  | "roce" => pure .roce
  | "notify" => pure .notify
  | other => throw s!"invalid stage kind: '{other}'"

def parseBit (value : String) : Except String Bool :=
  match value with
  | "0" => pure false
  | "1" => pure true
  | other => throw s!"invalid bit: '{other}'"

def parseBounded (kind : String) (maximum : Nat) (value : String) : Except String Nat := do
  let parsed ← parseNat value
  if parsed ≤ maximum then
    pure parsed
  else
    throw s!"value exceeds {kind}: '{value}'"

def parseU16 (value : String) : Except String Nat :=
  parseBounded "u16" Collective.maxU16 value

def parseU32 (value : String) : Except String Nat :=
  parseBounded "u32" Collective.maxU32 value

def parseU64 (value : String) : Except String Nat :=
  parseBounded "u64" Collective.maxU64 value

/-- A seeded all-to-all's matrix parameters,
`seed;matrix;group;transpose;experts;topk;tokens;bytes_per_copy;skew`; empty for none. -/
def parseSeededMatrix (value : String) : Except String (Option Collective.SeededMatrix.Params) := do
  if value.isEmpty then return none
  match value.splitOn ";" with
  | [seed, matrix, group, transpose, experts, topk, tokens, bytesPerCopy, skew] =>
      pure (some
        { seed := ← parseU64 seed
          matrix := ← parseU64 matrix
          group := ← parseU64 group
          transpose := ← parseBit transpose
          experts := ← parseU64 experts
          topk := ← parseU64 topk
          tokens := ← parseU64 tokens
          bytesPerCopy := ← parseU64 bytesPerCopy
          skew := ← match skew with
            | "zipf1" => pure .zipf1
            | "uniform" => pure .uniform
            | other => throw s!"invalid seeded matrix skew: '{other}'" })
  | _ => throw s!"invalid seeded matrix parameters: '{value}'"

/-- A `;`-separated list of flow ids; empty for none. -/
def parseFlowList (value : String) : Except String (List Nat) :=
  if value.isEmpty then pure [] else (value.splitOn ";").mapM parseU64

structure Row where
  key : DaysExecutor.EventKey
  ordinal : Nat
  nodeId : Nat
  flowId : Nat
  cause : Collective.Cause
  causeFlowId : Nat
  arrivalBytes : Nat
  /-- Collective identity for a transport stage; compute-group identity for a compute stage. -/
  collectiveId : Nat
  algorithm : Option Collective.Algorithm
  groupSize : Nat
  declaredTotalBytes : Nat
  rank : Nat
  collectivePhase : Option Collective.Phase
  step : Nat
  chunkOffsetBytes : Nat
  chunkBytes : Nat
  packetSizeBytes : Nat
  intervalNs : Nat
  stopTimeNs : Nat
  /-- The inbound requirement: the summed totals of the inbound predecessors, zero without any. -/
  inboundPredecessorBytes : Nat
  beforeLocalComplete : Bool
  beforeInboundComplete : Bool
  beforeInboundBytes : Nat
  activated : Bool
  afterLocalComplete : Bool
  afterInboundComplete : Bool
  afterInboundBytes : Nat
  afterPacketsEmitted : Nat
  afterBytesEmitted : Nat
  afterStatus : Collective.Status
  afterNextTimeNs : Nat
  stageKind : Collective.StageKind
  durationNs : Nat
  /-- Inbound rows: the arriving TCP segment or RoCE packet
  `[segmentSequence, segmentSequence + segmentBytes)` (a RoCE PSN is a byte offset). -/
  segmentSequence : Nat
  segmentBytes : Nat
  /-- Local rows caused by a transport stage: the completing ACK's cumulative acknowledgment. -/
  ackNumber : Nat
  /-- Send time of the acknowledged segment, arm time of a local timer, or release
  time of a delivered stage notify. -/
  causeOriginNs : Nat
  /-- Unloaded round trip for a segment and its ACK, compute duration or notify lead
  for a local timer, or full notify delay for an inbound delivery. -/
  causeDelayNs : Nat
  /-- Ring channel or tree stripe of the stage (zero otherwise). The following policies belong to the
  collective and are absent for compute stages. -/
  channel : Nat
  chunkPolicy : Option Collective.ChunkPolicy
  channelPolicy : Option Collective.ChannelPolicy
  /-- Every local and inbound predecessor, strictly ascending; a join names several. -/
  localPredecessors : List Nat
  inboundPredecessors : List Nat
  /-- The local predecessors the stage waits for, and how many had completed before and after. -/
  localRequired : Nat
  beforeLocalCompleted : Nat
  afterLocalCompleted : Nat
  /-- The cause flow's byte total: a transport stage's chunk, zero for a compute stage. -/
  causeTotalBytes : Nat
  /-- The stages of the row's collective or compute group in the image (a seeded all-to-all has
  no stage for a pair of zero bytes). -/
  groupStages : Nat
  /-- A seeded all-to-all's matrix parameters (`seeded_matrix`), from which every pair's bytes are
  re-derived; `none` on every other row. -/
  seededMatrix : Option Collective.SeededMatrix.Params
  /-- The carrier of the cause flow (`cause_kind`) can be TCP, a RoCE queue pair,
  a stage notify or a compute timer. -/
  causeKind : Collective.Carrier
  /-- Only a stage notify cause names its collective in `cause_collective_id`. -/
  causeCollectiveId : Option Nat
  /-- Every stage naming this flow as an inbound predecessor runs on its delivery host
  (`target_node`). A compute stage targets its own host. -/
  targetNode : Nat
  /-- The cause flow's delivery host (`cause_target_node`), or its own host for compute.
  This field identifies where an ungated root delivers even though it logs no release row. -/
  causeTargetNode : Nat
  srcLine : Nat
  deriving DecidableEq, Repr

/-- The channel carries the physical stride and selected width. -/
def Row.hierarchy (row : Row) : Collective.Hierarchy.Layout :=
  Collective.Hierarchy.decode row.channel row.groupSize row.declaredTotalBytes

/-- The stage's one local predecessor, unless it has none or several. -/
def Row.localOne (row : Row) : Option Nat :=
  match row.localPredecessors with
  | [flow] => some flow
  | _ => none

/-- The stage's one inbound predecessor, unless it has none or several. -/
def Row.inboundOne (row : Row) : Option Nat :=
  match row.inboundPredecessors with
  | [flow] => some flow
  | _ => none

def parseRow (lineNo : Nat) (idx : Std.HashMap String Nat) (fields : Array String) :
    Except String Row := do
  let result : Except String Row := do
    pure
      { key :=
          { timeNs := ← parseU64 (← getField idx fields "time_ns")
            phase := ← parseU16 (← getField idx fields "event_phase")
            originNode := ← parseU64 (← getField idx fields "event_origin_node")
            originSeq := ← parseU64 (← getField idx fields "event_origin_sequence") }
        ordinal := ← parseU64 (← getField idx fields "ordinal")
        nodeId := ← parseU64 (← getField idx fields "node_id")
        flowId := ← parseU64 (← getField idx fields "flow_id")
        cause := ← parseCause (← getField idx fields "cause")
        causeFlowId := ← parseU64 (← getField idx fields "cause_flow_id")
        arrivalBytes := ← parseU64 (← getField idx fields "arrival_bytes")
        collectiveId := ← parseU64 (← getField idx fields "collective_id")
        algorithm := ← parseOpt parseAlgorithm (← getField idx fields "algorithm")
        groupSize := ← parseU32 (← getField idx fields "group_size")
        declaredTotalBytes := ← parseU64 (← getField idx fields "declared_total_bytes")
        rank := ← parseU32 (← getField idx fields "rank")
        collectivePhase := ← parseOpt parsePhase (← getField idx fields "collective_phase")
        step := ← parseU32 (← getField idx fields "step")
        chunkOffsetBytes := ← parseU64 (← getField idx fields "chunk_offset_bytes")
        chunkBytes := ← parseU64 (← getField idx fields "chunk_bytes")
        packetSizeBytes := ← parseU64 (← getField idx fields "packet_size_bytes")
        intervalNs := ← parseU64 (← getField idx fields "interval_ns")
        stopTimeNs := ← parseU64 (← getField idx fields "stop_time_ns")
        inboundPredecessorBytes :=
          ← parseU64 (← getField idx fields "inbound_predecessor_bytes")
        beforeLocalComplete := ← parseBit (← getField idx fields "before_local_complete")
        beforeInboundComplete := ← parseBit (← getField idx fields "before_inbound_complete")
        beforeInboundBytes := ← parseU64 (← getField idx fields "before_inbound_bytes")
        activated := ← parseBit (← getField idx fields "activated")
        afterLocalComplete := ← parseBit (← getField idx fields "after_local_complete")
        afterInboundComplete := ← parseBit (← getField idx fields "after_inbound_complete")
        afterInboundBytes := ← parseU64 (← getField idx fields "after_inbound_bytes")
        afterPacketsEmitted := ← parseU64 (← getField idx fields "after_packets_emitted")
        afterBytesEmitted := ← parseU64 (← getField idx fields "after_bytes_emitted")
        afterStatus := ← parseStatus (← getField idx fields "after_status")
        afterNextTimeNs := ← parseU64 (← getField idx fields "after_next_time_ns")
        stageKind := ← parseStageKind (← getField idx fields "stage_kind")
        durationNs := ← parseU64 (← getField idx fields "duration_ns")
        segmentSequence := ← parseU64 (← getField idx fields "segment_sequence")
        segmentBytes := ← parseU64 (← getField idx fields "segment_bytes")
        ackNumber := ← parseU64 (← getField idx fields "ack_number")
        causeOriginNs := ← parseU64 (← getField idx fields "cause_origin_ns")
        causeDelayNs := ← parseU64 (← getField idx fields "cause_delay_ns")
        channel := ← parseU32 (← getField idx fields "channel")
        chunkPolicy := ← parseOpt parseChunkPolicy (← getField idx fields "chunk_policy")
        channelPolicy := ← parseOpt parseChannelPolicy (← getField idx fields "channel_policy")
        localPredecessors := ← parseFlowList (← getField idx fields "local_predecessors")
        inboundPredecessors := ← parseFlowList (← getField idx fields "inbound_predecessors")
        localRequired := ← parseU32 (← getField idx fields "local_required")
        beforeLocalCompleted := ← parseU32 (← getField idx fields "before_local_completed")
        afterLocalCompleted := ← parseU32 (← getField idx fields "after_local_completed")
        causeTotalBytes := ← parseU64 (← getField idx fields "cause_total_bytes")
        groupStages := ← parseU64 (← getField idx fields "group_stages")
        seededMatrix := ← parseSeededMatrix (← getField idx fields "seeded_matrix")
        causeKind := ← parseCarrier (← getField idx fields "cause_kind")
        causeCollectiveId := ← parseOpt parseU64 (← getField idx fields "cause_collective_id")
        targetNode := ← parseU64 (← getField idx fields "target_node")
        causeTargetNode := ← parseU64 (← getField idx fields "cause_target_node")
        srcLine := lineNo }
  match result with
  | .ok row => pure row
  | .error error => throw s!"line {lineNo}: {error}"

def parseCsv (content : String) (allowEmpty : Bool := false) : Except String (List Row) :=
  parseCsvRows content
    ["time_ns", "event_phase", "event_origin_node", "event_origin_sequence", "ordinal",
     "node_id", "flow_id", "cause", "cause_flow_id", "arrival_bytes", "collective_id",
     "algorithm", "group_size", "declared_total_bytes", "rank", "collective_phase", "step",
     "chunk_offset_bytes", "chunk_bytes", "packet_size_bytes", "interval_ns", "stop_time_ns",
     "inbound_predecessor_bytes", "before_local_complete", "before_inbound_complete",
     "before_inbound_bytes", "activated", "after_local_complete", "after_inbound_complete",
     "after_inbound_bytes", "after_packets_emitted", "after_bytes_emitted", "after_status",
     "after_next_time_ns", "stage_kind", "duration_ns", "segment_sequence", "segment_bytes",
     "ack_number", "cause_origin_ns", "cause_delay_ns", "channel", "chunk_policy",
     "channel_policy", "local_predecessors", "inbound_predecessors", "local_required",
     "before_local_completed", "after_local_completed", "cause_total_bytes", "group_stages",
     "seeded_matrix", "cause_kind", "cause_collective_id", "target_node",
     "cause_target_node"]
    parseRow (allowEmpty := allowEmpty)

def compositeLT (first second : Row) : Bool :=
  decide
    (first.key < second.key ∨
      (first.key = second.key ∧ first.ordinal < second.ordinal))

/-- Order certificates by the scalar event key and activation-cascade ordinal. -/
def canonicalize (rows : List Row) : Except String (List Row) := do
  let sorted := rows.toArray.qsort compositeLT |>.toList
  let rec check : List Row → Except String Unit
    | [] | [_] => pure ()
    | first :: second :: rest => do
        require second.srcLine (compositeLT first second)
          "duplicate canonical event key and activation ordinal"
        check (second :: rest)
  check sorted
  pure sorted

def checkOrdinals : List Row → Except String Unit
  | [] => pure ()
  | first :: rest => do
      require first.srcLine (first.ordinal = 0)
        "first activation ordinal for an event key must be zero"
      let rec go (previous : Row) : List Row → Except String Unit
        | [] => pure ()
        | row :: tail => do
            if previous.key = row.key then
              require row.srcLine (row.ordinal = previous.ordinal + 1)
                "activation ordinals for an event key must be contiguous"
            else
              require row.srcLine (row.ordinal = 0)
                "first activation ordinal for an event key must be zero"
            go row tail
      go first rest

/-- Whether a transport row is a root stage: it follows the groups its collective follows, and is
logged only when one of them gates it. -/
def isRoot (row : Row) : Bool :=
  match row.algorithm, row.collectivePhase with
  | some algorithm, some phase => Collective.rootPosition algorithm phase row.step
  | _, _ => false

/-- A compute interval or notify lead ends with a timer. Other local completions
require a transport ACK. -/
def Row.timerCause (row : Row) : Bool :=
  row.causeKind = .compute || row.causeKind = .notify

/-- Whether a transport row is a stage that completes its collective at its rank: a ring
channel's last step of the last phase, any all-to-all pair, the send. -/
def isCompletion (row : Row) : Bool :=
  match row.algorithm, row.collectivePhase with
  | some algorithm, some phase =>
      row.stageKind.isTransport &&
        (match algorithm with
          | .allToAll | .sendRecv | .treeAllReduce | .broadcast => true
          | .nvlsAllReduce => phase == .broadcast
          | .hierarchicalAllReduce => phase == .allGather && row.step == row.hierarchy.steps
          | .recursiveAllReduce | .recursiveReduceScatter | .recursiveAllGather =>
              phase == algorithm.lastPhase && row.step == row.groupSize.log2
          | _ => phase = algorithm.lastPhase && row.step + 1 = row.groupSize)
  | _, _ => false

/-- All local tree sends must finish, but only a broadcast delivers the result. -/
def isInboundCompletion (row : Row) : Bool :=
  isCompletion row &&
    (row.algorithm != some .treeAllReduce || row.collectivePhase == some .broadcast)

/-- The rank a transport stage delivers to, when the row determines it: the next rank of one
ring, an all-to-all pair's destination, the receiver of a send. A channel's next rank is the
channel's order, which the row does not carry. -/
def targetRank (row : Row) : Option Nat :=
  match row.algorithm, row.channelPolicy with
  | some .allToAll, _ | some .treeAllReduce, _ => some ((row.rank + row.step) % row.groupSize)
  | some .sendRecv, _ => some 1
  | some _, some .hierarchy =>
      row.collectivePhase.map fun ph => row.hierarchy.target ⟨ph, row.rank, row.step⟩
  | some _, some .recursive =>
      row.collectivePhase.map fun ph =>
        (Collective.Recursive.Edge.mk ph row.rank row.step).peer row.groupSize
  | some _, some .ringNext => some ((row.rank + 1) % row.groupSize)
  | _, _ => none

/-- The inbound prerequisite is complete when there is none or every byte of it was delivered
(a join: all its predecessors' bytes, summed). -/
def inboundDone (row : Row) (bytes : Nat) : Bool :=
  row.inboundPredecessors.isEmpty || bytes = row.inboundPredecessorBytes

def strictlyAscending : List Nat → Bool
  | first :: second :: rest => first < second && strictlyAscending (second :: rest)
  | _ => true

/-- Prerequisite transitions shared by transport and compute stages.

Local completion counts one more local predecessor complete (TCP or RoCE: last byte
acknowledged; compute: timer fired). An inbound row certifies one arriving segment of one inbound
predecessor and the resulting advance of that predecessor's in-order frontier at the receiver,
which may be zero (duplicate or out-of-order segment) or, for TCP only, cover several segments at
once (a filled hole); the stage's inbound byte counts sum its predecessors' frontiers.
`checkInboundReplay` replays each frontier by its predecessor's transport; `checkLocalSignal`
binds local completions to their cause. -/
def checkProgress (row : Row) : Except String Unit := do
  require row.srcLine
    (strictlyAscending row.localPredecessors && strictlyAscending row.inboundPredecessors)
    "stage predecessor lists are not strictly ascending"
  require row.srcLine (row.beforeInboundComplete = inboundDone row row.beforeInboundBytes)
    "before inbound completion flag disagrees with the delivered total"
  require row.srcLine (row.afterInboundComplete = inboundDone row row.afterInboundBytes)
    "after inbound completion flag disagrees with the delivered total"
  match row.cause with
  | .localCompletion =>
      require row.srcLine
        (row.localPredecessors.contains row.causeFlowId)
        "local completion cause does not match the local predecessor"
      require row.srcLine (row.arrivalBytes = 0)
        "local completion must not carry arrival bytes"
      require row.srcLine (row.segmentSequence = 0 && row.segmentBytes = 0)
        "local completion row carries an inbound segment"
      -- A join counts its local predecessors; any other stage has at most one.
      require row.srcLine
        (row.beforeLocalCompleted < row.localRequired &&
          row.afterLocalCompleted = row.beforeLocalCompleted + 1 &&
          row.beforeLocalComplete = false &&
          row.afterLocalComplete = (row.afterLocalCompleted = row.localRequired))
        "local completion must change the local prerequisite from incomplete to complete"
      require row.srcLine
        (row.afterInboundComplete = row.beforeInboundComplete &&
          row.afterInboundBytes = row.beforeInboundBytes)
        "local completion changed inbound prerequisite state"
  | .inboundArrival =>
      require row.srcLine
        (row.inboundPredecessors.contains row.causeFlowId)
        "inbound arrival cause does not match the inbound predecessor"
      require row.srcLine
        (row.inboundPredecessors.length > 1 || row.causeTotalBytes = row.inboundPredecessorBytes)
        "inbound cause total disagrees with the stage's inbound requirement"
      require row.srcLine
        (row.segmentBytes > 0 &&
          row.segmentSequence + row.segmentBytes ≤ row.causeTotalBytes)
        "inbound segment is empty or extends past the predecessor chunk"
      require row.srcLine
        (row.ackNumber = 0 &&
          (row.causeKind = .notify || row.causeOriginNs = 0 && row.causeDelayNs = 0))
        "inbound row carries local completion fields"
      require row.srcLine
        (row.afterLocalComplete = row.beforeLocalComplete &&
          row.afterLocalCompleted = row.beforeLocalCompleted)
        "inbound arrival changed the local prerequisite"
      require row.srcLine (!row.beforeInboundComplete)
        "inbound arrival followed an already complete predecessor chunk"
      require row.srcLine
        (row.beforeInboundBytes + row.arrivalBytes ≤ Collective.maxU64)
        "inbound arrival byte counter exceeds u64"
      require row.srcLine
        (row.beforeInboundBytes < row.inboundPredecessorBytes &&
          row.arrivalBytes ≤ row.inboundPredecessorBytes - row.beforeInboundBytes)
        "inbound frontier advance exceeds the undelivered predecessor bytes"
      require row.srcLine
        (row.afterInboundBytes = row.beforeInboundBytes + row.arrivalBytes)
        "inbound arrival byte total mismatch"
  require row.srcLine
    (row.beforeLocalComplete = (row.beforeLocalCompleted = row.localRequired) &&
      row.afterLocalComplete = (row.afterLocalCompleted = row.localRequired) &&
      row.localRequired = row.localPredecessors.length)
    "local completion flags disagree with the local completion counts"
  require row.srcLine
    (row.activated = (row.afterLocalComplete && row.afterInboundComplete))
    "collective activated bit disagrees with prerequisite state"

def checkNotReleased (row : Row) : Except String Unit := do
  require row.srcLine (row.afterPacketsEmitted = 0 && row.afterBytesEmitted = 0)
    "nonactivated collective stage has emitted counters"
  require row.srcLine (row.afterStatus = .blocked && row.afterNextTimeNs = 0)
    "nonactivated collective status or deadline mismatch"

/-- Whether a collective's chunk and channel policies agree with its algorithm. -/
def policiesAgree (row : Row) (algorithm : Collective.Algorithm) : Bool :=
  match row.chunkPolicy, row.channelPolicy with
  | some chunk, some sends =>
      match algorithm with
      | .allToAll =>
          sends = .allPairs && row.channel = 0 && (chunk = .uniformFloor || chunk = .seeded)
      | .broadcast => sends = .broadcast && chunk = .equalRemainderLast
      | .nvlsAllReduce => sends = .nvls && chunk = .equalRemainderLast
      | .treeAllReduce => sends = .tree && chunk = .equalRemainderLast
      | .hierarchicalAllReduce => sends = .hierarchy && chunk = .equalRemainderLast
      | .recursiveAllReduce | .recursiveReduceScatter | .recursiveAllGather =>
          sends = .recursive && row.channel = 0 && chunk = .equalRemainderLast
      | .sendRecv => sends = .pair && row.channel = 0 && chunk = .equalRemainderLast
      | _ =>
          match sends with
          | .ringNext =>
              row.channel = 0 && (chunk = .equalRemainderLast || chunk = .uniformFloor)
          | .channels => chunk = .uniformFloor
          | _ => false
  | _, _ => false

private def checkCarrier (row : Row) (algorithm : Collective.Algorithm) :
    Except String Unit := do
  let tcp := row.stageKind = .tcp
  let notify := row.stageKind = .notify
  require row.srcLine (row.declaredTotalBytes > 0)
    "declared collective total must be positive"
  if row.chunkPolicy != some .seeded && algorithm != .treeAllReduce &&
      algorithm != .broadcast && algorithm != .nvlsAllReduce then
    require row.srcLine (row.groupSize ≤ row.declaredTotalBytes)
      (if tcp then "TCP collective declared total must cover every rank"
        else "RoCE collective declared total must cover every rank")
  if tcp then
    require row.srcLine
      (row.packetSizeBytes > 0 && row.intervalNs = 0 && row.durationNs = 0)
      "TCP collective stage requires a positive MSS and no pacing interval or duration"
  else if notify then
    require row.srcLine
      (row.packetSizeBytes = row.chunkBytes && row.intervalNs > 0 &&
        row.durationNs ≥ row.intervalNs)
      "stage notify requires its chunk, a positive lead and a delay of at least its lead"
  else
    require row.srcLine
      (row.packetSizeBytes > 0 && row.intervalNs > 0 && row.durationNs = 0)
      "RoCE collective stage requires a positive MTU and pacing interval and no duration"

private def checkPartition (row : Row) (algorithm : Collective.Algorithm) (phase : Collective.Phase) :
    Except String Unit := do
  require row.srcLine ((row.chunkPolicy = some .seeded) = row.seededMatrix.isSome)
    "seeded matrix parameters name exactly the seeded all-to-all rows"
  if let some params := row.seededMatrix then
    let copies := params.tokens * params.topk
    require row.srcLine
      (copies ≤ Collective.maxU64 && copies * params.bytesPerCopy = row.declaredTotalBytes)
      "seeded collective declared total does not equal tokens * topk * bytes_per_copy"
  let owner := Collective.stageOwner algorithm phase row.groupSize row.rank row.step
  match algorithm.isRing, row.chunkPolicy, row.channelPolicy with
  | true, some .equalRemainderLast, _ =>
      let expectedBounds := Collective.chunkBounds row.declaredTotalBytes row.groupSize owner
      require row.srcLine
        (row.chunkOffsetBytes = expectedBounds.1 && row.chunkBytes = expectedBounds.2)
        "collective chunk does not match EqualRemainderLast"
  | true, _, some .ringNext =>
      -- One ring under `UniformFloor`: every message `floor(S / n)` bytes, at its owner's slot.
      let bytes := Collective.uniformFloorBytes algorithm row.declaredTotalBytes row.groupSize 1
      require row.srcLine (row.chunkBytes = bytes && row.chunkOffsetBytes = owner * bytes)
        "collective chunk does not match its chunk policy"
  | true, _, _ =>
      -- A channel's message size and owner rotation depend on the channel count and ring order,
      -- checked per collective by `checkCoverage` and `checkChannelRings`.
      pure ()
  | false, _, some .recursive | false, _, some .hierarchy | false, _, some .broadcast
  | false, _, some .nvls =>
    pure () -- checked by schedule
  | false, _, _ =>
      -- A seeded pair's bytes come from a routing matrix this checker does not re-derive.
      require row.srcLine
        (match algorithm, row.chunkPolicy with
          | .allToAll, some .uniformFloor =>
              row.chunkOffsetBytes = 0 &&
                row.chunkBytes =
                  Collective.uniformFloorBytes algorithm row.declaredTotalBytes row.groupSize 1
          | .treeAllReduce, _ =>
              let c := row.groupStages / (2 * (row.groupSize - 1))
              let stripe := Collective.chunkBounds row.declaredTotalBytes c row.channel
              Collective.Tree.fits row.groupSize c row.declaredTotalBytes && row.channel < c &&
                row.chunkOffsetBytes = stripe.1 && row.chunkBytes = stripe.2
          | .sendRecv, _ =>
              row.chunkOffsetBytes = 0 && row.chunkBytes = row.declaredTotalBytes
          | _, _ => row.chunkOffsetBytes = 0 && row.chunkBytes > 0)
        "collective chunk does not match its chunk policy"
  if algorithm.isExchange || algorithm == .broadcast || algorithm == .nvlsAllReduce then
    pure () -- predecessor shape and bytes checked in checkTransportRow
  else if algorithm == .treeAllReduce then
    -- Fan-in and external waits are derived together in checkExchanges.
    require row.srcLine (row.inboundPredecessors.isEmpty = decide (row.inboundPredecessorBytes = 0))
      "tree inbound predecessors and byte count disagree"
  else if isRoot row then
    -- The compute gate may cover another rank. A terminal of a broadcast
    -- has only receipts. Verify that evidence in checkEntryPredecessors.
    require row.srcLine (!row.localPredecessors.isEmpty ||
      ((algorithm.isRing || algorithm == .allToAll) && !row.inboundPredecessors.isEmpty))
      "a root stage requires a local gate or a broadcast delivery"
    require row.srcLine
      (row.inboundPredecessors.isEmpty = decide (row.inboundPredecessorBytes = 0))
      "root inbound predecessors and byte count disagree"
  else
    require row.srcLine (row.inboundPredecessorBytes = row.chunkBytes)
      "inbound predecessor byte count does not match the stage chunk"
    require row.srcLine
      (row.localPredecessors.length = 1 && row.inboundPredecessors.length = 1)
      "a collective progress stage is missing a predecessor"
  -- A timer (a compute stage's interval or a stage notify's lead, a phase-1 pacing event) or a
  -- phase-0 ACK arrival completes a local predecessor; every inbound delivery is a phase-0 arrival.
  require row.srcLine
    (row.key.phase = if row.cause = .localCompletion && row.timerCause then 1 else 0)
    "collective progress event phase disagrees with its cause"

/-- TCP, RoCE and stage notifies share partition, predecessor, event phase and progress
rules. Their transport columns and release effects differ. A stage notify records its
chunk in `packet_size_bytes`, sender lead in `interval_ns` and full NVLink delay (lead
plus lane latency) in `duration_ns`. This check takes the delay as given and requires
the release to arm the lead timer. -/
def checkTransportFields (row : Row) (algorithm : Collective.Algorithm) (phase : Collective.Phase) :
    Except String Unit := do
  checkCarrier row algorithm
  require row.srcLine (policiesAgree row algorithm)
    "collective chunk or channel policy is inconsistent with its algorithm"
  checkPartition row algorithm phase
  checkProgress row
  if row.activated then
    if row.stageKind = .notify then
      require row.srcLine (row.afterPacketsEmitted = 0 && row.afterBytesEmitted = 0)
        "stage notify release has emitted counters"
      let expected := Collective.computeTimerAfter row.key.timeNs row.intervalNs row.stopTimeNs
      require row.srcLine
        (row.afterStatus = expected.1 && row.afterNextTimeNs = expected.2)
        "stage notify release does not arm its lead's timer"
    else if row.stageKind = .tcp then
      require row.srcLine
        (Collective.tcpFirstWindow
          row.packetSizeBytes row.chunkBytes row.afterPacketsEmitted row.afterBytesEmitted)
        "first TCP window counters mismatch"
      require row.srcLine (row.afterStatus = .blocked && row.afterNextTimeNs = 0)
        "post-activation status or deadline mismatch"
    else
      require row.srcLine (row.afterPacketsEmitted = 0 && row.afterBytesEmitted = 0)
        "RoCE stage release has emitted counters: its first pacing tick is at the release instant"
      require row.srcLine
        (Collective.roceRelease row.key.timeNs row.afterStatus row.afterNextTimeNs
          row.afterPacketsEmitted row.afterBytesEmitted)
        "RoCE stage release status or first pacing tick mismatch"
  else
    checkNotReleased row

/-- The schedule-specific part of a decoded recursive release. Check position
before using the step as an exponent. Other fields are shared with transport replay. -/
def recursiveRow (row : Row) (a : Collective.Algorithm) (phase : Collective.Phase) : Bool :=
  let e : Collective.Recursive.Edge := ⟨phase, row.rank, row.step⟩
  let n := row.groupSize
  let total := row.declaredTotalBytes
  Collective.Recursive.fits a n total && Collective.legalPosition a phase n row.rank row.step &&
    row.groupStages == Collective.Recursive.count a n &&
    (row.chunkOffsetBytes, row.chunkBytes) == e.chunk n total &&
    e.matchesLog a n total row.flowId
      (row.localPredecessors, row.inboundPredecessors, row.inboundPredecessorBytes)

/-- The channel binds the physical width and selected width. The phase and
step decide whether the send traverses the fabric or uses a local timer. -/
def hierarchyRow (row : Row) (phase : Collective.Phase) : Bool :=
  let e : Collective.Recursive.Edge := ⟨phase, row.rank, row.step⟩
  let p := row.hierarchy
  p.fits row.groupSize && (phase == .reduceScatter || phase == .allGather) &&
    row.rank < p.ranks && 0 < row.step && row.step ≤ p.steps &&
    row.groupStages == p.count && (row.stageKind == .notify) != p.rail e &&
    (row.chunkOffsetBytes, row.chunkBytes) == p.chunk e &&
    p.matchesLog e row.flowId
      (row.localPredecessors, row.inboundPredecessors, row.inboundPredecessorBytes)

/-- The channel count follows from n-1 sends per channel. A logged root has
a compute gate. A relay has just one inbound dependency, never a local ACK. -/
def broadcastRow (row : Row) (phase : Collective.Phase) : Bool :=
  let n := row.groupSize
  let c := row.groupStages / (n - 1)
  let total := row.declaredTotalBytes
  Collective.legalPosition .broadcast phase n row.rank row.step &&
    n < 2^32 && row.channel < c && c ≤ total && total < 2^64 &&
    row.groupStages == c * (n - 1) && row.groupStages < 2^32 &&
    (row.chunkOffsetBytes, row.chunkBytes) == Collective.chunkBounds total c row.channel &&
    if row.step == 1 then
      !row.localPredecessors.isEmpty &&
        row.inboundPredecessors.isEmpty == (row.inboundPredecessorBytes == 0)
    else row.localPredecessors.isEmpty && row.inboundPredecessors.length == 1 &&
      row.inboundPredecessorBytes == row.chunkBytes

/-- The compute slot belongs to the private timer group. Only the two
sets of n−1 notifications appear under the collective's own ID. -/
def nvlsRow (row : Row) (phase : Collective.Phase) : Bool :=
  let n := row.groupSize
  let k := row.groupStages / (2 * (n-1))
  Collective.legalPosition .nvlsAllReduce phase n row.rank row.step &&
    row.stageKind == .notify && row.intervalNs < row.durationNs &&
    row.collectiveId < 2^30 && n ≤ row.channel && row.channel < 2^32 &&
    k > 0 && k * (2*n-1) < 2^32 && row.groupStages == k * (2 * (n-1)) &&
    0 < row.chunkBytes && row.chunkOffsetBytes + row.chunkBytes ≤ row.declaredTotalBytes &&
    if phase == .reduce then
      !(row.localPredecessors.isEmpty && row.inboundPredecessors.isEmpty) &&
        row.inboundPredecessors.isEmpty == (row.inboundPredecessorBytes == 0)
    else
      row.localPredecessors.length == 1 && row.inboundPredecessors.isEmpty &&
        row.inboundPredecessorBytes == 0

def checkTransportRow (row : Row) (algorithm : Collective.Algorithm) (phase : Collective.Phase) :
    Except String Unit := do
  if algorithm.isRecursive then
    require row.srcLine (recursiveRow row algorithm phase)
      "invalid recursive exchange position, interval or predecessors"
  else if algorithm == .hierarchicalAllReduce then
    require row.srcLine (hierarchyRow row phase)
      "invalid hierarchy dimensions, position, carrier, interval or predecessors"
  else if algorithm == .broadcast then
    require row.srcLine (broadcastRow row phase)
      "invalid broadcast position, stripe or predecessors"
  else if algorithm == .nvlsAllReduce then
    require row.srcLine (nvlsRow row phase)
      "invalid NVLS notification, stripe or predecessors"
  else
    require row.srcLine
      (Collective.legalPosition algorithm phase row.groupSize row.rank row.step)
      "collective algorithm, phase, rank, or step is illegal"
  checkTransportFields row algorithm phase

def checkComputeRow (row : Row) : Except String Unit := do
  require row.srcLine
    (row.algorithm.isNone && row.collectivePhase.isNone && row.step = 0 &&
      row.declaredTotalBytes = 0 && row.chunkOffsetBytes = 0 && row.chunkBytes = 0 &&
      row.channel = 0 && row.chunkPolicy.isNone && row.channelPolicy.isNone &&
      row.seededMatrix.isNone)
    "compute stage row carries collective fields"
  -- A compute stage records its inbound RoCE queue pairs' MTU and pacing interval.
  -- Without RoCE predecessors both values are zero.
  require row.srcLine (decide (row.packetSizeBytes = 0) = decide (row.intervalNs = 0))
    "compute stage inbound transport columns must be both zero or both positive"
  require row.srcLine (row.packetSizeBytes = 0 || !row.inboundPredecessors.isEmpty)
    "compute stage without an inbound predecessor carries inbound transport columns"
  require row.srcLine (row.durationNs > 0)
    "compute stage duration must be positive"
  require row.srcLine (row.rank < row.groupSize)
    "compute stage rank is outside its group"
  -- A Send/Recv's receiver waits for the message alone.
  require row.srcLine (!row.localPredecessors.isEmpty || !row.inboundPredecessors.isEmpty)
    "a compute progress stage has no predecessor"
  require row.srcLine
    ((!row.inboundPredecessors.isEmpty) = decide (row.inboundPredecessorBytes > 0))
    "compute inbound predecessor and byte count disagree"
  -- A timer (a compute group's, or a stage notify's lead) completes its successor in phase 1; a
  -- collective's ACK in phase 0, and inbound delivery is always a phase-0 data arrival.
  require row.srcLine
    (row.key.phase = if row.cause = .localCompletion && row.timerCause then 1 else 0)
    "collective progress event phase disagrees with its cause"
  checkProgress row
  if row.activated then
    require row.srcLine (row.key.timeNs + row.durationNs ≤ Collective.maxU64)
      "compute timer deadline exceeds u64"
    require row.srcLine (row.afterPacketsEmitted = 0 && row.afterBytesEmitted = 0)
      "compute stage has emitted counters"
    let expected := Collective.computeTimerAfter row.key.timeNs row.durationNs row.stopTimeNs
    require row.srcLine
      (row.afterStatus = expected.1 && row.afterNextTimeNs = expected.2)
      "compute timer status or deadline mismatch"
  else
    checkNotReleased row

def checkRow (row : Row) : Except String Unit := do
  require row.srcLine (row.key.timeNs ≤ row.stopTimeNs)
    "collective progress occurs after the simulation stop time"
  -- A compute stage delivers nothing beyond its host; a transport stage or a stage notify always
  -- crosses to another host.
  require row.srcLine ((row.stageKind = .compute) = (row.targetNode = row.nodeId))
    "a stage's delivery host disagrees with its kind"
  -- An arrival happens where its cause is delivered; a local completion's cause is a compute
  -- stage on the host or a message from it (a transport stage's ACK, a stage notify's timer).
  if row.cause = .inboundArrival then
    require row.srcLine (row.causeTargetNode = row.nodeId)
      "an inbound arrival is not at its cause's delivery host"
  else
    require row.srcLine ((row.causeKind = .compute) = (row.causeTargetNode = row.nodeId))
      "a local completion's cause delivery host disagrees with its kind"
  match row.stageKind, row.algorithm, row.collectivePhase with
  | .tcp, some algorithm, some phase | .roce, some algorithm, some phase
  | .notify, some algorithm, some phase =>
      checkTransportRow row algorithm phase
  | .tcp, _, _ => require row.srcLine false "TCP stage row requires an algorithm and a phase"
  | .roce, _, _ => require row.srcLine false "RoCE stage row requires an algorithm and a phase"
  | .notify, _, _ =>
      require row.srcLine false "stage notify row requires an algorithm and a phase"
  | .compute, _, _ => checkComputeRow row

/-- Whether a row is a compute stage, which names a compute group rather than a collective (the
two identity spaces). -/
def Row.isCompute (row : Row) : Bool := row.stageKind = .compute

/-- Two rows belong to the same collective (over any carrier: TCP, RoCE, stage notifies) or the
same compute group. -/
def sameGroup (first second : Row) : Bool :=
  first.isCompute = second.isCompute && first.collectiveId = second.collectiveId

/-- All rows of a group share the same configuration, including duration for compute
groups. `checkContinuity` compares the packet size separately by carrier. A stage
notify has its own message size, lead and delay. -/
def sameGroupConfig (first second : Row) : Bool :=
  first.algorithm = second.algorithm &&
    first.groupSize = second.groupSize &&
    first.declaredTotalBytes = second.declaredTotalBytes &&
    (!first.isCompute || first.durationNs = second.durationNs) &&
    first.stopTimeNs = second.stopTimeNs &&
    first.chunkPolicy = second.chunkPolicy &&
    first.channelPolicy = second.channelPolicy &&
    first.groupStages = second.groupStages &&
    (first.algorithm != some .hierarchicalAllReduce || first.channel == second.channel) &&
    first.seededMatrix = second.seededMatrix

def sameStage (first second : Row) : Bool :=
  sameGroup first second &&
    first.collectivePhase = second.collectivePhase && first.channel = second.channel &&
    first.rank = second.rank && first.step = second.step

structure Position where
  phase : Collective.Phase
  channel : Nat
  rank : Nat
  step : Nat
  deriving DecidableEq, Repr

def predecessorPhaseStep (row : Row) (phase : Collective.Phase) : Collective.Phase × Nat :=
  if row.step > 1 then
    (phase, row.step - 1)
  else if row.channelPolicy == some .recursive then
    (.reduceScatter, row.groupSize.log2)
  else if row.channelPolicy == some .hierarchy then
    (.reduceScatter, row.hierarchy.steps)
  else
    (.reduceScatter, row.groupSize - 1)

def localPredecessorPosition (row : Row) (phase : Collective.Phase) : Position :=
  let predecessor := predecessorPhaseStep row phase
  { phase := predecessor.1, channel := row.channel, rank := row.rank, step := predecessor.2 }

/-- Use the preceding stride or dimension, including across phase changes. -/
def inboundPredecessorPosition (row : Row) (phase : Collective.Phase) : Position :=
  let predecessor := predecessorPhaseStep row phase
  let previousRank := if row.channelPolicy == some .recursive then
      (Collective.Recursive.Edge.mk predecessor.1 row.rank predecessor.2).peer row.groupSize
    else if row.channelPolicy == some .hierarchy then
      (row.hierarchy.incoming ⟨predecessor.1, row.rank, predecessor.2⟩).rank
    else if row.rank = 0 then row.groupSize - 1 else row.rank - 1
  { phase := predecessor.1, channel := row.channel, rank := previousRank, step := predecessor.2 }

/-- A row's group (`sameGroup`) as a hash key: whether it is a compute group, and its id. -/
abbrev GroupId := Bool × Nat

/-- A row's stage (`sameStage`) as a hash key: its group and its position. -/
abbrev StageId := Bool × Nat × Option Collective.Phase × Nat × Nat × Nat

def groupId (row : Row) : GroupId := (row.isCompute, row.collectiveId)

def stageId (row : Row) : StageId :=
  (row.isCompute, row.collectiveId, row.collectivePhase, row.channel, row.rank, row.step)

/-- The stage of `collective`'s group at `wanted`, as a hash key. -/
def positionId (collective : Row) (wanted : Position) : StageId :=
  (collective.isCompute, collective.collectiveId, some wanted.phase, wanted.channel, wanted.rank,
    wanted.step)

/-- Insert unless present, so a map built in canonical order holds each key's first row. -/
def insertFirst {α β : Type} [BEq α] [Hashable α] (map : Std.HashMap α β) (key : α) (value : β) :
    Std.HashMap α β :=
  if map.contains key then map else map.insert key value

/-- The byte total a stage's row states for itself as a cause: its chunk, zero for a compute
stage. -/
def ownTotal (row : Row) : Nat :=
  if row.stageKind = .compute then 0 else row.chunkBytes

/-! ## Keyed lookups

Each lookup of the predecessor and signal checks returns the first row of the canonical trace that
satisfies one predicate, as `List.find?` over the whole trace did (the list-scan forms are kept,
test-only, in `LeanGuard/Days/Test/CollectiveReference.lean`). `lookupIndex` builds one map per
predicate in a single pass, inserting a key only at its first matching row, so every lookup returns
exactly the row the scan returned, and the checks that use them are unchanged. -/

structure LookupIndex where
  /-- The first row of each flow (`find? (some ·.flowId = id)`). -/
  byFlow : Std.HashMap Nat Row := ∅
  /-- The first activated row of each flow. -/
  activatedByFlow : Std.HashMap Nat Row := ∅
  /-- The first activated row of each timer stage (a compute stage or a stage notify). -/
  activatedTimerByFlow : Std.HashMap Nat Row := ∅
  /-- The first row at each stage (`atPosition`, for positioned rows). -/
  byStage : Std.HashMap StageId Row := ∅
  /-- The first activated row at each stage. -/
  activatedByStage : Std.HashMap StageId Row := ∅
  /-- For each stage, the local predecessor flow of the first non-root row of its group whose
  local predecessor position it is (the successor edge that resolves an unlogged root). -/
  successorLocal : Std.HashMap StageId (Option Nat) := ∅
  /-- The (group, flow) pairs of the trace. -/
  groupFlows : Std.HashSet (GroupId × Nat) := ∅
  /-- For each cause flow, the byte total and carrier the first row it causes states. -/
  causeTotals : Std.HashMap Nat Nat := ∅
  causeKinds : Std.HashMap Nat Collective.Carrier := ∅
  /-- For each flow, the first inbound row at which its delivery to a receiving stage completes
  (the arrivals it caused there reach its byte total). -/
  delivered : Std.HashMap Nat Row := ∅
  /-- The node of each (group, rank), from its first row. -/
  rankNode : Std.HashMap (GroupId × Nat) Nat := ∅
  /-- The rank of each (group, node), from its first row. -/
  nodeRank : Std.HashMap (GroupId × Nat) Nat := ∅
  /-- Each group's ring channels (the largest channel plus one). -/
  channels : Std.HashMap GroupId Nat := ∅
  /-- Each group's distinct completion stages sourced at a node, and those delivered to a node
  (their `target_node`). -/
  completionStages : Std.HashSet StageId := ∅
  completionsAt : Std.HashMap (GroupId × Nat) Nat := ∅
  completionsInto : Std.HashMap (GroupId × Nat) Nat := ∅

def lookupIndex (rows : List Row) : LookupIndex := Id.run do
  let mut index : LookupIndex := {}
  let mut arrived : Std.HashMap (Nat × Nat) Nat := ∅
  for row in rows do
    let group := groupId row
    index := { index with
      byFlow := insertFirst index.byFlow row.flowId row
      byStage := insertFirst index.byStage (stageId row) row
      groupFlows := index.groupFlows.insert (group, row.flowId)
      causeTotals := insertFirst index.causeTotals row.causeFlowId row.causeTotalBytes
      causeKinds := insertFirst index.causeKinds row.causeFlowId row.causeKind
      rankNode := insertFirst index.rankNode (group, row.rank) row.nodeId
      nodeRank := insertFirst index.nodeRank (group, row.nodeId) row.rank }
    if index.channels.getD group 0 < row.channel + 1 then
      index := { index with channels := index.channels.insert group (row.channel + 1) }
    if row.activated then
      index := { index with
        activatedByFlow := insertFirst index.activatedByFlow row.flowId row
        activatedByStage := insertFirst index.activatedByStage (stageId row) row }
      if row.stageKind = .compute || row.stageKind = .notify then
        index := { index with
          activatedTimerByFlow := insertFirst index.activatedTimerByFlow row.flowId row }
    if let some phase := row.collectivePhase then
      if !isRoot row then
        index := { index with
          successorLocal := insertFirst index.successorLocal
            (positionId row (localPredecessorPosition row phase)) row.localOne }
    if isCompletion row && !index.completionStages.contains (stageId row) then
      index := { index with
        completionStages := index.completionStages.insert (stageId row)
        completionsAt :=
          index.completionsAt.insert (group, row.nodeId)
            (index.completionsAt.getD (group, row.nodeId) 0 + 1) }
      if isInboundCompletion row then
        index := { index with
          completionsInto :=
            index.completionsInto.insert (group, row.targetNode)
              (index.completionsInto.getD (group, row.targetNode) 0 + 1) }
    if row.cause = .inboundArrival then
      let key := (row.flowId, row.causeFlowId)
      let before := arrived.getD key 0
      let after := before + row.arrivalBytes
      arrived := arrived.insert key after
      if before < row.causeTotalBytes && after = row.causeTotalBytes then
        index := { index with delivered := insertFirst index.delivered row.causeFlowId row }
  pure index

/-- The first row of a flow named by an optional identity. -/
def LookupIndex.flow? (index : LookupIndex) (flowId : Option Nat) : Option Row :=
  flowId.bind index.byFlow.get?

/-- Resolve a stage's flow, including an unlogged root via its local successor edge. -/
def resolveStageFlow (index : LookupIndex) (collective : Row) (wanted : Position) : Option Nat :=
  let key := positionId collective wanted
  match index.byStage.get? key with
  | some stage => some stage.flowId
  | none => (index.successorLocal.get? key).bind id

def requireEarlierRelease (row : Row) (predecessor : Option Row) (message : String) :
    Except String Unit :=
  match predecessor with
  | none => pure ()
  | some predecessor => require row.srcLine (compositeLT predecessor row) message

/-- A row's cause byte total agrees with every earlier row of the same cause, and its total and
kind agree with the cause stage's own rows when they are logged (a compute stage's total is zero);
a compute cause names no bytes. -/
def checkCauseTotal (index : LookupIndex) (row : Row) : Except String Unit := do
  require row.srcLine (index.causeTotals.getD row.causeFlowId row.causeTotalBytes = row.causeTotalBytes)
    "cause byte total disagrees with an earlier row of the same cause"
  require row.srcLine ((row.causeKind = .compute) = (row.causeTotalBytes = 0))
    "a compute cause names no bytes, and every other cause names its total"
  if let some cause := index.byFlow.get? row.causeFlowId then
    require row.srcLine (row.causeTotalBytes = ownTotal cause)
      "cause byte total disagrees with the cause stage"
    require row.srcLine (row.causeKind = cause.stageKind.carrier)
      "cause kind disagrees with the cause stage"
  else
    require row.srcLine (index.causeKinds.getD row.causeFlowId row.causeKind = row.causeKind)
      "cause kind disagrees with an earlier row of the same cause"
  if row.stageKind = .compute && row.cause = .inboundArrival && row.causeKind = .tcp then
    require row.srcLine (row.packetSizeBytes = 0)
      "compute stage inbound transport columns disagree with its inbound predecessor"

/-- The lookups `checkEntryPredecessors` reads: keyed from a `LookupIndex` here, by list scans in
the test-only reference. -/
structure EntryLookups where
  /-- The first row of a flow. -/
  flow? : Nat → Option Row
  /-- The node of a (group, rank). -/
  rankNode? : GroupId × Nat → Option Nat
  /-- The rank of a (group, node). -/
  nodeRank? : GroupId × Nat → Option Nat
  /-- A group's ring channels. -/
  channels : GroupId → Nat
  /-- A group's distinct completion stages sourced at a node, and delivered to a node. -/
  completionsAt : GroupId × Nat → Nat
  completionsInto : GroupId × Nat → Nat

def LookupIndex.entryLookups (index : LookupIndex) : EntryLookups :=
  { flow? := index.byFlow.get?
    rankNode? := index.rankNode.get?
    nodeRank? := index.nodeRank.get?
    channels := fun group => index.channels.getD group 1
    completionsAt := fun key => index.completionsAt.getD key 0
    completionsInto := fun key => index.completionsInto.getD key 0 }

/-- A logged broadcast or multicast can justify the absence of local waits
at a ring or all-to-all entry. The group checks enforce complete exits. -/
def terminalEntry (lookups : EntryLookups) (row : Row) : Bool :=
  row.inboundPredecessors.any fun id =>
    (lookups.flow? id).any fun src =>
      (src.algorithm == some .broadcast ||
        src.algorithm == some .nvlsAllReduce && src.collectivePhase == some .broadcast) &&
        src.targetNode == row.nodeId

/-- A compute stage or collective root follows whole groups matched by host. Their ranks
may differ. Local predecessors complete on the stage's host, and inbound predecessors
deliver there. For each group with a logged predecessor, the stage must name all its
completions there. These include a compute stage, both directions of every ring channel,
all pairs from and to the rank in an all-to-all, or the send at the sender and delivery
at the receiver in a send/recv. Check groups in order of first logged predecessor. -/
def checkEntryPredecessors (lookups : EntryLookups) (row : Row) : Except String Unit := do
  if row.localPredecessors.isEmpty && row.algorithm.any (fun a => a.isRing || a == .allToAll) then
    require row.srcLine (terminalEntry lookups row) "entry has no logged broadcast or multicast delivery"
  let compute := row.stageKind = .compute
  let mut localCounts : Std.HashMap GroupId Nat := ∅
  let mut inboundCounts : Std.HashMap GroupId Nat := ∅
  for flow in row.localPredecessors do
    if let some predecessor := lookups.flow? flow then
      let group := groupId predecessor
      localCounts := localCounts.insert group (localCounts.getD group 0 + 1)
      if predecessor.stageKind = .compute then
        if compute then
          require row.srcLine (predecessor.nodeId = row.nodeId)
            "compute local predecessor is not a compute stage on its host"
        else
          require row.srcLine (predecessor.nodeId = row.nodeId)
            "a root stage's gate is not a compute stage on its host"
      else if compute then
        require row.srcLine (isCompletion predecessor && predecessor.nodeId = row.nodeId)
          "compute local predecessor is not its rank's final collective stage"
      else
        require row.srcLine (isCompletion predecessor && predecessor.nodeId = row.nodeId)
          "a root stage's collective predecessor does not complete on its host"
  for flow in row.inboundPredecessors do
    if let some predecessor := lookups.flow? flow then
      let group := groupId predecessor
      inboundCounts := inboundCounts.insert group (inboundCounts.getD group 0 + 1)
      let delivers := predecessor.targetNode = row.nodeId
      require row.srcLine
        (isInboundCompletion predecessor && delivers &&
          (row.inboundPredecessors.length > 1 ||
            predecessor.chunkBytes = row.inboundPredecessorBytes))
        (if compute then
          "compute inbound predecessor is not the previous rank's final collective stage"
        else "a root stage's inbound predecessor does not complete its collective at its host")
      -- Compute rows repeat the inbound RoCE MTU and pacing interval, or zero for TCP.
      -- A stage notify delivers its entire chunk and supplies no transport parameters.
      if compute && predecessor.stageKind != .notify then
        require row.srcLine
          (if predecessor.stageKind = .roce then
            row.packetSizeBytes = predecessor.packetSizeBytes &&
              row.intervalNs = predecessor.intervalNs
          else row.packetSizeBytes = 0 && row.intervalNs = 0)
          "compute stage inbound transport columns disagree with its inbound predecessor"
  let mut checked : Std.HashSet GroupId := ∅
  for flow in row.localPredecessors ++ row.inboundPredecessors do
    let some predecessor := lookups.flow? flow | continue
    let group := groupId predecessor
    if checked.contains group then continue
    checked := checked.insert group
    let localCount := localCounts.getD group 0
    let inboundCount := inboundCounts.getD group 0
    if predecessor.stageKind = .compute then
      require row.srcLine (localCount = 1 && inboundCount = 0)
        "a stage does not wait for exactly its rank's stage of a compute group"
    else
      let into :=
        if predecessor.channelPolicy = some .channels then some (lookups.channels group)
        else some (lookups.completionsInto (group, row.nodeId))
      require row.srcLine
        (localCount = lookups.completionsAt (group, row.nodeId) &&
          into.all (· = inboundCount))
        "a stage does not wait for its predecessor collective's whole completion at its rank"

def checkTransportPredecessors (index : LookupIndex) (row : Row) (phase : Collective.Phase) :
    Except String Unit := do
  if row.algorithm == some .broadcast && !isRoot row then
    requireEarlierRelease row (index.activatedByFlow.get? row.causeFlowId)
      "broadcast predecessor stage did not activate earlier"
    return
  if row.algorithm == some .nvlsAllReduce then
    requireEarlierRelease row (index.activatedByFlow.get? row.causeFlowId)
      "NVLS parent did not activate earlier"
    return
  if row.algorithm == some .treeAllReduce then
    requireEarlierRelease row (index.activatedByFlow.get? row.causeFlowId)
      "tree predecessor stage did not activate earlier"
    return
  if isRoot row then
    -- A root's gate is a compute stage, never a stage of its own collective.
    require row.srcLine
      ((row.localPredecessors ++ row.inboundPredecessors).all fun gate =>
        !index.groupFlows.contains (groupId row, gate))
      "a root stage's gate must be a compute stage outside its collective"
    checkEntryPredecessors index.entryLookups row
    match row.cause with
    | .localCompletion =>
        requireEarlierRelease row (index.activatedByFlow.get? row.causeFlowId)
          "local predecessor stage did not activate earlier"
    | .inboundArrival =>
        requireEarlierRelease row (index.activatedByFlow.get? row.causeFlowId)
          "inbound predecessor stage did not activate earlier"
    return
  let localPosition := localPredecessorPosition row phase
  match resolveStageFlow index row localPosition with
  | none => pure ()
  | some expected =>
      require row.srcLine (row.localOne = some expected)
        "local predecessor identity does not match the stage recurrence"
  if row.channelPolicy = some .channels then
    -- A channel's previous rank is its own order: the inbound predecessor is the same channel's
    -- step before, on another rank, forwarding this stage's chunk (`checkChannelRings` requires
    -- each channel's previous ranks to form one ring).
    let inbound? := row.inboundOne.bind index.byFlow.get?
    if let some inbound := inbound? then
      require row.srcLine
        (sameGroup inbound row && inbound.collectivePhase = some localPosition.phase &&
          inbound.channel = row.channel && inbound.step = localPosition.step &&
          inbound.rank != row.rank && inbound.chunkBytes = row.chunkBytes &&
          inbound.chunkOffsetBytes = row.chunkOffsetBytes)
        "inbound predecessor identity does not match the stage recurrence"
    match row.cause with
    | .localCompletion =>
        requireEarlierRelease row (index.activatedByStage.get? (positionId row localPosition))
          "local predecessor stage did not activate earlier"
    | .inboundArrival =>
        requireEarlierRelease row (row.inboundOne.bind index.activatedByFlow.get?)
          "inbound predecessor stage did not activate earlier"
    return
  let inboundPosition := inboundPredecessorPosition row phase
  match resolveStageFlow index row inboundPosition with
  | none => pure ()
  | some expected =>
      require row.srcLine (row.inboundOne = some expected)
        "inbound predecessor identity does not match the stage recurrence"
  match row.cause with
  | .localCompletion =>
      requireEarlierRelease row (index.activatedByStage.get? (positionId row localPosition))
        "local predecessor stage did not activate earlier"
  | .inboundArrival =>
      requireEarlierRelease row (index.activatedByStage.get? (positionId row inboundPosition))
        "inbound predecessor stage did not activate earlier"

/-- A compute stage follows whole groups (`checkEntryPredecessors`); its cause released earlier. -/
def checkComputePredecessors (index : LookupIndex) (row : Row) : Except String Unit := do
  -- NVLS timers mix external waits with private contributions. Their
  -- exact external entry is checked in checkNvlsGroup.
  if (Collective.Nvls.timerGroup row.collectiveId).isNone then
    checkEntryPredecessors index.entryLookups row
  match row.cause with
  | .localCompletion =>
      requireEarlierRelease row (index.activatedByFlow.get? row.causeFlowId)
        "local predecessor stage did not activate earlier"
  | .inboundArrival =>
      requireEarlierRelease row (index.activatedByFlow.get? row.causeFlowId)
        "inbound predecessor stage did not activate earlier"

/-- A compute timer expires after the compute duration, and a notify timer after the
sender's lead. When the predecessor logs its release, the successor's local completion
must occur in phase 1 at the recorded deadline (`after_next_time_ns`). -/
def checkComputeTimerCause (index : LookupIndex) (row : Row) : Except String Unit := do
  if row.cause = .localCompletion then
    match index.activatedTimerByFlow.get? row.causeFlowId with
    | none => pure ()
    | some predecessor =>
        require row.srcLine
          (row.key.timeNs = predecessor.afterNextTimeNs && row.key.phase = 1)
          "compute local completion does not occur at its predecessor's timer deadline"

def checkPredecessors (index : LookupIndex) (row : Row) : Except String Unit := do
  checkCauseTotal index row
  checkComputeTimerCause index row
  match row.stageKind, row.collectivePhase with
  | .tcp, some phase | .roce, some phase | .notify, some phase =>
      checkTransportPredecessors index row phase
  | .tcp, none | .roce, none | .notify, none => pure ()
  | .compute, _ => checkComputePredecessors index row

/-- Walks `next` (each rank's successor) from its first entry and returns `(order, position)` when
the map is a single cycle through all `n` ranks. -/
def cycleOrder (n : Nat) (next : Std.HashMap Nat Nat) :
    Option (Array Nat × Std.HashMap Nat Nat) := Id.run do
  if n = 0 || next.size != n then return none
  let some (start, _) := next.toList.head? | return none
  let mut current := start
  let mut order : Array Nat := Array.mkEmpty n
  let mut pos : Std.HashMap Nat Nat := ∅
  for step in [0:n] do
    order := order.push current
    pos := pos.insert current step
    match next.get? current with
    | none => return none
    | some successor =>
        current := successor
        -- Back at the start before the last step: a shorter cycle.
        if current = start && step + 1 < n then return none
  if current = start then some (order, pos) else none

/-- Whether `next` (each rank's successor, as `(rank, successor)` pairs) is one cycle through all
`n` ranks. -/
def singleCycle (n : Nat) (next : Std.HashMap Nat Nat) : Bool :=
  (cycleOrder n next).isSome

/-- Expected `(chunk_offset_bytes, chunk_bytes)` for `owner` on a `UniformFloor` channel ring. -/
def channelOwnerChunk (row : Row) (algorithm : Collective.Algorithm) (channels owner : Nat) :
    Nat × Nat :=
  let bytes := Collective.uniformFloorBytes algorithm row.declaredTotalBytes row.groupSize channels
  ((owner * channels + row.channel) * bytes, bytes)

/-- Verify chunk owner rotation on every channel-ring row, using the reconstructed cycle order
(`ringOrders`) when available, exact root/2-rank identities otherwise, and a single-cycle check on
inferred step-2 owners for ungated 3-rank rings whose step-1 roots are unlogged. -/
def checkChannelOwners
    (ringOrders : Std.HashMap (GroupId × Nat) (Array Nat × Std.HashMap Nat Nat))
    (channelsOf : GroupId → Nat) (rows : List Row) : Except String Unit := do
  let mut inferredPrev : Std.HashMap (GroupId × Nat × Nat) Nat := ∅
  let mut inferredNext : Std.HashMap (GroupId × Nat × Nat) Nat := ∅
  let mut inferredSucc : Std.HashMap (GroupId × Nat) (Std.HashMap Nat Nat) := ∅
  let mut inferredChannels : Array (GroupId × Nat × Nat × Nat) := #[]
  for row in rows do
    if row.channelPolicy != some .channels then continue
    let (some algorithm, some phase) := (row.algorithm, row.collectivePhase) | continue
    let group := groupId row
    let c := channelsOf group
    let expectedOwner? : Option Nat :=
      match ringOrders.get? (group, row.channel) with
      | some (order, pos) =>
          let p := pos.getD row.rank 0
          let ownerPos :=
            (p + row.groupSize - row.step + Collective.ownerOffset algorithm phase) % row.groupSize
          some (order.getD ownerPos 0)
      | none =>
          if row.step = 1 && phase = algorithm.firstPhase then some row.rank
          else if algorithm = .ringAllReduce && phase = .allGather &&
              row.step = 1 && row.groupSize = 2 then some (1 - row.rank)
          else none
    match expectedOwner? with
    | some expectedOwner =>
        let bounds := channelOwnerChunk row algorithm c expectedOwner
        require row.srcLine
          (row.chunkOffsetBytes = bounds.1 && row.chunkBytes = bounds.2)
          "channel ring chunk owner does not follow the ring rotation"
    | none =>
        let bytes := Collective.uniformFloorBytes algorithm row.declaredTotalBytes row.groupSize c
        let owner := (row.chunkOffsetBytes / max bytes 1) / max c 1
        let bounds := channelOwnerChunk row algorithm c owner
        require row.srcLine
          (owner < row.groupSize && owner != row.rank &&
            row.chunkOffsetBytes = bounds.1 && row.chunkBytes = bounds.2)
          "channel ring chunk owner does not follow the ring rotation"
        let rankKey := (group, row.channel, row.rank)
        let ownerKey := (group, row.channel, owner)
        require row.srcLine
          (inferredPrev.getD rankKey owner = owner &&
            inferredNext.getD ownerKey row.rank = row.rank)
          "channel ring chunk owner does not follow the ring rotation"
        inferredPrev := inferredPrev.insert rankKey owner
        inferredNext := inferredNext.insert ownerKey row.rank
        let chKey := (group, row.channel)
        if !inferredSucc.contains chKey then
          inferredChannels := inferredChannels.push (group, row.channel, row.srcLine, row.groupSize)
        inferredSucc := inferredSucc.insert chKey
          ((inferredSucc.getD chKey ∅).insert owner row.rank)
  for (group, channel, line, n) in inferredChannels do
    require line (singleCycle n (inferredSucc.getD (group, channel) ∅))
      "channel ring chunk owner does not follow the ring rotation"

/-- Each channel ring is one ring: every logged rank of a channel names one previous rank at every
step, no two ranks name the same one, the successors form a single cycle through the group's
ranks, and every stage's chunk offset and size follow that cycle's owner rotation. -/
def checkChannelRings (index : LookupIndex) (rows : List Row) : Except String Unit := do
  let mut previous : Std.HashMap (GroupId × Nat × Nat) Nat := ∅
  let mut next : Std.HashMap (GroupId × Nat × Nat) Nat := ∅
  let mut successors : Std.HashMap (GroupId × Nat) (Std.HashMap Nat Nat) := ∅
  let mut channels : Array (GroupId × Nat × Nat × Nat) := #[]
  for row in rows do
    if row.channelPolicy = some .channels && !isRoot row then
      if let some inbound := row.inboundOne.bind index.byFlow.get? then
        let group := groupId row
        let rankKey := (group, row.channel, row.rank)
        let previousKey := (group, row.channel, inbound.rank)
        require row.srcLine
          (previous.getD rankKey inbound.rank = inbound.rank &&
            next.getD previousKey row.rank = row.rank)
          "channel ring predecessor ranks are not one ring"
        previous := previous.insert rankKey inbound.rank
        next := next.insert previousKey row.rank
        let channel := (group, row.channel)
        if !successors.contains channel then
          channels := channels.push (group, row.channel, row.srcLine, row.groupSize)
        successors := successors.insert channel
          ((successors.getD channel ∅).insert inbound.rank row.rank)
  let mut ringOrders : Std.HashMap (GroupId × Nat) (Array Nat × Std.HashMap Nat Nat) := ∅
  for (group, channel, line, n) in channels do
    let some order := cycleOrder n (successors.getD (group, channel) ∅)
      | throw s!"line {line}: channel ring predecessor ranks are not one ring"
    ringOrders := ringOrders.insert (group, channel) order
  checkChannelOwners ringOrders (fun group => index.channels.getD group 1) rows

def segmentOf (row : Row) : Nat × Nat :=
  (row.segmentSequence, row.segmentSequence + row.segmentBytes)

/-- The receiver's in-order frontier of one stage, replayed incrementally: `frontier` is the
frontier of the segments seen so far, as `tcp_receive_range` computes it (sorted by start, extended
from zero through every segment that begins at or before the frontier), and `pending` maps the
start of every seen segment beyond the frontier to the largest stop among the segments with that
start. The frontier is the least fixpoint of `F = max (0, max {stop | start ≤ F})`, which does not
depend on the order the segments arrive in. Every seen segment that starts at or before the frontier
also ends there, so a new segment beyond the frontier leaves it unchanged, and one at or before it
raises it to its stop and then absorbs the pending segments in start order while they reach it.
Each segment enters and leaves `pending` once: O(log n) per row. -/
structure Frontier where
  frontier : Nat := 0
  pending : Std.TreeMap Nat Nat := ∅

/-- Absorb the pending segments that start at or before `frontier`, in start order. -/
def Frontier.absorb (frontier : Nat) (pending : Std.TreeMap Nat Nat) : Frontier := Id.run do
  let mut frontier := frontier
  let mut pending := pending
  -- Each iteration erases one entry, so `pending.size + 1` iterations always suffice.
  for _ in [0:pending.size + 1] do
    match pending.minEntry? with
    | some (start, stop) =>
        if start ≤ frontier then
          frontier := max frontier stop
          pending := pending.erase start
        else
          break
    | none => break
  pure { frontier, pending }

/-- The replay after one more segment `[start, stop)`. -/
def Frontier.add (state : Frontier) (segment : Nat × Nat) : Frontier :=
  let (start, stop) := segment
  if start ≤ state.frontier then
    Frontier.absorb (max state.frontier stop) state.pending
  else
    { state with pending := state.pending.insert start (max stop (state.pending.getD start 0)) }

/-- How an arriving segment is replayed, by what carries its cause (`cause_kind`). -/
inductive Replay
  /-- A TCP segment: TCP's in-order frontier, which merges buffered segments. -/
  | tcp
  /-- A RoCE packet of a queue pair with this MTU: the Go-back-N frontier. -/
  | goBackN (mtu : Nat)
  /-- A stage notify delivers its entire chunk at once. -/
  | whole

/-- A RoCE predecessor may belong to a different collective with a different MTU.
Use its own row whenever logged. For an unlogged external predecessor,
PSN zero fixes its packet size (or its entire payload for a single packet).
Unlogged sends in the same group still use its fabric MTU when known. -/
def replayOf (fabricMtu : Option Nat) (source : Nat → Option Row)
    (entryMtu : Nat → Option Nat) (row : Row) : Replay :=
  match row.causeKind with
  | .notify => .whole
  | .roce =>
    let fallback := if row.stageKind == .notify then fabricMtu.getD 0 else row.packetSizeBytes
    let packet := (source row.causeFlowId).map (·.packetSizeBytes)
    let inferred := entryMtu row.causeFlowId
    let entry :=
      if isRoot row || row.algorithm == some .treeAllReduce then inferred
      else if row.algorithm.any (·.isExchange) || row.algorithm == some .broadcast then
        fabricMtu <|> inferred
      else none
    .goBackN ((packet <|> entry).getD fallback)
  | _ => .tcp

/-- Each inbound RoCE row must describe the predecessor's data packet at its PSN.
`Collective.goBackNFrontier` advances by the packet size only at the next expected PSN,
as in `Roce.onData`. A duplicate or out-of-order packet advances nothing. Apply the
same increment to `delivered`, the sum of all predecessor frontiers for the stage. -/
def checkGoBackN (mtu frontier delivered : Nat) (row : Row) : Except String Unit := do
  require row.srcLine
    (Collective.roceSegment mtu row.causeTotalBytes row.segmentSequence row.segmentBytes)
    "inbound RoCE packet is not the predecessor queue pair's packet at its PSN"
  let after := Collective.goBackNFrontier frontier row.segmentSequence row.segmentBytes
  require row.srcLine
    (row.beforeInboundBytes = delivered && row.afterInboundBytes = delivered + (after - frontier) &&
      row.arrivalBytes = after - frontier)
    "inbound progress does not match the receiver's Go-back-N frontier"

/-- Every segment of a pending inbound predecessor is certified in order, so each predecessor's
frontier at the receiving stage can be replayed from its segments: the Go-back-N frontier for RoCE
packets, TCP's in-order frontier (which merges out-of-order segments) otherwise. A row's frontier
advance is its predecessor's, and the stage's before and after byte counts are the sum of its
predecessors' frontiers before and after. One pass in canonical order keeps each (stage, cause)
`Frontier` and each stage's sum, checks the row against them, and then adds the row's segment. -/
def checkInboundReplay (index : LookupIndex) (silent : Std.HashSet Nat) (rows : List Row) :
    Except String Unit := do
  -- Collect PSN zero before replay in case a later packet arrived first.
  let mut fabric : Std.HashMap GroupId Nat := ∅
  let mut entryMtu : Std.HashMap Nat Nat := ∅
  for row in rows do
    if row.stageKind = .roce then
      fabric := insertFirst fabric (groupId row) row.packetSizeBytes
    if row.cause == .inboundArrival && row.segmentSequence == 0 && silent.contains row.causeFlowId then
      entryMtu := insertFirst entryMtu row.causeFlowId row.segmentBytes
  let mut replays : Std.HashMap (Nat × Nat) Frontier := ∅
  let mut delivered : Std.HashMap Nat Nat := ∅
  for row in rows do
    if row.cause = .inboundArrival then
      let key := (row.flowId, row.causeFlowId)
      let state := replays.getD key {}
      let sum := delivered.getD row.flowId 0
      match replayOf (fabric.get? (groupId row)) index.byFlow.get? entryMtu.get? row with
      | .whole =>
          require row.srcLine
            (row.segmentSequence = 0 && row.segmentBytes = row.causeTotalBytes &&
              state.frontier = 0 && row.arrivalBytes = row.segmentBytes &&
              row.beforeInboundBytes = sum && row.afterInboundBytes = sum + row.arrivalBytes)
            "inbound stage notify does not deliver its whole chunk at once"
          replays := replays.insert key { frontier := row.segmentBytes }
          delivered := delivered.insert row.flowId (sum + row.segmentBytes)
      | .goBackN mtu =>
          checkGoBackN mtu state.frontier sum row
          let after := Collective.goBackNFrontier state.frontier row.segmentSequence row.segmentBytes
          replays := replays.insert key { frontier := after }
          delivered := delivered.insert row.flowId (sum + (after - state.frontier))
      | .tcp =>
          let next := state.add (segmentOf row)
          let advance := next.frontier - state.frontier
          require row.srcLine
            (row.beforeInboundBytes = sum && row.afterInboundBytes = sum + advance &&
              row.arrivalBytes = advance)
            "inbound progress does not match the receiver frontier replayed from the certified segments"
          replays := replays.insert key next
          delivered := delivered.insert row.flowId (sum + advance)

/-- Whether a local completion is caused by a timer: a compute stage's interval or a stage
notify's lead (`Row.timerCause`). Every other local cause is a transport stage's completing ACK
(TCP, or a RoCE ACK: a NACK never completes, since it acknowledges the receiver's frontier below
the chunk). `checkCauseTotal` binds the cause's kind and total to the cause stage. -/
def causeIsTimer (row : Row) : Bool :=
  row.timerCause

/-- The byte total of a transport local predecessor: from the ring recurrence for a ring stage's
previous step (`EqualRemainderLast`), its own size under `UniformFloor` (every message of a ring
is one size), or the cause's stated total, bound to the cause stage by `checkCauseTotal`. -/
def localPredecessorTotal (row : Row) : Option Nat :=
  match row.stageKind, row.algorithm, row.collectivePhase with
  | .tcp, some algorithm, some phase | .roce, some algorithm, some phase
  | .notify, some algorithm, some phase =>
      if isRoot row || algorithm == .treeAllReduce then some row.causeTotalBytes
      else if algorithm.isExchange then some row.inboundPredecessorBytes
      else if row.chunkPolicy = some .equalRemainderLast then
        let position := localPredecessorPosition row phase
        let owner :=
          Collective.stageOwner algorithm position.phase row.groupSize position.rank position.step
        some (Collective.chunkBounds row.declaredTotalBytes row.groupSize owner).2
      else some row.chunkBytes
  | _, _, _ => some row.causeTotalBytes

/-- Binds a local completion to the event that caused it.

A compute timer completes its successor exactly at arm time + duration; a logged compute
predecessor was armed at its release, an unlogged one (a root) at time zero. A stage notify
completes its sender's successor when its lead's timer fires: arm time + lead, a logged notify
armed at its release (an unlogged root notify starts with its collective, whose start the
certificate does not name). A transport
predecessor (TCP, or a RoCE queue pair) completes at the first ACK whose acknowledgment reaches its
byte total: the row names that
acknowledgment, which must equal the predecessor's total; the answered segment was sent after the
predecessor's release; and the ACK arrives after the receiver's frontier completed and no sooner
than the segment's send time plus the unloaded round trip of the segment and the ACK. -/
def checkLocalSignal (index : LookupIndex) (row : Row) : Except String Unit := do
  if row.cause = .localCompletion then
    let released? := index.activatedByFlow.get? row.causeFlowId
    if causeIsTimer row then
      require row.srcLine
        (row.ackNumber = 0 && row.causeDelayNs > 0 &&
          row.key.timeNs = row.causeOriginNs + row.causeDelayNs)
        "compute timer completion does not occur at arm time plus duration"
      match released? with
      | some predecessor =>
          require row.srcLine
            (row.causeOriginNs = predecessor.key.timeNs &&
              (predecessor.stageKind = .compute && row.causeDelayNs = predecessor.durationNs ||
                predecessor.stageKind = .notify && row.causeDelayNs = predecessor.intervalNs))
            "compute timer completion does not match its predecessor's release and duration"
      | none =>
          require row.srcLine (row.causeKind = .notify || row.causeOriginNs = 0)
            "an unlogged root compute stage is armed at time zero"
    else
      let total ← requireSome row.srcLine "local predecessor byte total"
        (localPredecessorTotal row)
      require row.srcLine (row.ackNumber = total)
        "completing acknowledgment does not reach exactly the local predecessor's byte total"
      match released? with
      | some predecessor =>
          require row.srcLine (row.causeOriginNs ≥ predecessor.key.timeNs)
            "acknowledged segment was sent before its stage was released"
      | none => pure ()
      match index.delivered.get? row.causeFlowId with
      | some delivered =>
          require row.srcLine (compositeLT delivered row && delivered.key.timeNs < row.key.timeNs)
            "local completion precedes its predecessor's delivery at the receiver"
      | none => pure ()
      require row.srcLine
        (row.causeDelayNs > 0 && row.key.timeNs ≥ row.causeOriginNs + row.causeDelayNs)
        "local completion precedes the earliest return of the completing acknowledgment"

/-- Exactly the rows caused by stage notifies name a `cause_collective_id`. A delivery
occurs at `cause_origin_ns + cause_delay_ns` with positive delay. When the release is
logged, the collective, release time and delay must match its collective ID, event time
and `duration_ns`. For ungated roots, `checkUnloggedNotifyOrigins` checks the origin. -/
def checkNotifyDelivery (index : LookupIndex) (row : Row) : Except String Unit := do
  require row.srcLine ((row.causeKind = .notify) = row.causeCollectiveId.isSome)
    "cause collective is not named exactly for a stage notify cause"
  if row.causeKind = .notify then
    let release? := index.activatedByFlow.get? row.causeFlowId
    if let some release := release? then
      require row.srcLine
        (release.stageKind = .notify && row.causeCollectiveId = some release.collectiveId)
        "stage notify cause names another collective"
    if row.cause = .inboundArrival then
      require row.srcLine
        (row.causeDelayNs > 0 && row.key.timeNs = row.causeOriginNs + row.causeDelayNs)
        "stage notify delivery does not occur at its origin plus its delay"
      if let some release := release? then
        require row.srcLine
          (row.causeOriginNs = release.key.timeNs && row.causeDelayNs = release.durationNs)
          "stage notify delivery does not name its release and delay"

/-- All rows caused by the same notify flow must name the same collective, even when
the notify has no logged release. -/
def checkNotifyCauseLabels (rows : List Row) : Except String Unit := do
  let mut labels : Std.HashMap Nat (Option Nat) := ∅
  for row in rows do
    if row.causeKind = .notify then
      match labels.get? row.causeFlowId with
      | some label =>
          require row.srcLine (row.causeCollectiveId = label)
            "the rows a stage notify causes name different collectives"
      | none => labels := labels.insert row.causeFlowId row.causeCollectiveId

/-- An unlogged stage notify is an ungated root: it starts with its collective, at the collective's
initial delay, which the certificate does not name. Every row such a notify causes names that
start as its origin (its sender's timer completion, as for any timer, and its delivery), so all
the rows the unlogged notifies of one collective cause share one origin. -/
def checkUnloggedNotifyOrigins (index : LookupIndex) (rows : List Row) : Except String Unit := do
  let mut origins : Std.HashMap Nat Nat := ∅
  for row in rows do
    if row.causeKind = .notify && !index.activatedByFlow.contains row.causeFlowId then
      if let some collective := row.causeCollectiveId then
        match origins.get? collective with
        | some origin =>
            require row.srcLine (row.causeOriginNs = origin)
              "unlogged stage notifies of one collective do not share one origin"
        | none => origins := origins.insert collective row.causeOriginNs

/-- TCP and RoCE rows share the packet size within their group and carrier.
Compute rows share it only for inbound RoCE data. A notify records the size of its own
message. The pacing interval belongs to one queue pair, whose path can add header bytes
per hop, so `sameStageConfig` fixes it per stage. -/
def Row.sharesTransport (row : Row) : Bool :=
  row.stageKind = .tcp || row.stageKind = .roce ||
    row.stageKind = .compute && row.packetSizeBytes > 0

def sameStageConfig (first second : Row) : Bool :=
  first.nodeId = second.nodeId && first.flowId = second.flowId &&
    first.packetSizeBytes = second.packetSizeBytes && first.intervalNs = second.intervalNs &&
    first.durationNs = second.durationNs &&
    first.chunkOffsetBytes = second.chunkOffsetBytes &&
    first.chunkBytes = second.chunkBytes &&
    first.localPredecessors = second.localPredecessors &&
    first.inboundPredecessors = second.inboundPredecessors &&
    first.localRequired = second.localRequired &&
    first.inboundPredecessorBytes = second.inboundPredecessorBytes &&
    first.targetNode = second.targetNode

/-- Every logged stage's local predecessor carries bytes or time, so the local prerequisite starts
incomplete unless there is none (a Send/Recv's receiver); so does the inbound prerequisite. -/
def checkInitialState (row : Row) : Except String Unit := do
  require row.srcLine (row.beforeLocalComplete = row.localPredecessors.isEmpty)
    "first local prerequisite state is not initial"
  require row.srcLine
    (row.beforeInboundComplete = row.inboundPredecessors.isEmpty &&
      row.beforeInboundBytes = 0 && row.beforeLocalCompleted = 0)
    "first inbound prerequisite state is not initial"

/-- What `checkContinuity` keeps of the rows before the current one (canonical positions count from
zero). -/
structure ContinuityState where
  /-- The most recent row of each group. -/
  lastOfGroup : Std.HashMap GroupId Row := ∅
  /-- The most recent row of each group and carrier that shares one transport (`sharesTransport`). -/
  lastTransportOfGroup : Std.HashMap (GroupId × Collective.StageKind) Row := ∅
  /-- For each (group, rank): the node of its rows and the position of the most recent one. -/
  rankNode : Std.HashMap (GroupId × Nat) (Nat × Nat) := ∅
  /-- For each (group, node): the rank of its rows and the position of the most recent one. -/
  nodeRank : Std.HashMap (GroupId × Nat) (Nat × Nat) := ∅
  /-- For each flow: the stage of its rows and the position of the most recent one. -/
  flowStage : Std.HashMap Nat (StageId × Nat) := ∅
  /-- The most recent row of each stage. -/
  lastOfStage : Std.HashMap StageId Row := ∅
  /-- The stages with an activated row. -/
  activated : Std.HashSet StageId := ∅

/-- The position of the most recent earlier row that breaks the group's rank-to-node mapping
against `row`, if any. -/
def ContinuityState.rankNodeBreak (state : ContinuityState) (row : Row) : Option Nat :=
  let byRank := match state.rankNode.get? (groupId row, row.rank) with
    | some (node, position) => if node = row.nodeId then none else some position
    | none => none
  let byNode := match state.nodeRank.get? (groupId row, row.nodeId) with
    | some (rank, position) => if rank = row.rank then none else some position
    | none => none
  match byRank, byNode with
  | some first, some second => some (max first second)
  | some first, none | none, some first => some first
  | none, none => none

/-- The position of the most recent earlier row of `row`'s flow at another stage, if any. -/
def ContinuityState.flowBreak (state : ContinuityState) (row : Row) : Option Nat :=
  match state.flowStage.get? row.flowId with
  | some (stage, position) => if stage = stageId row then none else some position
  | none => none

/-- Each row continues its group and its stage, in one pass in canonical order.

The reference checker scans earlier rows newest first. For each row it checks the group's
rank-to-node mapping before the flow's stage. The most recent conflict therefore determines
the first error, with the mapping error taking precedence on a tie.
The keyed checker finds the same row. When the pass reaches a row,
every pair of earlier rows obeys both rules (else the pass would have stopped at the later of the
two), so all earlier rows of one (group, rank) share a node, all earlier rows of one (group, node)
share a rank, and all earlier rows of one flow share a stage. The earlier rows that break the
mapping against `row` are then exactly the rows of `(group, row.rank)` when their node differs and
the rows of `(group, row.nodeId)` when their rank differs, and those that break the flow rule are
all rows of the flow when their stage differs; the most recent of each set is the stored position.
The other requirements read only the most recent row of the group or stage, or whether the stage
has activated, which the state keeps exactly. -/
def checkContinuity (rows : List Row) : Except String Unit := do
  let mut state : ContinuityState := {}
  let mut position := 0
  for row in rows do
    let group := groupId row
    let stage := stageId row
    match state.lastOfGroup.get? group with
    | none => pure ()
    | some prior =>
        require row.srcLine (sameGroupConfig prior row)
          s!"collective configuration discontinuity for collective_id={row.collectiveId}"
    let transportKey := (group, row.stageKind)
    if row.sharesTransport then
      if let some prior := state.lastTransportOfGroup.get? transportKey then
        require row.srcLine (prior.packetSizeBytes = row.packetSizeBytes)
          s!"collective configuration discontinuity for collective_id={row.collectiveId}"
    match state.rankNodeBreak row, state.flowBreak row with
    | some mapping, some flow =>
        if mapping ≥ flow then
          require row.srcLine false "collective rank-to-node mapping is inconsistent"
        else
          require row.srcLine false "collective flow identity changed stage position"
    | some _, none => require row.srcLine false "collective rank-to-node mapping is inconsistent"
    | none, some _ => require row.srcLine false "collective flow identity changed stage position"
    | none, none => pure ()
    match state.lastOfStage.get? stage with
    | none => checkInitialState row
    | some prior =>
        require row.srcLine (sameStageConfig prior row)
          "collective stage configuration changed during progress"
        require row.srcLine
          (row.beforeLocalComplete = prior.afterLocalComplete &&
            row.beforeLocalCompleted = prior.afterLocalCompleted &&
            row.beforeInboundComplete = prior.afterInboundComplete &&
            row.beforeInboundBytes = prior.afterInboundBytes)
          "collective stage before-state does not continue the prior after-state"
    require row.srcLine (!(state.activated.contains stage && row.activated))
      "collective stage activated more than once"
    state :=
      { lastOfGroup := state.lastOfGroup.insert group row
        lastTransportOfGroup :=
          if row.sharesTransport then state.lastTransportOfGroup.insert transportKey row
          else state.lastTransportOfGroup
        rankNode := state.rankNode.insert (group, row.rank) (row.nodeId, position)
        nodeRank := state.nodeRank.insert (group, row.nodeId) (row.rank, position)
        flowStage := state.flowStage.insert row.flowId (stage, position)
        lastOfStage := state.lastOfStage.insert stage row
        activated := if row.activated then state.activated.insert stage else state.activated }
    position := position + 1

/-- What coverage needs of one group: its distinct stages, its activated rows, whether a root is
logged, and its ring channels. -/
structure GroupTally where
  stages : Nat := 0
  activated : Nat := 0
  roots : Nat := 0
  channels : Nat := 0

/-- The per-group tallies, each stage's last row, and each stage's distinct inbound causes with
their summed totals, built in one pass (linear in the trace). -/
structure CoverageIndex where
  groups : Std.HashMap GroupId GroupTally := ∅
  finals : Std.HashMap StageId Row := ∅
  causes : Std.HashSet (StageId × Nat) := ∅
  causeCounts : Std.HashMap StageId Nat := ∅
  causeTotals : Std.HashMap StageId Nat := ∅
  /-- Each seeded all-to-all's re-derived matrix (row-major bytes and its nonzero pairs), from its
  first row's parameters (`sameGroupConfig` makes them every row's); `none` when the parameters
  derive no matrix. -/
  matrices : Std.HashMap GroupId (Option (Array Nat × Nat)) := ∅

/-- The re-derived matrix of a seeded row's group and its pairs of nonzero bytes. -/
def seededMatrixOf (row : Row) : Option (Array Nat × Nat) := do
  let params ← row.seededMatrix
  let matrix ← Collective.SeededMatrix.bytes params row.groupSize
  pure (matrix, (matrix.toList.filter (· > 0)).length)

def coverageIndex (rows : List Row) : CoverageIndex := Id.run do
  let mut index : CoverageIndex := {}
  for row in rows do
    let stage := stageId row
    let tally := index.groups.getD (groupId row) {}
    let newStage := !index.finals.contains stage
    index :=
      { index with
        groups := index.groups.insert (groupId row)
          { stages := tally.stages + (if newStage then 1 else 0)
            activated := tally.activated + (if row.activated then 1 else 0)
            roots := tally.roots + (if newStage && isRoot row then 1 else 0)
            channels := max tally.channels (row.channel + 1) }
        -- Rows are canonical, so the last insertion is the stage's final row.
        finals := index.finals.insert stage row }
    if row.chunkPolicy = some .seeded && !index.matrices.contains (groupId row) then
      index := { index with matrices := index.matrices.insert (groupId row) (seededMatrixOf row) }
    if row.cause = .inboundArrival && !index.causes.contains (stage, row.causeFlowId) then
      index :=
        { index with
          causes := index.causes.insert (stage, row.causeFlowId)
          causeCounts := index.causeCounts.insert stage (index.causeCounts.getD stage 0 + 1)
          causeTotals :=
            index.causeTotals.insert stage (index.causeTotals.getD stage 0 + row.causeTotalBytes) }
  pure index

/-- A complete trace releases every logged stage exactly once and leaves it complete, each
inbound predecessor having delivered its whole total. A transport collective logs its non-root
stages, plus its roots when compute stages gate them; a compute group logs one stage per rank. The
group's stage count in the image agrees with its algorithm; a seeded all-to-all's is its matrix's
nonzero pairs, re-derived from the parameters the rows name (its roots are all gated, so it logs
each), and each pair carries exactly its matrix entry's bytes. A
channel's messages are `UniformFloor` over the collective's channels, at their owner's slot. The
group tallies are computed once, so the check is linear; each row is checked in canonical order,
as by a per-row scan of its group. -/
def checkCoverage (rows : List Row) : Except String Unit := do
  let index := coverageIndex rows
  for row in rows do
    let tally := index.groups.getD (groupId row) {}
    let seeded := row.chunkPolicy = some .seeded
    let mut pairs := 0
    if seeded then
      let (matrix, nonzero) ← requireSome row.srcLine "a matrix derived from the seeded parameters"
        (index.matrices.getD (groupId row) none)
      pairs := nonzero
      let n := row.groupSize
      require row.srcLine
        (row.chunkBytes > 0 &&
          matrix.getD (row.rank * n + (row.rank + row.step) % n) 0 = row.chunkBytes)
        "seeded all-to-all pair does not carry its matrix's bytes"
    let expected :=
      match row.stageKind, row.algorithm with
      | .tcp, some algorithm | .roce, some algorithm | .notify, some algorithm =>
          if seeded then pairs
          -- checkExchanges identifies the ungated leaves absent from a complete log.
          else if algorithm == .treeAllReduce then tally.stages
          else if algorithm == .nvlsAllReduce then row.groupStages / 2 + tally.roots
          -- A sparse predecessor can leave only some of the first exchanges ungated.
          else if algorithm == .hierarchicalAllReduce then
            row.hierarchy.count - row.groupSize + tally.roots
          else if algorithm.isRecursive then
            Collective.Recursive.count algorithm row.groupSize - row.groupSize + tally.roots
          else Collective.expectedActivationCountOf algorithm row.groupSize tally.channels
            (tally.roots > 0)
      | _, _ => row.groupSize
    let imageStages :=
      match row.stageKind, row.algorithm with
      | .tcp, some algorithm | .roce, some algorithm | .notify, some algorithm =>
          if seeded then pairs
          else if algorithm == .hierarchicalAllReduce then row.hierarchy.count
          else if algorithm == .nvlsAllReduce then row.groupStages
          else Collective.expectedActivationCountOf algorithm row.groupSize tally.channels true
      | _, _ => row.groupSize
    require row.srcLine (row.groupStages = imageStages)
      s!"collective stage count disagrees with its algorithm for collective_id={row.collectiveId}"
    require row.srcLine (tally.stages = expected)
      s!"incomplete collective progress coverage for collective_id={row.collectiveId}: expected {expected}, found {tally.stages}"
    if let (some algorithm, some .channels) := (row.algorithm, row.channelPolicy) then
      let bytes := Collective.uniformFloorBytes algorithm row.declaredTotalBytes row.groupSize
        tally.channels
      let slot := row.chunkOffsetBytes / max bytes 1
      require row.srcLine
        (row.chunkBytes = bytes && row.chunkOffsetBytes % max bytes 1 = 0 &&
          slot % tally.channels = row.channel && slot < row.groupSize * tally.channels)
        "collective chunk does not match its chunk policy"
    let final ← requireSome row.srcLine "final collective stage progress"
      (index.finals.get? (stageId row))
    require row.srcLine
      (final.afterLocalComplete && final.afterInboundComplete &&
        inboundDone final final.afterInboundBytes)
      "collective stage final prerequisite state is incomplete"
    if !row.inboundPredecessors.isEmpty then
      require row.srcLine
        (index.causeCounts.getD (stageId row) 0 = row.inboundPredecessors.length &&
          index.causeTotals.getD (stageId row) 0 = row.inboundPredecessorBytes)
        "a stage's inbound predecessors do not deliver its inbound requirement"
    require row.srcLine (tally.activated = expected)
      s!"incomplete collective activation coverage for collective_id={row.collectiveId}: expected {expected}, found {tally.activated}"

/-- A stage's delivery host (`target_node`) is its target rank's host whenever that rank has a
logged row: a ring's next rank, an all-to-all pair's target, a Send/Recv's receiver (which never
has one: its message is the collective's one stage, so its host is the recorded one). -/
def checkTargetNodes (index : LookupIndex) (row : Row) : Except String Unit := do
  if let some target := targetRank row then
    if let some node := index.rankNode.get? (groupId row, target) then
      require row.srcLine (row.targetNode = node)
        "a stage's delivery host is not its target rank's host"

/-- Collect one delivery host per cause flow. It must match `target_node` when the
flow logs its own rows. For an ungated root, the rows it causes at sender and receiver
are the only record of its delivery host. -/
def checkCauseTargets (index : LookupIndex) (rows : List Row) :
    Except String (Std.HashMap Nat Nat) := do
  let mut hosts : Std.HashMap Nat Nat := ∅
  for row in rows do
    if let some cause := index.byFlow.get? row.causeFlowId then
      require row.srcLine (row.causeTargetNode = cause.targetNode)
        "a row's cause delivery host is not its cause's recorded host"
    match hosts.get? row.causeFlowId with
    | some node =>
        require row.srcLine (node = row.causeTargetNode)
          "the rows a cause produces name different delivery hosts"
    | none => hosts := hosts.insert row.causeFlowId row.causeTargetNode
  pure hosts

/-- Every stage naming a flow as an inbound predecessor runs on its delivery host.
Use the flow's own `target_node` when available, then the host from `checkCauseTargets`.
If neither is recorded, all references must still agree with the first naming row. -/
def checkInboundDeliveryHosts (index : LookupIndex) (causeHosts : Std.HashMap Nat Nat)
    (rows : List Row) : Except String Unit := do
  let mut hosts : Std.HashMap Nat Nat := ∅
  for row in rows do
    for flow in row.inboundPredecessors do
      let recorded := match index.byFlow.get? flow with
        | some predecessor => some predecessor.targetNode
        | none => causeHosts.get? flow
      if let some node := recorded then
        require row.srcLine (node = row.nodeId)
          "an inbound predecessor is not delivered to the stage's host"
      match hosts.get? flow with
      | some node =>
          require row.srcLine (node = row.nodeId)
            "an inbound predecessor is delivered to more than one host"
      | none => hosts := hosts.insert flow row.nodeId

/-- One dispatched event runs on a single host for a single cause flow. -/
def checkEventTriggers : List Row → Except String Unit
  | [] => pure ()
  | first :: rest =>
      let rec go (previous : Row) : List Row → Except String Unit
        | [] => pure ()
        | row :: tail => do
            if previous.key = row.key then
              require row.srcLine
                (row.nodeId = previous.nodeId && row.cause = previous.cause &&
                  row.causeFlowId = previous.causeFlowId)
                "same event key credited different hosts or causes"
            go row tail
      go first rest

/-- Each local predecessor of a join may credit a stage at most once. -/
def checkLocalCredits (rows : List Row) : Except String Unit := do
  let mut credited : Std.HashSet (StageId × Nat) := ∅
  for row in rows do
    if row.cause = .localCompletion then
      let key := (stageId row, row.causeFlowId)
      require row.srcLine (!credited.contains key)
        "local predecessor credited a collective stage more than once"
      credited := credited.insert key

/-- An ungated leaf reduction has no progress row. Its ACK is still an exit wait.
Record both roles from the reconstructed edges, including these silent leaves. -/
private structure ExchangeExits where
  -- Flow to collective and the hosts that may use its ACK and delivery as exit waits.
  roles : Std.HashMap Nat (Nat × Option Nat × Option Nat) := ∅
  counts : Std.HashMap (Nat × Nat) Nat := ∅
  -- RoCE sends whose MTU is absent from the release rows.
  silent : Std.HashSet Nat := ∅

/-- Every broadcast is gated, either by a reduction at the root or by delivery
from a parent. The first broadcast thus locates the group's whole flow interval.
A channel-zero broadcast via notify marks exactly a rank inside a local chain.
Only the full witness can bind these boundaries to the declared physical servers. -/
private def checkTreeGroup (index : LookupIndex) (sample : Row) (members : List Row)
    (exits : ExchangeExits) : Except String ExchangeExits := do
  let n := sample.groupSize
  let half := sample.groupStages / 2
  let channels := half / (n - 1)
  -- Bound reconstruction by observed stages before allocating by rank or channel.
  require sample.srcLine (half ≤ members.length) "missing tree broadcasts"
  let mut firstDown := Collective.maxU64 + 1
  let mut starts := Array.replicate n true
  let mut hosts : Std.HashMap Nat Nat := ∅
  let mut seen : Std.HashSet Nat := ∅
  let mut transport : Option Collective.StageKind := none
  for row in members do
    let dst := (row.rank + row.step) % n
    for (rank, host) in [(row.rank, row.nodeId), (dst, row.targetNode)] do
      if let some known := hosts.get? rank then
        require row.srcLine (known == host) "tree rank names different hosts"
      else
        require row.srcLine (!seen.contains host) "tree ranks share a host"
        hosts := hosts.insert rank host
        seen := seen.insert host
    if row.stageKind != .notify then
      require row.srcLine (transport.all (· == row.stageKind)) "tree mixes transports"
      transport := some row.stageKind
    if row.collectivePhase == some .broadcast then
      firstDown := min firstDown row.flowId
      if row.channel == 0 && row.stageKind == .notify then
        require row.srcLine (dst == row.rank + 1) "tree notify is not a local chain edge"
        starts := starts.set! dst false
  require sample.srcLine (hosts.size == n && firstDown ≥ half &&
    firstDown + half ≤ Collective.maxU64 + 1) "incomplete tree host or broadcast coverage"
  let base := firstDown - half
  let own := fun id => base ≤ id && id < firstDown + half
  let tree := Collective.Tree.build starts channels
  let order := tree.order n
  let mut ids : Std.HashMap Collective.Tree.Edge Nat := ∅
  for edge in order, i in [0:order.size] do
    ids := ids.insert edge (base + i)
  let mut entries : Std.HashMap Nat (List Nat × List Nat × Nat) := ∅
  let mut logged := 0
  let mut exits := exits
  for edge in order, i in [0:order.size] do
    let flow := base + i
    let up := edge.phase == .reduce
    let child := if up then edge.source else edge.target
    let kind := if starts[child]! then transport.getD .tcp else .notify
    let bytes := (Collective.chunkBounds sample.declaredTotalBytes channels edge.channel).2
    let (entry, waits) := tree.waits edge
    if up then
      -- Even an unlogged reduction must appear as a delivery to its parent.
      let delivered ← requireSome sample.srcLine "tree reduction delivery" (index.delivered.get? flow)
      require delivered.srcLine (delivered.causeKind == kind.carrier &&
        delivered.causeTotalBytes == bytes &&
        (kind != .notify || delivered.causeCollectiveId == some sample.collectiveId))
        "tree reduction carrier, group or size mismatch"
    let mut gate : List Nat × List Nat × Nat := ([], [], 0)
    if let some row := index.byFlow.get? flow then
      logged := logged + 1
      require row.srcLine (sameGroup sample row && row.stageKind == kind &&
        row.collectivePhase == some edge.phase && row.channel == edge.channel &&
        row.rank == edge.source && row.step == edge.step n)
        "tree stage disagrees with its canonical edge"
      let expected := (waits.map fun w => ids.getD w (Collective.maxU64 + 1)).mergeSort (· ≤ ·)
      let (inside, outside) := row.inboundPredecessors.partition own
      let need := bytes * waits.length
      require row.srcLine (inside == expected && row.localPredecessors.all (fun id => !own id) &&
        row.inboundPredecessorBytes ≥ need) "tree stage does not wait for its exact input edges"
      let extra := row.inboundPredecessorBytes - need
      gate := (row.localPredecessors, outside, extra)
      if entry then
        checkEntryPredecessors index.entryLookups
          { row with inboundPredecessors := outside, inboundPredecessorBytes := extra }
        for prev in outside do
          if !index.byFlow.contains prev && index.causeKinds.get? prev == some .roce then
            exits := { exits with silent := exits.silent.insert prev }
      else
        require row.srcLine (gate == ([], [], 0)) "tree relay has an extra predecessor"
    else
      require sample.srcLine (up && waits.isEmpty) "missing gated tree send"
    if entry then
      require sample.srcLine (entries.getD edge.source gate == gate)
        "tree sends at a rank disagree on their entry waits"
      entries := entries.insert edge.source gate
    let group := sample.collectiveId
    let src := hosts.getD edge.source 0
    let dst := if up then none else hosts.get? edge.target
    require sample.srcLine (!exits.roles.contains flow) "tree groups overlap"
    let mut counts := exits.counts
    for host in src :: dst.toList do
      counts := counts.insert (group, host) (counts.getD (group, host) 0 + 1)
    exits := { exits with roles := exits.roles.insert flow (group, some src, dst), counts }
  require sample.srcLine (logged == members.length) "unexpected tree stage"
  return exits

/-- Rebuild each broadcast chain from hop numbers. An ungated root has no
row but its ID is the second hop's input. Two source ranks are then missing
per channel: root and terminal. Intersect the candidates across channels
and check the canonical ID with the terminal omitted. Only adjacent missing
ranks can remain indistinguishable without the declaration. -/
private def checkBroadcastGroup (index : LookupIndex) (localHosts : Std.HashMap Nat Nat)
    (sample : Row) (members : List Row) (exits : ExchangeExits) : Except String ExchangeExits := do
  let n := sample.groupSize
  let c := sample.groupStages / (n - 1)
  let gated := members.any isRoot
  require sample.srcLine (members.length + (if gated then 0 else c) == sample.groupStages)
    "incomplete broadcast"
  let mut base := Collective.maxU64 + 1
  let mut hops : Std.HashMap (Nat × Nat) Row := ∅
  let mut senders : Std.HashSet (Nat × Nat) := ∅
  let mut hosts : Std.HashMap Nat Nat := ∅
  let mut ranks : Std.HashMap Nat Nat := ∅
  for row in members do
    require row.srcLine (!hops.contains (row.channel, row.step) &&
      !senders.contains (row.channel, row.rank)) "repeated broadcast hop or sender"
    hops := hops.insert (row.channel, row.step) row
    senders := senders.insert (row.channel, row.rank)
    hosts := hosts.insert row.rank row.nodeId
    ranks := ranks.insert row.nodeId row.rank
    base := min base row.flowId
    if row.step == 2 then base := min base (row.inboundOne.getD row.flowId)
  let stop := base + sample.groupStages
  require sample.srcLine (stop ≤ Collective.maxU64 + 1) "broadcast flow range overflows"
  let mut roots := ((hops.get? (0, 1)).map (·.rank)).toList
  let mut absent : Array (List Nat) := #[]
  let mut rootHost := (hops.get? (0, 1)).map (·.nodeId)
  for k in [0:c] do
    let missing := (List.range n).filter fun r => !senders.contains (k, r)
    absent := absent.push missing
    if !gated then
      let some second := hops.get? (k, 2) | throw "missing broadcast relay"
      let some flow := second.inboundOne | throw "missing broadcast root ID"
      if k == 0 then roots := missing
      roots := roots.filter fun r =>
        let t := (missing.find? (· != r)).getD n
        missing.contains r && flow == base + Collective.Broadcast.ordinal n t k r
      rootHost := rootHost <|> localHosts.get? flow
  let root :: _ := roots | throw "inconsistent broadcast root"
  if let some host := rootHost then
    require sample.srcLine (ranks.getD host root == root) "broadcast root shares a host"
    ranks := ranks.insert host root
  let mut network : Option Collective.Carrier := none
  let mut exits := exits
  let gate := fun row : Row =>
    (row.localPredecessors, row.inboundPredecessors, row.inboundPredecessorBytes)
  for k in [0:c] do
    let some terminal := absent[k]!.find? (· != root) | throw "missing broadcast terminal"
    let mut previous := none
    for j in [1:n] do
      let atHop := hops.get? (k, j)
      let rank := (atHop.map (·.rank)).getD root
      let flow := base + Collective.Broadcast.ordinal n terminal k rank
      let src := (atHop.map (·.nodeId)) <|> rootHost
      let dst ← if j + 1 == n then do
          let some last := atHop | throw "missing broadcast terminal send"
          let h := last.targetNode
          require last.srcLine (hosts.getD terminal h == h && ranks.getD h terminal == terminal)
            "inconsistent broadcast terminal host"
          pure h
        else do
          let some next := hops.get? (k, j + 1) | throw "missing broadcast hop"
          pure next.nodeId
      if j + 1 == n then
        hosts := hosts.insert terminal dst
        ranks := ranks.insert dst terminal
      let mut carrier := Collective.Carrier.tcp
      if let some row := atHop then
        require row.srcLine (flow == row.flowId && row.targetNode == dst)
          "broadcast flow ID or target disagrees with its channel"
        require row.srcLine (Collective.Broadcast.matchesLog root rank base sample.groupStages
          row.chunkBytes ((hops.get? (0, 1)).map gate) previous (gate row))
          "broadcast gate or relay disagrees with its channel"
        if j == 1 then
          for prev in row.inboundPredecessors do
            if !index.byFlow.contains prev && index.causeKinds.get? prev == some .roce then
              exits := { exits with silent := exits.silent.insert prev }
        carrier := row.stageKind.carrier
      else
        require sample.srcLine (j == 1 && !gated && !index.byFlow.contains flow)
          "missing or overlapping broadcast send"
        let cause ← requireSome sample.srcLine "broadcast root delivery" (index.delivered.get? flow)
        require cause.srcLine (cause.causeKind != .compute &&
          (cause.causeKind != .notify || cause.causeCollectiveId == some sample.collectiveId))
          "invalid broadcast root carrier"
        carrier := cause.causeKind
        if carrier == .roce then exits := { exits with silent := exits.silent.insert flow }
      if carrier != .notify then
        require sample.srcLine (network.all (· == carrier)) "broadcast group mixes transports"
        network := some carrier
      previous := some flow
      require sample.srcLine (!exits.roles.contains flow) "overlapping broadcast groups"
      let group := sample.collectiveId
      let mut counts := exits.counts
      for h in dst :: src.toList do
        counts := counts.insert (group, h) (counts.getD (group, h) 0 + 1)
      exits := { exits with roles := exits.roles.insert flow (group, src, some dst), counts }
  return exits

/-- Every multicast is gated. The first one locates the whole group,
including any gathers with no progress row. The first head cycle and
stripe width suffice to reproduce all active intervals. Unused heads
and the physical rate are checked against the full declaration. -/
private def checkNvlsGroup (index : LookupIndex) (sample : Row) (members : List Row)
    (exits : ExchangeExits) : Except String ExchangeExits := do
  let n := sample.groupSize
  let k := sample.groupStages / (2 * (n - 1))
  let gid := sample.collectiveId
  require sample.srcLine (k * (n - 1) ≤ members.length) "missing NVLS multicast stages"
  let mut down := Collective.maxU64 + 1
  for row in members do
    if row.collectivePhase == some .broadcast then down := min down row.flowId
  let first ← requireSome sample.srcLine "first NVLS multicast" (index.byFlow.get? down)
  let base := down - k*n
  require first.srcLine (k*n ≤ down && base + k*(2*n-1) ≤ Collective.maxU64 + 1)
    "NVLS flow range exceeds u64"
  let mut hosts := Array.replicate n first.nodeId
  for i in [1:n] do
    let dst ← requireSome first.srcLine "NVLS recipient" (index.byFlow.get? (down+i-1))
    hosts := hosts.set! (Collective.Nvls.peer first.rank i) dst.targetNode
  let mut heads := #[]
  let mut seen : Std.HashSet Nat := ∅
  for j in [0:k] do
    let r ← requireSome first.srcLine "NVLS stripe" (index.byFlow.get? (down+j*(n-1)))
    if seen.contains r.rank then break
    heads := heads.push r.rank
    seen := seen.insert r.rank
  let p : Collective.Nvls.Layout := ⟨n, first.declaredTotalBytes, heads, first.chunkBytes,
    1, first.channel⟩
  require first.srcLine (p.fits && p.stripes == k && p.placed hosts &&
    Collective.Nvls.distinct hosts.toList ∅) "inconsistent NVLS heads, partition or placement"
  let mut exits := exits
  let mut logged := 0
  let mut entries : Std.HashMap Nat (Collective.Recursive.Waits Nat) := ∅
  let mut services : Std.HashMap Nat Nat := ∅
  let mut durations : Std.HashMap (Nat × Nat) Nat := ∅
  for s in p.stages do
    let j := s.stripe
    let h := p.head j
    let flow := base + p.ordinal s
    let rank := p.source s
    let src := hosts[rank]!
    let dst := hosts[p.target s]!
    let (off, bytes) := p.bounds j
    let fanout ← requireSome first.srcLine "NVLS multicast" (index.byFlow.get? (down+j*(n-1)))
    let delay := fanout.durationNs
    let mut entry : Collective.Recursive.Waits Nat := ([],[],0)
    if let some row := index.byFlow.get? flow then
      let actual := (row.localPredecessors, row.inboundPredecessors, row.inboundPredecessorBytes)
      entry ← requireSome row.srcLine "exact NVLS prerequisites" (p.entry? s base actual)
      require row.srcLine (row.nodeId == src && row.targetNode == dst)
        "NVLS stage disagrees with its rank"
      match s with
      | .timer _ =>
        let share := 1 + (k - 1 - j % heads.size) / heads.size
        require row.srcLine (row.isCompute && row.collectiveId == Collective.Nvls.timerId gid j &&
          row.groupSize == 1 && row.durationNs > 1 &&
          durations.getD (bytes,share) row.durationNs == row.durationNs)
          "NVLS head timer identity or duration mismatch"
        durations := durations.insert (bytes,share) row.durationNs
      | .gather _ r | .multicast _ r =>
        let ph := if s.entry then Collective.Phase.reduce else .broadcast
        require row.srcLine (sameGroup sample row && row.rank == rank &&
          row.collectivePhase == some ph && row.channel == p.width + j &&
          row.step == Collective.Nvls.step h r && row.chunkOffsetBytes == off &&
          row.chunkBytes == bytes && row.durationNs == delay && (s.entry || row.key == fanout.key) &&
          services.getD bytes delay == delay) "NVLS notification disagrees with its stripe"
        services := services.insert bytes delay
        logged := logged + 1
      if s.entry then
        checkEntryPredecessors index.entryLookups
          {row with inboundPredecessors := entry.2.1, inboundPredecessorBytes := entry.2.2}
        for id in entry.2.1 do
          if !index.byFlow.contains id && index.causeKinds.get? id == some .roce then
            exits := { exits with silent := exits.silent.insert id }
    else
      let .gather .. := s | throw "missing NVLS timer or result"
    if s.entry then
      require first.srcLine (entries.getD rank entry == entry)
        "NVLS stripes disagree on their rank's external entry"
      entries := entries.insert rank entry
    if let .gather .. := s then
      let arrived ← requireSome first.srcLine "NVLS input delivery" (index.delivered.get? flow)
      require arrived.srcLine (arrived.flowId == base + p.ordinal (.timer j) &&
        arrived.causeKind == .notify && arrived.causeCollectiveId == some gid &&
        arrived.causeTotalBytes == bytes && arrived.causeDelayNs == delay)
        "NVLS contribution did not reach the head at its service delay"
    require first.srcLine (!exits.roles.contains flow) "overlapping NVLS groups"
    let roles := if s.entry then (none,none) else (some src, some dst)
    exits := { exits with roles := exits.roles.insert flow (gid,roles) }
    if !s.entry then
      for node in [src,dst] do
        let counts := exits.counts
        exits := { exits with counts := counts.insert (gid,node) (counts.getD (gid,node) 0 + 1) }
  require first.srcLine (logged == members.length) "unexpected NVLS stage"
  return exits

/-- Every noninitial exchange logs its release. Even with absent first sends
there are at least as many logged stages as ranks, except for a single round
on two ranks. In that case one row already identifies both endpoints. -/
private def checkExchangeGroup (index : LookupIndex) (sample : Row) (members : List Row)
    (exits : ExchangeExits) : Except String ExchangeExits := do
  let some a := sample.algorithm | throw "missing exchange algorithm"
  let some ph := sample.collectivePhase | throw "missing exchange phase"
  let n := sample.groupSize
  let hierarchy := a == .hierarchicalAllReduce
  let p := sample.hierarchy
  let order := if hierarchy then p.stages else Collective.Recursive.stages a n
  let ordinal := if hierarchy then p.ordinal else fun e => e.ordinal a n
  let lastStep := if hierarchy then p.steps else n.log2
  let base := sample.flowId - ordinal ⟨ph, sample.rank, sample.step⟩
  let host := fun rank => index.rankNode.getD (groupId sample, rank) sample.targetNode
  if hierarchy then
    -- Rail GPU hosts occupy node IDs 0 .. gpus-1. At least the last gather
    -- logs a send from every rank, even with missing first sends.
    let hosts := (Array.range n).map host
    require sample.srcLine (p.placement hosts) "invalid hierarchical rail placement"
  let mut network : Option Collective.Carrier := none
  let mut exits := exits
  let mut logged := 0
  for e in order do
    let flow := base + ordinal e
    let src := host e.rank
    let dst := host (if hierarchy then p.target e else e.peer n)
    let last := e.phase == a.lastPhase && e.step == lastStep
    let mut carrier := none
    if let some row := index.byFlow.get? flow then
      require row.srcLine (sameGroup sample row && row.collectivePhase == some e.phase &&
        row.rank == e.rank && row.step == e.step && row.targetNode == dst)
        "exchange disagrees with its canonical position"
      logged := logged + 1
      carrier := some row.stageKind.carrier
      if isRoot row then
        for prev in row.inboundPredecessors do
          if !index.byFlow.contains prev && index.causeKinds.get? prev == some .roce then
            exits := { exits with silent := exits.silent.insert prev }
    else
      require sample.srcLine (e.phase == a.firstPhase && e.step == 1) "missing gated exchange"
      -- An unlogged first send is still a cause of the following round.
      if !last then
        let delivered ← requireSome sample.srcLine "exchange delivery" (index.delivered.get? flow)
        require delivered.srcLine (delivered.causeKind != .compute &&
          (!hierarchy || (delivered.causeKind == .notify) != p.rail e) &&
          (delivered.causeKind != .notify || delivered.causeCollectiveId == some sample.collectiveId))
          "invalid exchange predecessor carrier"
        carrier := some delivered.causeKind
        if delivered.causeKind == .roce then
          exits := { exits with silent := exits.silent.insert flow }
    if let some kind := carrier then
      if kind != .notify then
        require sample.srcLine (network.all (· == kind)) "exchange group mixes transports"
        network := some kind
    require sample.srcLine (!exits.roles.contains flow) "overlapping exchange groups"
    let roles := if last then (some src, some dst) else (none, none)
    exits := { exits with roles := exits.roles.insert flow (sample.collectiveId, roles) }
    if last then
      exits := { exits with counts := exits.counts.insert (sample.collectiveId, src) 2 }
  require sample.srcLine (logged == members.length) "unexpected exchange"
  return exits

/-- Reconstruct each exchange group once from its distinct logged sends. For a successor,
the sorted, distinct predecessors must cover all ACKs and result deliveries at
its host, including ACKs of unlogged sends. Return the unlogged external
RoCE senders whose MTU must come from their inbound packets. -/
def checkExchanges (index : LookupIndex) : Except String (Std.HashSet Nat) := do
  let mut groups : Std.HashMap Nat (List Row) := ∅
  let mut broadcast := false
  let mut timers : List Row := []
  for (_, row) in index.byFlow do
    if row.algorithm == some .broadcast then broadcast := true
    if row.isCompute && (Collective.Nvls.timerGroup row.collectiveId).isSome then
      timers := row :: timers
    if row.algorithm == some .treeAllReduce || row.algorithm == some .broadcast ||
        row.algorithm == some .nvlsAllReduce || row.algorithm.any (·.isExchange) then
      groups := groups.insert row.collectiveId (row :: groups.getD row.collectiveId [])
  if groups.isEmpty && timers.isEmpty then return ∅
  -- A successor may be the only row that identifies an ungated root's host.
  let mut localHosts : Std.HashMap Nat Nat := ∅
  if broadcast then
    for (_, row) in index.byFlow do
      for id in row.localPredecessors do
        if !index.byFlow.contains id then localHosts := localHosts.insert id row.nodeId
  let mut exits : ExchangeExits := {}
  let mut hasExchange := false
  for (_, members) in groups do
    let sample :: _ := members | continue
    if sample.algorithm == some .treeAllReduce then
      exits ← checkTreeGroup index sample members exits
    else if sample.algorithm == some .nvlsAllReduce then
      hasExchange := true
      exits ← checkNvlsGroup index sample members exits
    else if sample.algorithm == some .broadcast then
      hasExchange := true
      exits ← checkBroadcastGroup index localHosts sample members exits
    else
      hasExchange := true
      exits ← checkExchangeGroup index sample members exits
  for timer in timers do
    let group := Collective.Nvls.timerGroup timer.collectiveId
    require timer.srcLine ((exits.roles.get? timer.flowId).map Prod.fst == group)
      "orphan NVLS timer"
  for (_, row) in index.byFlow do
    let mut counts : Std.HashMap Nat Nat := ∅
    for (inbound, ids) in [(false, row.localPredecessors), (true, row.inboundPredecessors)] do
      for flow in ids do
        let some (group, src, dst) := exits.roles.get? flow | continue
        if row.isCompute then
          if Collective.Nvls.timerGroup row.collectiveId == some group then continue
        else if row.collectiveId == group then continue
        require row.srcLine ((if inbound then dst else src) == some row.nodeId)
          (if hasExchange then "exchange exit wait has the wrong role or host"
            else "tree exit wait has the wrong role or host")
        counts := counts.insert group (counts.getD group 0 + 1)
    for (group, count) in counts do
      require row.srcLine (count == exits.counts.getD (group, row.nodeId) 0)
        (if hasExchange then "incomplete exchange exit waits" else "incomplete tree exit waits")
  return exits.silent

def checkRows (rows : List Row) : Except String Unit := do
  require 1 (!rows.isEmpty) "empty collective activation trace"
  let canonical ← canonicalize rows
  checkOrdinals canonical
  checkContinuity canonical
  for row in canonical do checkRow row
  checkCoverage canonical
  let index := lookupIndex canonical
  let silent ← checkExchanges index
  checkChannelRings index canonical
  for row in canonical do checkTargetNodes index row
  let causeHosts ← checkCauseTargets index canonical
  checkInboundDeliveryHosts index causeHosts canonical
  for row in canonical do checkPredecessors index row
  checkInboundReplay index silent canonical
  for row in canonical do
    checkLocalSignal index row
    checkNotifyDelivery index row
  checkNotifyCauseLabels canonical
  checkUnloggedNotifyOrigins index canonical
  checkEventTriggers canonical
  checkLocalCredits canonical

end LeanGuard.Days.CollectiveEventLog
