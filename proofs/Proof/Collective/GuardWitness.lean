import Proof.Collective.GuardReplay
import Proof.Collective.Witness

/-!
# Kernel witness for the collective bridge

* `ring_replayed` runs the checker's own ring geometry on every ring of the CI capture
  ([Witness.lean](Witness.lean)), including a two-channel all-reduce, and obtains the lowered
  stages. `parsed_reads` shows that those declarations meet the premise of `ring_stage`.
* `rows_match` takes one released row per algorithm shape from the committed CI certificates in
  `lean/fixtures/days/protocols`, and shows that the log checker accepts it and that it matches the
  spec's stage. `rows_perturbed` moves each block by one byte, and the checker refuses it.
-/

namespace CollectiveGuardWitness

open CollectiveSpec CollectiveGuard LeanGuard.Days.CollectiveEventLog
open private GroupDecl GroupDecl.mk GroupKind GroupKind.collective GroupDecl.hosts
  GroupDecl.totalBytes GroupDecl.channels GroupDecl.positions GroupDecl.chunk
  GroupDecl.numChannels GroupDecl.prevRank GroupDecl.nextRank GroupDecl.ringChunk
  from LeanGuard.Days.CollectiveWitness

/-- A captured declaration as the checker's reader stores it. -/
def parsed (g : CollectiveWitness.Group) : GroupDecl :=
  GroupDecl.mk (line := 0) (kind := GroupKind.collective) (id := 0) («name» := none) (after := [])
    (hosts := Array.range g.n) (hostRank := ∅) (sinks := [])
    (channels := (g.channels.map List.toArray).toArray)
    (positions := (g.channels.map fun ring => (Array.range g.n).map fun r => ring.idxOf r).toArray)
    (algorithm := some (named (CollectiveWitness.algorithmOf g.algorithm)))
    (chunk := some (policy (CollectiveWitness.specOf g).chunk)) (transport := "tcp")
    (issue := none) (startNs := 0) (durationNs := 0) (totalBytes := g.total) (mtu := 1460)
    (seeded := none) (pairBytes := #[]) (tree := {}) (hierarchy := default) (broadcast := default)
    (nvls := default)

theorem parsed_reads (g : CollectiveWitness.Group) :
    Reads (parsed g) (CollectiveWitness.specOf g) where
  size := Array.size_range
  total := rfl
  chunk := rfl
  channels := by
    show ((g.channels.map List.toArray).toArray).toList.map Array.toList = g.channels
    simp [List.map_map, Function.comp_def]
  positions := by
    intro k ring h
    refine ⟨(Array.range g.n).map fun r => ring.idxOf r, ?_, fun r hr => ?_⟩
    · show ((g.channels.map fun ring => (Array.range g.n).map fun r => ring.idxOf r).toArray)[k]? = _
      have h : g.channels[k]? = some ring := h
      simp [h]
    · have hr : r < g.n := hr
      simp [Array.getD_eq_getD_getElem?, posOf, hr]
  bare := by
    intro h
    show ((g.channels.map fun ring => (Array.range g.n).map fun r => ring.idxOf r).toArray) = #[]
    have h : g.channels = [] := h
    rw [h]; rfl

/-- The checker's ring loop over a declaration, in its order, in the capture's columns. -/
def messages (g : GroupDecl) (a : Algorithm) (n : Nat) : List (List Nat) :=
  (List.range a.phases.length).flatMap fun i =>
    let ph := a.phases.getD i .allGather
    (List.range (GroupDecl.numChannels g)).flatMap fun k =>
      (List.range n).flatMap fun r =>
        (List.range' 1 (n - 1)).map fun s =>
          let block := GroupDecl.ringChunk g (named a) (phased ph) k r s
          let code := CollectiveWitness.phaseCode ph
          let before := if s > 1 then some (code, s - 1) else if i > 0 then some (0, n - 1) else none
          [code, k, r, s, GroupDecl.nextRank g k r, block.1, block.2] ++
          match before with
          | none => [0]
          | some (p, t) => [1, p, r, t, p, GroupDecl.prevRank g k r, t, block.2]

theorem ring_replayed : ∀ g ∈ CollectiveWitness.captured.groups,
    (CollectiveWitness.algorithmOf g.algorithm).phases ≠ [] →
      messages (parsed g) (CollectiveWitness.algorithmOf g.algorithm) g.n = g.stages := by
  decide +kernel

/-- `collective_ring_allreduce_executor_accept.csv`: the first AllGather step of a four-rank all-reduce, at the last rank. -/
def allReduceRow : Row :=
  { key := { timeNs := 548, phase := 0, originNode := 10, originSeq := 20 }, ordinal := 0,
    nodeId := 3, flowId := 21, cause := .localCompletion, causeFlowId := 11, arrivalBytes := 0,
    collectiveId := 0, algorithm := some .ringAllReduce, groupSize := 4,
    declaredTotalBytes := 10, rank := 3, collectivePhase := some .allGather, step := 1,
    chunkOffsetBytes := 0, chunkBytes := 2, packetSizeBytes := 3, intervalNs := 0,
    stopTimeNs := 100000, inboundPredecessorBytes := 2, beforeLocalComplete := false,
    beforeInboundComplete := true, beforeInboundBytes := 2, activated := true,
    afterLocalComplete := true, afterInboundComplete := true, afterInboundBytes := 2,
    afterPacketsEmitted := 1, afterBytesEmitted := 2, afterStatus := .blocked,
    afterNextTimeNs := 0, stageKind := .tcp, durationNs := 0, segmentSequence := 0,
    segmentBytes := 0, ackNumber := 2, causeOriginNs := 380, causeDelayNs := 168, channel := 0,
    chunkPolicy := some .equalRemainderLast, channelPolicy := some .ringNext,
    localPredecessors := [11], inboundPredecessors := [8], localRequired := 1,
    beforeLocalCompleted := 0, afterLocalCompleted := 1, causeTotalBytes := 2, groupStages := 24,
    seededMatrix := none, causeKind := .tcp, causeCollectiveId := none, targetNode := 0,
    causeTargetNode := 0, srcLine := 27 }

/-- `collective_operations_rs_uniform_floor_tcp_executor_accept.csv`: the second step of a `UniformFloor` ReduceScatter. -/
def scatterRow : Row :=
  { key := { timeNs := 7700, phase := 0, originNode := 4, originSeq := 29 }, ordinal := 0,
    nodeId := 0, flowId := 1, cause := .localCompletion, causeFlowId := 0, arrivalBytes := 0,
    collectiveId := 0, algorithm := some .reduceScatter, groupSize := 4,
    declaredTotalBytes := 10003, rank := 0, collectivePhase := some .reduceScatter, step := 2,
    chunkOffsetBytes := 7500, chunkBytes := 2500, packetSizeBytes := 500, intervalNs := 0,
    stopTimeNs := 50000000, inboundPredecessorBytes := 2500, beforeLocalComplete := false,
    beforeInboundComplete := true, beforeInboundBytes := 2500, activated := true,
    afterLocalComplete := true, afterInboundComplete := true, afterInboundBytes := 2500,
    afterPacketsEmitted := 2, afterBytesEmitted := 1000, afterStatus := .blocked,
    afterNextTimeNs := 0, stageKind := .tcp, durationNs := 0, segmentSequence := 0,
    segmentBytes := 0, ackNumber := 2500, causeOriginNs := 4660, causeDelayNs := 2160,
    channel := 0, chunkPolicy := some .uniformFloor, channelPolicy := some .ringNext,
    localPredecessors := [0], inboundPredecessors := [9], localRequired := 1,
    beforeLocalCompleted := 0, afterLocalCompleted := 1, causeTotalBytes := 2500,
    groupStages := 12, seededMatrix := none, causeKind := .tcp, causeCollectiveId := none,
    targetNode := 1, causeTargetNode := 1, srcLine := 26 }

/-- `collective_operations_a2a_uniform_tcp_executor_accept.csv`: a gated pair of a uniform all-to-all. -/
def pairRow : Row :=
  { key := { timeNs := 2000, phase := 1, originNode := 0, originSeq := 0 }, ordinal := 0,
    nodeId := 0, flowId := 0, cause := .localCompletion, causeFlowId := 16, arrivalBytes := 0,
    collectiveId := 0, algorithm := some .allToAll, groupSize := 4, declaredTotalBytes := 8002,
    rank := 0, collectivePhase := some .allToAll, step := 1, chunkOffsetBytes := 0,
    chunkBytes := 2000, packetSizeBytes := 500, intervalNs := 0, stopTimeNs := 50000000,
    inboundPredecessorBytes := 0, beforeLocalComplete := false, beforeInboundComplete := true,
    beforeInboundBytes := 0, activated := true, afterLocalComplete := true,
    afterInboundComplete := true, afterInboundBytes := 0, afterPacketsEmitted := 2,
    afterBytesEmitted := 1000, afterStatus := .blocked, afterNextTimeNs := 0, stageKind := .tcp,
    durationNs := 0, segmentSequence := 0, segmentBytes := 0, ackNumber := 0, causeOriginNs := 0,
    causeDelayNs := 2000, channel := 0, chunkPolicy := some .uniformFloor,
    channelPolicy := some .allPairs, localPredecessors := [16], inboundPredecessors := [],
    localRequired := 1, beforeLocalCompleted := 0, afterLocalCompleted := 1,
    causeTotalBytes := 0, groupStages := 12, seededMatrix := none, causeKind := .compute,
    causeCollectiveId := none, targetNode := 1, causeTargetNode := 0, srcLine := 2 }

/-- `collective_operations_sendrecv_executor_accept.csv`: the gated message of a send/recv. -/
def sendRow : Row :=
  { key := { timeNs := 2000, phase := 1, originNode := 0, originSeq := 0 }, ordinal := 0,
    nodeId := 0, flowId := 0, cause := .localCompletion, causeFlowId := 1, arrivalBytes := 0,
    collectiveId := 0, algorithm := some .sendRecv, groupSize := 2, declaredTotalBytes := 9000,
    rank := 0, collectivePhase := some .sendRecv, step := 1, chunkOffsetBytes := 0,
    chunkBytes := 9000, packetSizeBytes := 500, intervalNs := 500, stopTimeNs := 50000000,
    inboundPredecessorBytes := 0, beforeLocalComplete := false, beforeInboundComplete := true,
    beforeInboundBytes := 0, activated := true, afterLocalComplete := true,
    afterInboundComplete := true, afterInboundBytes := 0, afterPacketsEmitted := 0,
    afterBytesEmitted := 0, afterStatus := .scheduled, afterNextTimeNs := 2000,
    stageKind := .roce, durationNs := 0, segmentSequence := 0, segmentBytes := 0, ackNumber := 0,
    causeOriginNs := 0, causeDelayNs := 2000, channel := 0,
    chunkPolicy := some .equalRemainderLast, channelPolicy := some .pair,
    localPredecessors := [1], inboundPredecessors := [], localRequired := 1,
    beforeLocalCompleted := 0, afterLocalCompleted := 1, causeTotalBytes := 0, groupStages := 1,
    seededMatrix := none, causeKind := .compute, causeCollectiveId := none, targetNode := 1,
    causeTargetNode := 0, srcLine := 2 }

/-- Each row, with its algorithm, chunk policy and phase. -/
def rows : List (Row × Algorithm × Chunk × Phase) :=
  [(allReduceRow, .allReduce, .equalRemainderLast, .allGather),
   (scatterRow, .reduceScatter, .uniformFloor, .reduceScatter),
   (pairRow, .allToAll, .uniformFloor, .allToAll),
   (sendRow, .sendRecv, .equalRemainderLast, .sendRecv)]

theorem rows_standard : ∀ x ∈ rows, Standard x.1 x.2.1 x.2.2.1 ∧ Carries x.1 x.2.1 x.2.2.2 := by
  intro x hx
  simp only [rows, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl <;>
    exact ⟨⟨rfl, rfl, rfl, by decide, rfl⟩, rfl, rfl, rfl⟩

theorem rows_accepted : ∀ x ∈ rows, (checkRow x.1).isOk = true := by decide +kernel

private theorem accepted {row : Row} (h : (checkRow row).isOk = true) : checkRow row = .ok () := by
  cases e : checkRow row with
  | error _ => rw [e] at h; cases h
  | ok u => cases u; rfl

theorem rows_match : ∀ x ∈ rows, Legal x.2.1 x.1.groupSize x.2.2.2 x.1.rank x.1.step ∧
    Matches x.1 x.2.1 x.2.2.1 x.2.2.2 := fun x hx =>
  event_matches (rows_standard x hx).1 (rows_standard x hx).2 (accepted (rows_accepted x hx))

theorem rows_perturbed : ∀ x ∈ rows,
    (checkRow { x.1 with chunkOffsetBytes := x.1.chunkOffsetBytes + 1 }).isOk = false := by
  decide +kernel

end CollectiveGuardWitness
