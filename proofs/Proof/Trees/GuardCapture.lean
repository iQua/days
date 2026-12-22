import Proof.Trees.GuardLog
import Proof.Trees.GuardWitness

/-!
# Kernel witnesses for the tree bridge

The rows and declarations come from `tests/fixtures/tree_witness.toml`, whose log CI replays with
this checker. `reduction` is rank 2's reduction on channel 0 of the five-rank tree, which waits for
two children. `derived` runs the declaration reader on that tree through `derive`, with a made-up
lookup of the entry waits.
-/

namespace TreeGuardWitness

open LeanGuard.Days.Collective LeanGuard.Days.CollectiveEventLog TreeSpec TreeGuard
open private TreeWitness.order from Proof.Trees.Observe
open private GroupDecl GroupDecl.mk GroupKind GroupKind.collective GroupDecl.hosts GroupDecl.totalBytes
  GroupDecl.tree DerivedStage treeStages DerivedStage.pos StagePos StagePos.collective StagePos.compute from LeanGuard.Days.CollectiveWitness

def tree5 : Profile := ⟨5, [0, 1, 2, 3, 4], 2, 2001⟩

/-- The first log row of flow 1. -/
def reduction : Row :=
  { key := { timeNs := 2000, phase := 1, originNode := 2, originSeq := 0 }, ordinal := 1,
    nodeId := 2, flowId := 1, cause := .localCompletion, causeFlowId := 47, arrivalBytes := 0,
    collectiveId := 0, algorithm := some .treeAllReduce, groupSize := 5, declaredTotalBytes := 2001,
    rank := 2, collectivePhase := some .reduce, step := 2, chunkOffsetBytes := 0, chunkBytes := 1000,
    packetSizeBytes := 500, intervalNs := 0, stopTimeNs := 50000000, inboundPredecessorBytes := 2000,
    beforeLocalComplete := false, beforeInboundComplete := false, beforeInboundBytes := 0,
    activated := false, afterLocalComplete := true, afterInboundComplete := false, afterInboundBytes := 0,
    afterPacketsEmitted := 0, afterBytesEmitted := 0, afterStatus := .blocked, afterNextTimeNs := 0,
    stageKind := .tcp, durationNs := 0, segmentSequence := 0, segmentBytes := 0, ackNumber := 0,
    causeOriginNs := 0, causeDelayNs := 2000, channel := 0, chunkPolicy := some .equalRemainderLast,
    channelPolicy := some .tree, localPredecessors := [47], inboundPredecessors := [0, 2],
    localRequired := 1, beforeLocalCompleted := 0, afterLocalCompleted := 1, causeTotalBytes := 0,
    groupStages := 16, seededMatrix := none, causeKind := .compute, causeCollectiveId := none,
    targetNode := 4, causeTargetNode := 2, srcLine := 7 }

private theorem carried_ : Carries reduction .reduce := ⟨rfl, rfl, rfl⟩

theorem row_accepted : (checkRow reduction).isOk = true := by decide +kernel

/-- The row has a legal position and its channel's stripe. -/
theorem row_matches : Position reduction .reduce ∧ StripeRow reduction := by
  have ok : checkRow reduction = .ok () := by
    have := row_accepted
    cases e : checkRow reduction with
    | error _ => rw [e] at this; cases this
    | ok u => rfl
  obtain ⟨_, h1, h2⟩ := (event_iff carried_).mp ok
  exact ⟨h1, (progress h2).1⟩

/-- Moving the stripe by one byte, or naming a third channel, makes the checker refuse the row. -/
theorem row_perturbed :
    (checkRow { reduction with chunkOffsetBytes := 1 }).isOk = false ∧
      (checkRow { reduction with channel := 2 }).isOk = false := by decide +kernel

/-- The sorted edges of the tree, whose positions are the flows. The kernel cannot run `mergeSort`. -/
def order5 : List Edge :=
  [⟨false, 0, 1⟩, ⟨false, 0, 2⟩, ⟨false, 0, 3⟩, ⟨false, 0, 4⟩, ⟨false, 1, 0⟩, ⟨false, 1, 2⟩, ⟨false, 1, 3⟩,
    ⟨false, 1, 4⟩, ⟨true, 0, 4⟩, ⟨true, 0, 3⟩, ⟨true, 0, 1⟩, ⟨true, 0, 2⟩, ⟨true, 1, 3⟩, ⟨true, 1, 0⟩,
    ⟨true, 1, 4⟩, ⟨true, 1, 2⟩]

theorem sorted5 : TreeWitness.sorted tree5 = order5 := by
  have key : ∀ a ∈ order5, ∀ b ∈ order5, TreeWitness.order tree5 a ≤ TreeWitness.order tree5 b →
      TreeWitness.order tree5 b ≤ TreeWitness.order tree5 a → a = b := by decide +kernel
  have perm : (TreeWitness.sorted tree5).Perm order5 :=
    (List.mergeSort_perm _ _).trans (by decide +kernel)
  refine List.Perm.eq_of_pairwise (le := fun a b => TreeWitness.order tree5 a ≤ TreeWitness.order tree5 b)
    (fun a b ha hb => key a (perm.mem_iff.mp ha) b hb) ?_ (by decide +kernel) perm
  unfold TreeWitness.sorted
  simpa using List.pairwise_mergeSort
    (le := fun a b : Edge => decide (TreeWitness.order tree5 a ≤ TreeWitness.order tree5 b))
    (by simp only [decide_eq_true_eq]; exact fun _ _ _ => Nat.le_trans)
    (by simp only [Bool.or_eq_true, decide_eq_true_eq]; exact fun _ _ => Nat.le_total _ _) (edges tree5)

/-- In the specification the row is edge `(up, 0, 2)`, and its two inbound flows are the reductions
of ranks 1 and 3. -/
theorem row_edge : (⟨false, 0, 2⟩ : Edge) ∈ edges tree5 ∧ flow tree5 0 ⟨false, 0, 2⟩ = reduction.flowId ∧
    (((⟨false, 0, 2⟩ : Edge).waits tree5).map (flow tree5 0)).mergeSort = reduction.inboundPredecessors := by
  refine ⟨by decide +kernel, by unfold flow; rw [sorted5]; decide +kernel, ?_⟩
  have : ((⟨false, 0, 2⟩ : Edge).waits tree5).map (flow tree5 0) = [0, 2] := by
    unfold flow; rw [sorted5]; decide +kernel
  rw [this]
  simp [reduction]

/-- The declared five-rank group, as the reader stores it. -/
def declared5 : GroupDecl :=
  GroupDecl.mk (line := 0) (kind := GroupKind.collective) (id := 0) («name» := none) (after := [])
    (hosts := #[0, 1, 2, 3, 4]) (hostRank := ∅) (sinks := []) (channels := #[]) (positions := #[])
    (algorithm := some .treeAllReduce) (chunk := some .equalRemainderLast) (transport := "tcp")
    (issue := none) (startNs := 0) (durationNs := 0) (totalBytes := 2001) (mtu := 500)
    (seeded := none) (pairBytes := #[]) (tree := (Tree.ofServers #[0, 1, 2, 3, 4] 2).getD {})
    (hierarchy := default) (broadcast := default) (nvls := default)

/-- The reader derives 16 stages for the declaration. One of them is rank 2's reduction above. -/
theorem derived : ∃ stages, treeStages declared5 (fun _ _ => "tcp")
      (fun src => .ok ([StagePos.compute 1 src], [], 0)) #[] = .ok stages ∧ stages.size = 16 ∧
    StagePos.collective 0 .reduce 0 2 2 ∈ stages.toList.map DerivedStage.pos := by
  obtain ⟨_, valid, t, built, a, _⟩ := odd
  have ht : GroupDecl.tree declared5 = t := by
    show (Tree.ofServers #[0, 1, 2, 3, 4] 2).getD {} = t
    rw [show Tree.ofServers #[0, 1, 2, 3, 4] 2 = some t from built]; rfl
  rw [derive a valid declared5 ht rfl rfl]
  have run : (match (List.range tree5.ranks).mapM (expectedRank tree5 declared5 (fun _ _ => "tcp")
        (fun src => .ok ([StagePos.compute 1 src], [], 0))) with
      | .ok stages => decide (stages.flatten.length = 16 ∧
          StagePos.collective 0 .reduce 0 2 2 ∈ stages.flatten.map DerivedStage.pos)
      | .error _ => false) = true := by decide +kernel
  change ∃ stages, (fun more => #[] ++ more.flatten.toArray) <$> (List.range tree5.ranks).mapM
    (expectedRank tree5 declared5 (fun _ _ => "tcp") (fun src => .ok ([StagePos.compute 1 src], [], 0))) =
      .ok stages ∧ _
  split at run
  · rename_i stages eq
    rw [eq]
    obtain ⟨h1, h2⟩ := of_decide_eq_true run
    exact ⟨_, rfl, by simpa using h1, by simpa using h2⟩
  · cases run

end TreeGuardWitness
