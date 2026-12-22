import Proof.Trees.Guard
import Proof.Hierarchy.GuardReplay
import Batteries.Tactic.OpenPrivate

/-! A tree row alone fixes its stripe and its position. The channel count comes from the
group's stage count. Its fan-in depends on the whole group, which `GuardGroup.lean` checks. -/

namespace TreeGuard

open LeanGuard.Days.Collective LeanGuard.Days.CollectiveEventLog TreeSpec
open RecursiveGuard (Header Global)
open HierarchyGuard (Counters counters)
open private RecursiveGuard.require_then RecursiveGuard.next RecursiveGuard.replayRow_iff
  from Proof.Recursive.GuardReplay
open private HierarchyGuard.success from Proof.Hierarchy.GuardReplay
open private checkPartition from LeanGuard.Days.CollectiveEventLog

/-- The group's dimensions. The node heads are not in the row. -/
def profileOf (row : Row) (heads : List Nat) : Profile :=
  ⟨row.groupSize, heads, row.groupStages / (2 * (row.groupSize - 1)), row.declaredTotalBytes⟩

/-- The row's block is its channel's stripe of an admitted tree. A stage without inbound
predecessors waits for no bytes. The event phase is that of the row's cause. -/
def StripeRow (row : Row) : Prop :=
  let p := profileOf row []
  Tree.fits p.ranks p.channels p.total = true ∧ row.channel < p.channels ∧
    (row.chunkOffsetBytes, row.chunkBytes) = (Edge.mk false row.channel 0).stripe p ∧
    (row.inboundPredecessors = [] ↔ row.inboundPredecessorBytes = 0) ∧
    row.key.phase = if row.cause = .localCompletion && row.timerCause then 1 else 0

private theorem stripe (p : Profile) (d : Bool) (k r : Nat) :
    (Edge.mk d k r).stripe p = chunkBounds p.total p.channels k := rfl

theorem partition_iff (row : Row) (ph : Phase) (sends : row.channelPolicy = some .tree)
    (chunk : row.chunkPolicy = some .equalRemainderLast) :
    checkPartition row .treeAllReduce ph = .ok () ↔ row.seededMatrix = none ∧ StripeRow row := by
  unfold checkPartition
  rw [RecursiveGuard.require_then]
  cases hM : row.seededMatrix with
  | some _ => simp [chunk]
  | none =>
    simp only [chunk, sends, Algorithm.isRing, Algorithm.isExchange, Algorithm.isRecursive, StripeRow,
      profileOf]
    rw [stripe]
    simp [RecursiveGuard.require_then, HierarchyGuard.success, and_assoc, Prod.ext_iff]
    intros
    cases row.inboundPredecessors <;> simp

/-- Phase, rank and cyclic distance name an exchange between two ranks. -/
def Position (row : Row) (ph : Phase) : Prop :=
  row.rank < row.groupSize ∧ 0 < row.step ∧ row.step < row.groupSize ∧ (ph = .reduce ∨ ph = .broadcast)

theorem legal (row : Row) (ph : Phase) :
    legalPosition .treeAllReduce ph row.groupSize row.rank row.step = true ↔ Position row ph := by
  simp [legalPosition, Algorithm.isRecursive, Position, and_assoc]

theorem policy (row : Row) : policiesAgree row .treeAllReduce = true ↔
    row.channelPolicy = some .tree ∧ row.chunkPolicy = some .equalRemainderLast := by
  cases ch : row.channelPolicy <;> cases cp : row.chunkPolicy <;> simp [policiesAgree, ch, cp]

theorem transport_iff (row : Row) (ph : Phase) :
    checkTransportRow row .treeAllReduce ph = .ok () ↔
      Position row ph ∧ checkTransportFields row .treeAllReduce ph = .ok () := by
  rw [checkTransportRow, ← legal]
  cases h : legalPosition .treeAllReduce ph row.groupSize row.rank row.step <;>
    simp [LeanGuard.Shared.require, Algorithm.isRecursive]
  intro eq
  cases eq

theorem progress {r : Row} {ph : Phase} (h : checkTransportFields r .treeAllReduce ph = .ok ()) :
    StripeRow r ∧ Counters r ∧ r.channelPolicy = some .tree ∧
      r.chunkPolicy = some .equalRemainderLast := by
  simp only [checkTransportFields, RecursiveGuard.next, HierarchyGuard.success] at h
  obtain ⟨sends, chunk⟩ := (policy r).mp h.2.1
  exact ⟨((partition_iff r ph sends chunk).mp h.2.2.1).2, counters h.2.2.2.1, sends, chunk⟩

def Carries (row : Row) (ph : Phase) : Prop :=
  row.stageKind.isTransport = true ∧ row.algorithm = some .treeAllReduce ∧
    row.collectivePhase = some ph

theorem event_iff {row : Row} {ph : Phase} (c : Carries row ph) :
    checkRow row = .ok () ↔ Header row ∧ Position row ph ∧
      checkTransportFields row .treeAllReduce ph = .ok () := by
  obtain ⟨ht,ha,hp⟩ := c
  rw [← transport_iff, checkRow, RecursiveGuard.require_then, RecursiveGuard.require_then]
  cases kind : row.stageKind <;>
    simp [Header, kind, ha, hp, StageKind.isTransport, and_assoc] at ht ⊢ <;>
    split <;> rw [RecursiveGuard.require_then] <;> simp_all

def ReplayRow (r : Row) : Prop :=
  (∀ ph, Carries r ph → Header r ∧ Position r ph ∧ StripeRow r ∧ Counters r ∧
    checkTransportFields r .treeAllReduce ph = .ok ()) ∧
  ((¬∃ ph, Carries r ph) → checkRow r = .ok ())

theorem replayRow_iff (r : Row) : checkRow r = .ok () ↔ ReplayRow r := by
  constructor
  · intro ok
    refine ⟨fun _ h => ?_, fun _ => ok⟩
    obtain ⟨a,b,c⟩ := (event_iff h).mp ok
    exact ⟨a, b, (progress c).1, (progress c).2.1, c⟩
  · intro hr
    by_cases h : ∃ ph, Carries r ph
    · obtain ⟨ph,c⟩ := h
      obtain ⟨a,b,_,_,d⟩ := hr.1 ph c
      exact (event_iff c).mpr ⟨a,b,d⟩
    · exact hr.2 h

/-- Every logged tree stage has a legal position, its channel's stripe and consistent counters.
Any other row passes its own check. `Global` holds the checks on the whole trace. -/
theorem replay_iff (rows : List Row) :
    checkRows rows = .ok () ↔
      rows ≠ [] ∧ ∃ rs, canonicalize rows = .ok rs ∧ checkOrdinals rs = .ok () ∧
        checkContinuity rs = .ok () ∧ (∀ r ∈ rs, ReplayRow r) ∧ Global rs := by
  rw [RecursiveGuard.replay_iff]
  simp only [← RecursiveGuard.replayRow_iff, ← replayRow_iff]

end TreeGuard
