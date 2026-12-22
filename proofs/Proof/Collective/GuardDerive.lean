import Proof.Collective.Guard
import Proof.Collective.GuardLoop

/-!
# The declaration reader derives the specification's ring stages

`ring_derive` states the result of the checker's `ringStages` for every declaration that `Reads` as
an admitted ring collective, on implicit and explicit rings. The stages come out in the order of
`CollectiveSpec.ringStages`. The first predecessor lookup that fails ends the derivation.
-/

namespace CollectiveGuard

open CollectiveSpec hiding ringStages
open CollectiveProof
open private GroupDecl GroupDecl.hosts GroupDecl.id GroupDecl.totalBytes GroupDecl.startNs GroupDecl.mtu
  GroupDecl.numChannels GroupDecl.prevRank GroupDecl.nextRank GroupDecl.ringChunk
  StagePos StagePos.collective DerivedStage DerivedStage.mk ringStages ringPhases
  from LeanGuard.Days.CollectiveWitness

variable {g : GroupDecl} {C : Collective}

/-- A position as the reader names it. -/
def placed (g : GroupDecl) (p : Position) : StagePos :=
  StagePos.collective (GroupDecl.id g) (phased p.phase) p.channel p.rank p.step

/-- The derived record of a ring stage. A stage without predecessors of its own takes the group's
entry waits. -/
def expectedRing (g : GroupDecl) (C : Collective) (carrier : Nat → Nat → String)
    (lookup : Nat → Except String (LeanGuard.Days.Collective.Recursive.Waits StagePos)) (stage : Stage) :
    Except String DerivedStage := do
  let src := (GroupDecl.hosts g)[stage.pos.rank]!
  let dst := (GroupDecl.hosts g)[stage.target]!
  let w ← match stage.waits with
    | .entry => lookup src
    | .previous own inbound bytes => pure ([placed g own], [placed g inbound], bytes)
    | .receipt inbound bytes => pure ([], [placed g inbound], bytes)
  return DerivedStage.mk (placed g stage.pos) src dst (carrier src dst) stage.offset stage.bytes
    0 0 (GroupDecl.startNs g) C.total (GroupDecl.mtu g) w.1 w.2.1 w.2.2

theorem ring_derive (h : Reads g C) (hA : admits C) (hp : C.algorithm.phases ≠ []) (hn : 2 ≤ C.n)
    (carrier : Nat → Nat → String)
    (lookup : Nat → Except String (LeanGuard.Days.Collective.Recursive.Waits StagePos))
    (prior : Array DerivedStage) :
    ringStages g (named C.algorithm) carrier lookup prior =
      (fun more => prior ++ more.toArray) <$> (CollectiveSpec.ringStages C).mapM (expectedRing g C carrier lookup) := by
  unfold ringStages
  simp only [h.size, h.total, num_channels h]
  let items (i : Nat) := (List.range C.c).flatMap fun k => (List.range C.n).flatMap fun r =>
    (List.range' 1 (C.n - 1)).map fun s => ringStage C i k r s
  suffices ∀ step : LeanGuard.Days.Collective.Phase →
        Array DerivedStage × Option LeanGuard.Days.Collective.Phase →
        Except String (ForInStep (Array DerivedStage × Option LeanGuard.Days.Collective.Phase)),
      (∀ i < C.algorithm.phases.length, ∀ a, step (phased (C.algorithm.phases.getD i .allGather))
          (a, if i > 0 then some .reduceScatter else none) =
        (fun v => .yield (a ++ v.toArray, some (phased (C.algorithm.phases.getD i .allGather)))) <$>
          (items i).mapM (expectedRing g C carrier lookup)) →
      (forIn (ringPhases (named C.algorithm)) (prior, none) step >>= fun s => pure s.1) =
        (fun more => prior ++ more.toArray) <$>
          (CollectiveSpec.ringStages C).mapM (expectedRing g C carrier lookup) by
    refine this _ fun i hi a => ?_
    dsimp only
    rw [range_list, Nat.sub_zero, ← List.range_eq_range', gather_flat (List.range C.c)
      (fun k => (List.range C.n).flatMap fun r => (List.range' 1 (C.n - 1)).map fun s => ringStage C i k r s)
      (expectedRing g C carrier lookup) _ (fun k hk a => ?_) a]
    · cases (items i).mapM (expectedRing g C carrier lookup) <;> rfl
    have hk := List.mem_range.mp hk
    rw [range_list, Nat.sub_zero, ← List.range_eq_range', gather_flat (List.range C.n)
      (fun r => (List.range' 1 (C.n - 1)).map fun s => ringStage C i k r s)
      (expectedRing g C carrier lookup) _ (fun r hr a => ?_) a]
    · cases ((List.range C.n).flatMap fun r => (List.range' 1 (C.n - 1)).map fun s =>
          ringStage C i k r s).mapM (expectedRing g C carrier lookup) <;> rfl
    have hr := List.mem_range.mp hr
    rw [range_list, gather_one (List.range' 1 (C.n - 1)) (fun s => ringStage C i k r s)
      (expectedRing g C carrier lookup) _ (fun s hs a => ?_) a]
    · cases ((List.range' 1 (C.n - 1)).map fun s => ringStage C i k r s).mapM
          (expectedRing g C carrier lookup) <;> rfl
    have hs := List.mem_range'_1.mp hs
    rw [ring_stage h hA hi hk hr hs.1 (by omega)]
    unfold expectedRing
    dsimp only
    by_cases h1 : s > 1
    · rw [ite_eq_left h1, ite_eq_left h1]; rfl
    · rw [ite_eq_right h1, ite_eq_right h1]
      by_cases h0 : i > 0
      · rw [ite_eq_left h0, ite_eq_left h0]; rfl
      · rw [ite_eq_right h0, ite_eq_right h0]
        dsimp only
        cases lookup (GroupDecl.hosts g)[r]! <;> rfl
  intro step each
  unfold CollectiveSpec.ringStages
  generalize expectedRing g C carrier lookup = out at each ⊢
  have shape : (C.algorithm.phases.length = 1 ∧ ringPhases (named C.algorithm) =
        [phased (C.algorithm.phases.getD 0 .allGather)]) ∨
      (C.algorithm.phases.length = 2 ∧ ringPhases (named C.algorithm) =
        [phased (C.algorithm.phases.getD 0 .allGather), phased (C.algorithm.phases.getD 1 .allGather)] ∧
        phased (C.algorithm.phases.getD 0 .allGather) = .reduceScatter) := by
    cases ha : C.algorithm <;> rw [ha] at hp <;> first
      | exact absurd rfl hp
      | exact Or.inl ⟨rfl, rfl⟩
      | exact Or.inr ⟨rfl, rfl, rfl⟩
  rcases shape with ⟨len, eq⟩ | ⟨len, eq, first⟩
  · have e0 := each 0 (by omega) prior
    rw [ite_eq_right (Nat.lt_irrefl 0)] at e0
    rw [eq, len, List.forIn_cons, e0]
    show _ = (fun more => prior ++ more.toArray) <$> ((List.range 1).flatMap items).mapM out
    rw [show (List.range 1).flatMap items = items 0 by simp]
    cases (items 0).mapM out <;> rfl
  · have e0 := each 0 (by omega) prior
    have e1 := fun a => each 1 (by omega) a
    rw [ite_eq_right (Nat.lt_irrefl 0)] at e0
    simp only [show (1 > 0) = True from by simp, ite_true, ← first] at e1
    rw [eq, len, List.forIn_cons, e0]
    show _ = (fun more => prior ++ more.toArray) <$> ((List.range 2).flatMap items).mapM out
    rw [show (List.range 2).flatMap items = items 0 ++ items 1 by simp [List.range_succ], List.mapM_append]
    cases (items 0).mapM out with
    | error _ => rfl
    | ok v =>
      change (forIn [_] (prior ++ v.toArray, some _) step >>= _) = _
      rw [List.forIn_cons, e1]
      cases (items 1).mapM out with
      | error _ => rfl
      | ok w =>
        change Except.ok (ε := String) (prior ++ v.toArray ++ w.toArray) = .ok (prior ++ (v ++ w).toArray)
        simp

end CollectiveGuard
