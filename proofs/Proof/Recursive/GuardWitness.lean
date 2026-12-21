import Proof.Recursive.Guard
import LeanGuard.Days.CollectiveWitness
import Batteries.Tactic.OpenPrivate

/-!
The witness reader appends the recursive records to a growing array.
A group may have arbitrary named predecessors, including a failed lookup.
The equivalence preserves the first such failure and the caller's prefix.
-/

namespace RecursiveGuard

open LeanGuard.Days.Collective RecursiveSpec
open private GroupDecl StagePos DerivedStage recursiveStages recursivePos
  GroupDecl.hosts GroupDecl.id GroupDecl.totalBytes GroupDecl.startNs GroupDecl.mtu
  StagePos.collective DerivedStage.mk from LeanGuard.Days.CollectiveWitness

private theorem accumulate {α β γ : Type} (xs : List α) (view : α → β)
    (step : β → Array γ → Except String (ForInStep (Array γ)))
    (expected : α → Except String γ)
    (agrees : ∀ x ∈ xs, ∀ a, step (view x) a =
        (fun v => .yield (a.push v)) <$> expected x)
    (prior : Array γ) :
    forIn (xs.map view) prior step =
      (fun ys => prior ++ ys.toArray) <$> xs.mapM expected := by
  induction xs generalizing prior with
  | nil => simp
  | cons x xs ih =>
    rw [List.map_cons, List.forIn_cons, List.mapM_cons, agrees x (by simp)]
    have rest := ih (fun y hy => agrees y (List.mem_cons_of_mem x hy))
    cases hv : expected x with
    | error _ => rfl
    | ok v =>
      change forIn (xs.map view) (prior.push v) step = _
      rw [rest]
      cases hm : xs.mapM expected with
      | error _ => rfl
      | ok ys =>
        change Except.ok (ε := String) (prior.push v ++ ys.toArray) =
          .ok (prior ++ (v :: ys).toArray)
        rw [List.toArray_cons, Array.push_eq_append, Array.append_assoc]

def position (g : GroupDecl) (e : Edge) : StagePos :=
  StagePos.collective (GroupDecl.id g) (phase e.gather) 0 e.rank e.step

def expectedStage (p : Profile) (g : GroupDecl) (carrier : Nat → Nat → String)
    (lookup : Nat → Except String (Recursive.Waits StagePos)) (e : Edge) :
    Except String DerivedStage := do
  let src := (GroupDecl.hosts g)[e.rank]!
  let dst := (GroupDecl.hosts g)[e.target p]!
  let entry ← if e.round p = 1 then lookup src else pure ([],[],0)
  let w := required p e (position g) entry
  return DerivedStage.mk (position g e) src dst (carrier src dst) (e.chunk p).1 (e.chunk p).2
    0 0 (GroupDecl.startNs g) p.total (GroupDecl.mtu g) w.1 w.2.1 w.2.2

theorem derive (p : Profile) (g : GroupDecl) (carrier : Nat → Nat → String)
    (lookup : Nat → Except String (Recursive.Waits StagePos)) (prior : Array DerivedStage)
    (h : p.fits = true) (hn : (GroupDecl.hosts g).size = p.ranks)
    (ht : GroupDecl.totalBytes g = p.total) :
    recursiveStages g (algorithm p.op) carrier lookup prior =
      (fun more => prior ++ more.toArray) <$> (edges p).mapM (expectedStage p g carrier lookup) := by
  simp only [recursiveStages, hn, ht, stages, bind_pure]
  apply accumulate
  intro e he before
  simp only [expectedStage, chunk h he, peer, gate h he, previous]
  simp only [Option.isNone_map, Option.isNone_iff_eq_none, previous_none he,
    show (wire e).rank = e.rank from rfl]
  split
  · cases lookup (GroupDecl.hosts g)[e.rank]! <;> rfl
  · rfl

end RecursiveGuard
