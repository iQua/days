import Proof.Shortest.Expand
import Batteries.Tactic.OpenPrivate

namespace ShortestProof

open LeanGuard.Days.MechanismEventLog.EcmpLog
open private shortestPaths popNearest from LeanGuard.Days.EcmpEventLog

def scanOne (d : Nat) (path : List Nat) (v : Nat) (s : Paths × Heap) :
    Id (ForInStep (Paths × Heap)) :=
  if !s.1.contains v then
    pure (.yield (s.1.insert v (v :: path), s.2.push (d + 1, v)))
  else pure (.yield (s.1, s.2))

theorem inner (d : Nat) (path : List Nat) (paths : Paths) (h : Heap) (xs : List Nat) :
    forIn xs (paths, h) (scanOne d path) = (pure (expand d path paths h xs) : Id _) := by
  induction xs generalizing paths h with
  | nil => rfl
  | cons v vs ih =>
    rw [List.forIn_cons]
    simp only [scanOne, expand, List.foldl_cons, visit]
    split <;> exact ih _ _

abbrev Graph := Std.HashMap Nat (List Nat)

def step (adj : Graph) (_ : Nat) (state : Paths × Heap) : Id (ForInStep (Paths × Heap)) :=
  let paths := state.1
  let h := state.2
  if h.isEmpty then pure (.done (paths, h))
  else
    match h[0]! with
    | (d, u) => do
      let r ← forIn (adj.getD u []) (paths, popNearest h) (scanOne d paths[u]!)
      pure (.yield (r.1, r.2))

theorem nonempty (adj : Graph) (paths : Paths) (h : Heap) (i d u : Nat)
    (first : h[0]! = (d, u)) (live : h.isEmpty = false) :
    step adj i (paths, h) =
      pure (.yield (expand d paths[u]! paths (popNearest h) (adj.getD u []))) := by
  simp only [step, first, live, Bool.false_eq_true, ↓reduceIte, inner]
  rfl

def search (adj : Graph) : Nat → Paths → Heap → Paths
  | 0, paths, _ => paths
  | fuel + 1, paths, h =>
    if h.isEmpty then paths else
      let (d, u) := h[0]!
      let pair := expand d paths[u]! paths (popNearest h) (adj.getD u [])
      search adj fuel pair.1 pair.2

private theorem iteration (adj : Graph) (start fuel : Nat) (paths : Paths) (h : Heap) :
    (forIn (List.range' start fuel) (paths, h) (step adj)).run.1 = search adj fuel paths h := by
  induction fuel generalizing start paths h with
  | zero => rfl
  | succ fuel ih =>
    rw [List.range'_succ, List.forIn_cons, search]
    cases live : h.isEmpty with
    | true => simp [step, live]
    | false =>
      rcases first : h[0]! with ⟨d, u⟩
      rw [nonempty adj paths h start d u first live]
      exact ih _ _ _

theorem reference (adj : Graph) (src : Nat) :
    shortestPaths adj src =
      search adj adj.size ((∅ : Paths).insert src [src]) #[(0, src)] := by
  change (forIn [:adj.size] (((∅ : Paths).insert src [src]), #[(0, src)]) (step adj)).run.1 = _
  rw [Std.Legacy.Range.forIn_eq_forIn_range']
  simp only [Std.Legacy.Range.size, Nat.sub_zero, Nat.add_sub_cancel, Nat.div_one]
  exact iteration adj 0 adj.size _ _

end ShortestProof
