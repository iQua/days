import Proof.Adaptive.Spec

/-! # What a switch can remember at a cut -/

namespace AdaptiveProof

open AdaptiveSpec

/-- A remembered port must be a candidate at an actual branch, not merely
an uplink. For example a spine on Rail can never make a decision. -/
def Consistent (f : SpraySpec.Fabric) (arrived : Nat) (sw : Switch) : Prop :=
  sw.decisions ≤ arrived ∧
  match sw.memory with
  | none => sw.decisions = 0
  | some p => 0 < sw.decisions ∧
      ∃ d, 1 < (nextHops f sw.id d).length ∧ p ∈ nextHops f sw.id d

theorem init_consistent (f : SpraySpec.Fabric) (s : Nat) : Consistent f 0 (Switch.init s) :=
  ⟨Nat.le_refl 0, rfl⟩

theorem Consistent.valid {f : SpraySpec.Fabric} {arrived : Nat} {sw : Switch}
    (h : Consistent f arrived sw) : sw.valid f := by
  intro p hp
  have mem : sw.memory = some p := hp
  have state := h.2
  rw [mem] at state
  obtain ⟨_, d, multi, port⟩ := state
  exact nextHops_choice f sw.id d multi ▸ port

private theorem Consistent.arrival {f : SpraySpec.Fabric} {arrived : Nat} {sw : Switch}
    (h : Consistent f arrived sw) : Consistent f (arrived + 1) sw :=
  ⟨Nat.le_succ_of_le h.1, h.2⟩

private theorem route_consistent {f : SpraySpec.Fabric} {arrived seed : Nat}
    {sw next : Switch} {target : Target} {out : RailSpec.Node} (h : Consistent f arrived sw)
    (run : sw.route f seed target = some (out, next)) :
    Consistent f (arrived + 1) next := by
  unfold Switch.route at run
  split at run
  · cases run
    exact h.arrival
  cases sel : sw.select seed (nextHops f sw.id target.leaf) with
  | none => simp [sel] at run
  | some pair =>
    obtain ⟨n, after⟩ := pair
    simp only [sel, Option.map_some, Option.some.injEq, Prod.mk.injEq] at run
    obtain ⟨_, rfl⟩ := run
    have legal := (select_valid f seed target.leaf n sw after h.valid sel).1
    generalize he : nextHops f sw.id target.leaf = hops at sel
    match hops with
    | [] => simp [Switch.select] at sel
    | [_] =>
      simp only [Switch.select, Option.some.injEq, Prod.mk.injEq] at sel
      obtain ⟨_, rfl⟩ := sel
      exact h.arrival
    | a :: b :: tail =>
      have multi : 1 < (nextHops f sw.id target.leaf).length := by rw [he]; simp
      simp only [Switch.select] at sel
      split at sel
      · contradiction
      simp only [Option.some.injEq, Prod.mk.injEq] at sel
      obtain ⟨rfl, rfl⟩ := sel
      exact ⟨Nat.succ_le_succ h.1, Nat.succ_pos _, target.leaf, multi, legal⟩

def arrivalCount : Input → Nat
  | .arrival .. => 1
  | _ => 0

private theorem step_consistent {f : SpraySpec.Fabric} {arrived seed : Nat}
    {policy : RailSpec.Node → QueueSpec.Policy} {open_ : RailSpec.Node → QueueSpec.Packet → Bool}
    {sw next : Switch} {e : Input} {o : Output} (h : Consistent f arrived sw)
    (run : sw.step f seed policy open_ e = some (next, o)) :
    Consistent f (arrived + arrivalCount e) next := by
  cases e with
  | arrival target x u veto =>
    cases route : sw.route f seed target with
    | none => simp [Switch.step, route] at run
    | some pair =>
      obtain ⟨out, after⟩ := pair
      have hv := route_consistent h route
      cases queue : QueueSpec.arrival (policy out) (sw.port out) x (u out) (veto out) with
      | none => simp [Switch.step, route, queue] at run
      | some triple =>
        obtain ⟨q, action, rest⟩ := triple
        simp [Switch.step, route, queue] at run
        obtain ⟨rfl, _⟩ := run
        exact hv
  | ready out =>
    cases serve : (sw.port out).serve (open_ out) with
    | none => simp [Switch.step, serve] at run
    | some pair =>
      obtain ⟨q, started⟩ := pair
      simp [Switch.step, serve] at run
      obtain ⟨rfl, _⟩ := run
      exact h
  | complete out payload =>
    cases finish : (sw.port out).complete (open_ out) payload with
    | none => simp [Switch.step, finish] at run
    | some pair =>
      obtain ⟨q, wake⟩ := pair
      simp [Switch.step, finish] at run
      obtain ⟨rfl, _⟩ := run
      exact h

/-- Every successful prefix preserves the cut invariant, counting all arrivals
(including feedback and drops) but neither selections nor completions. -/
theorem run_consistent {f : SpraySpec.Fabric} {arrived seed : Nat}
    {policy : RailSpec.Node → QueueSpec.Policy} {open_ : RailSpec.Node → QueueSpec.Packet → Bool}
    {sw last : Switch} {events : List Input} {outputs : List Output} (h : Consistent f arrived sw)
    (run : sw.run f seed policy open_ events = some (last, outputs)) :
    Consistent f (arrived + (events.map arrivalCount).sum) last := by
  induction events generalizing arrived sw outputs with
  | nil =>
    simp [Switch.run] at run
    obtain ⟨rfl, _⟩ := run
    exact h
  | cons e es ih =>
    cases step : sw.step f seed policy open_ e with
    | none => simp [Switch.run, step] at run
    | some pair =>
      obtain ⟨next, result⟩ := pair
      cases tail : next.run f seed policy open_ es with
      | none => simp [Switch.run, step, tail] at run
      | some pair =>
        obtain ⟨finalState, rest⟩ := pair
        simp [Switch.run, step, tail] at run
        obtain ⟨rfl, _⟩ := run
        simpa only [List.map_cons, List.sum_cons, Nat.add_assoc] using
          ih (step_consistent h step) tail

/-- The number of possible destination leaves. -/
def leaves : SpraySpec.Fabric → Nat
  | .rail a _ => a
  | .fatTree t => t.leaves

private theorem rail_branches (a b s d : Nat) :
    1 < (nextHops (.rail a b) s d).length ↔
      d < a ∧ s ≠ d ∧ 1 < b ∧ s < a := by
  simp only [nextHops, uplinks]
  (repeat' split) <;> simp <;> omega

private theorem tree_branches (t : FatTreeSpec.Tree) (s d : Nat) :
    1 < (nextHops (.fatTree t) s d).length ↔
      d < t.leaves ∧ s ≠ d ∧ 1 < t.width ∧ (s < t.leaves ∨
        s < 2 * t.leaves ∧ (s - t.leaves) / t.width ≠ d / t.width) := by
  have len : (t.uplinks s).length = t.width := by
    unfold FatTreeSpec.Tree.uplinks
    split <;> simp
  simp only [nextHops]
  (repeat' split) <;> simp [len, FatTreeSpec.Tree.nodes, FatTreeSpec.Tree.pod] at * <;> omega

/-- At a leaf, at least one extreme is a different leaf. At an aggregation
switch one extreme is in a different pod. -/
private theorem boundary (f : SpraySpec.Fabric) (s d : Nat)
    (multi : 1 < (nextHops f s d).length) :
    1 < (nextHops f s 0).length ∨ 1 < (nextHops f s (leaves f - 1)).length := by
  cases f with
  | rail a b =>
    simp only [leaves, rail_branches] at multi ⊢
    omega
  | fatTree t =>
    simp only [leaves, tree_branches, Nat.zero_div] at multi ⊢
    have h : d / t.width ≤ (t.leaves - 1) / t.width :=
      Nat.div_le_div_right (by have := multi.1; omega)
    have nonneg := Nat.zero_le (d / t.width)
    omega

/-- The first and last destinations suffice to validate any remembered port. -/
theorem check_extremes (f : SpraySpec.Fabric) (s p : Nat) :
    let first := nextHops f s 0
    let last := nextHops f s (leaves f - 1)
    let hops := if 1 < first.length then first else last
    (1 < hops.length ∧ p ∈ hops) ↔
      ∃ d, 1 < (nextHops f s d).length ∧ p ∈ nextHops f s d := by
  dsimp only
  constructor
  · split
    · exact fun h => ⟨0, h⟩
    · exact fun h => ⟨leaves f - 1, h⟩
  · rintro ⟨d, multi, mem⟩
    rw [nextHops_choice _ _ _ multi] at mem
    split
    · rename_i first
      exact ⟨first, by rw [nextHops_choice _ _ _ first]; exact mem⟩
    · rename_i small
      have last := (boundary f s d multi).resolve_left small
      exact ⟨last, by rw [nextHops_choice _ _ _ last]; exact mem⟩

end AdaptiveProof
