import Proof.Pairing.Sample
import Proof.Pairing.Structural

namespace PairingProof

open Aeneas Aeneas.Std Result RustPairing RustPairing.topos.build
open LeanGuard.Days.MechanismEventLog.EcmpLog

/-- The position loops from checkFlowSets, EcmpEventLog.lean:1060–1064,
    transcribed after grid construction. -/
def inlinePositions (grid : Matrix) (ordinals : Nat) : Positions := Id.run do
  let mut pos : Positions := {}
  for sw in [:grid.size] do
    let rack := grid[sw]!
    for ord in [:ordinals] do
      pos := pos.insert rack[ord]! (sw, ord)
  return pos

private def addLocation (m : Matrix) (i j : Nat) (acc : Positions) : Id (ForInStep Positions) :=
  pure (.yield (insertPos m acc (i, j)))

private theorem locations (m : Matrix) (i : Nat) (js : List Nat) (acc : Positions) :
    forIn js acc (addLocation m i) =
      pure ((js.map (fun j => (i, j))).foldl (insertPos m) acc) := by
  induction js generalizing acc with
  | nil => rfl
  | cons j js ih =>
    rw [List.forIn_cons, List.map_cons, List.foldl_cons]
    exact ih _

private def addRow (m : Matrix) (w i : Nat) (acc : Positions) : Id (ForInStep Positions) := do
  let pos ← forIn [:w] acc (addLocation m i)
  pure (.yield pos)

private theorem rows (m : Matrix) (is : List Nat) (w : Nat) (acc : Positions) :
    forIn is acc (addRow m w) =
      pure ((is.flatMap (fun i => (List.range w).map (fun j => (i, j)))).foldl (insertPos m) acc) := by
  induction is generalizing acc with
  | nil => rfl
  | cons i is ih =>
    rw [List.forIn_cons, List.flatMap_cons, List.foldl_append]
    have inner : forIn [:w] acc (addLocation m i) =
        pure (((List.range w).map (fun j => (i, j))).foldl (insertPos m) acc) := by
      rw [_root_.Std.Legacy.Range.forIn_eq_forIn_range']
      simp only [_root_.Std.Legacy.Range.size, Nat.sub_zero, Nat.add_sub_cancel, Nat.div_one,
        ← List.range_eq_range', locations]
    have step : addRow m w i acc = pure (.yield
        (((List.range w).map (fun j => (i, j))).foldl (insertPos m) acc)) := by
      rw [addRow, inner]
      rfl
    rw [step]
    exact ih _

theorem positions_inline (g : Matrix) (w : Nat) :
    inlinePositions g w = posTable g w := by
  change (forIn [:g.size] ({} : Positions) (addRow g w)).run = _
  rw [_root_.Std.Legacy.Range.forIn_eq_forIn_range']
  simp only [_root_.Std.Legacy.Range.size, Nat.sub_zero, Nat.add_sub_cancel, Nat.div_one,
    ← List.range_eq_range', rows]
  rfl

/-- The successful arm of checkFlowSets at EcmpEventLog.lean:1065–1074.
    A missing host returns none instead of constructing an error message. -/
def inlinePairs (grid : Matrix) (ordinals : Nat) (allHosts : Nats) (p : Pairing) (fc : Nat) :
    Option Pairs := do
  let pos := inlinePositions grid ordinals
  let mut ps : Pairs := #[]
  for mIdx in [:fc] do
    let x ← expected p grid pos grid.size ordinals allHosts[mIdx]!
    ps := ps.push x
  return ps

private def addPair (f : Nat → Option (Nat × Nat)) (ids : Nats) (i : Nat) (acc : Pairs) :
    Option (ForInStep Pairs) := do
  let x ← f ids[i]!
  pure (.yield (acc.push x))

private theorem array_loop (f : Nat → Option (Nat × Nat)) (ids : Nats)
    (is : List Nat) (acc : Pairs) (pairs : List (Nat × Nat))
    (run : (is.map (fun i => ids[i]!)).mapM f = some pairs) :
    forIn is acc (addPair f ids) = some (acc ++ pairs.toArray) := by
  induction is generalizing acc pairs with
  | nil =>
    simp at run
    subst pairs
    simp
  | cons i is ih =>
    rw [List.map_cons, List.mapM_cons] at run
    cases step : f ids[i]! with
    | none => simp [step] at run
    | some x =>
      cases rem : (is.map (fun j => ids[j]!)).mapM f with
      | none => simp [step, rem] at run
      | some xs =>
        simp [step, rem] at run
        subst pairs
        rw [List.forIn_cons]
        have next : addPair f ids i acc = some (.yield (acc.push x)) := by simp [addPair, step]
        rw [next]
        change forIn is (acc.push x) (addPair f ids) = _
        rw [ih _ _ rem]
        simp

private theorem sources (ids : Rack) (fc : Nat) (bound : fc ≤ ids.val.length) :
    (List.range fc).map (fun i => (hosts ids)[i]!) = (ids.val.take fc).map UScalar.val := by
  apply List.ext_getElem
  · simp [Nat.min_eq_left bound]
  · intro i ha hb
    have hi : i < ids.val.length := Nat.lt_of_lt_of_le (by simpa using ha) bound
    rw [List.getElem_map, List.getElem_range, host_value ids i hi,
      List.getElem_map, List.getElem_take]

/-- All structural members, including the actual grid callbacks and first
    fc sources. The supplied grid and IDs are after sorting. No RNG runs. -/
theorem structural_refines (g : Grid) (w : Usize) (p : PairingPolicy)
    (ids : Rack) (fc : Nat) (bound : fc ≤ ids.val.length)
    (widths_ok : ragged g.val w = ok false) (fits : Fits g p)
    (all : ∀ x ∈ ids.val.take fc, Attached g x) :
    ∃ t pairs, (cells g.val.length w.val).foldlM (put g) [] = ok t ∧
      positions t = inlinePositions (matrix g) w.val ∧
      collect t p g w (ids.val.take fc) = ok (.Ok pairs) ∧
      inlinePairs (matrix g) w.val (hosts ids) (policy p) fc = some pairs.toArray ∧
      pairs.length = fc := by
  obtain ⟨t, pairs, built, table, run, shape, count⟩ :=
    structural_batch g w p widths_ok fits (ids.val.take fc) all
  refine ⟨t, pairs, built, by rw [positions_inline, table], run, ?_, by simpa [Nat.min_eq_left bound] using count⟩
  unfold members at shape
  rw [← sources ids fc bound] at shape
  let f := expected (policy p) (matrix g) (posTable (matrix g) w.val) (matrix g).size w.val
  have loop := array_loop f (hosts ids) (List.range fc) #[] pairs shape
  unfold inlinePairs
  rw [positions_inline]
  simp only [bind_pure]
  change forIn [:fc] (#[] : Pairs) (addPair f (hosts ids)) = _
  rw [_root_.Std.Legacy.Range.forIn_eq_forIn_range']
  simp only [_root_.Std.Legacy.Range.size, Nat.sub_zero, Nat.add_sub_cancel, Nat.div_one,
    ← List.range_eq_range', loop]
  simp

/-- Use the first rack as the source of the ordinal count, as in
    build.rs:155–156 and EcmpEventLog.lean:1050–1053. The hypotheses
    deliberately permit more configurations than the policy validator. -/
theorem structural_grid (g : Grid) (p : PairingPolicy) (ids : Rack) (fc : Nat)
    (grid : 0 < g.val.length) (bound : fc ≤ ids.val.length) (fits : Fits g p)
    (uniform : (matrix g).all (·.size == ((matrix g)[0]!).size) = true)
    (all : ∀ x ∈ ids.val.take fc, Attached g x) :
    let w := g.val[0].len
    ∃ t pairs, ragged g.val w = ok false ∧
      (cells g.val.length w.val).foldlM (put g) [] = ok t ∧
      positions t = inlinePositions (matrix g) ((matrix g)[0]!).size ∧
      collect t p g w (ids.val.take fc) = ok (.Ok pairs) ∧
      inlinePairs (matrix g) ((matrix g)[0]!).size (hosts ids) (policy p) fc =
        some pairs.toArray ∧ pairs.length = fc := by
  have dim : ((matrix g)[0]!).size = g.val[0].len.val := by
    rw [rack_value g _ grid]
    simp [hosts]
  rw [dim] at uniform
  have checked := (width_check g g.val[0].len).1
  rw [uniform] at checked
  obtain ⟨t, pairs, built, table, run, shape, size⟩ :=
    structural_refines g g.val[0].len p ids fc bound checked fits all
  rw [dim]
  exact ⟨t, pairs, checked, built, table, run, shape, size⟩

end PairingProof
