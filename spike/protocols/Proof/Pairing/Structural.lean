import Proof.Pairing.Grid

namespace PairingProof

open Aeneas Aeneas.Std Result RustPairing RustPairing.topos.build

private theorem covers (m : Matrix) (is : List (Nat × Nat)) (t : Positions) (q : Nat)
    (h : (t.get? q).isSome ∨ ∃ ij ∈ is, (m[ij.1]!)[ij.2]! = q) :
    ((is.foldl (insertPos m) t).get? q).isSome := by
  induction is generalizing t with
  | nil => simpa using h
  | cons ij rest ih =>
    rw [List.foldl_cons]
    apply ih
    rw [insertPos, _root_.Std.HashMap.get?_insert]
    split
    next => exact .inl rfl
    next miss =>
      rcases h with seen | ⟨xy, mem, atKey⟩
      · exact .inl seen
      rcases List.mem_cons.mp mem with rfl | mem
      · exact False.elim (miss (beq_iff_eq.mpr atKey))
      · exact .inr ⟨xy, mem, atKey⟩

def Attached (g : Grid) (src : Usize) : Prop := ∃ r ∈ g.val, src ∈ r.val

theorem present (g : Grid) (w src : Usize) (uniform : Uniform g w)
    (attached : Attached g src) :
    ((posTable (matrix g) w.val).get? src.val).isSome := by
  obtain ⟨r, mem, occurs⟩ := attached
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp mem
  obtain ⟨j, hj, found⟩ := List.mem_iff_getElem.mp occurs
  unfold posTable
  apply covers
  right
  refine ⟨(i, j), ?_, ?_⟩
  · rw [uniform _ (List.getElem_mem hi)] at hj
    have size : (matrix g).size = g.val.length := by simp [matrix]
    simp [cells, hi, hj, size]
  · change ((matrix g)[i]!)[j]! = src.val
    rw [rack_value g _ hi, host_value _ _ hj, found]

def Fits (g : Grid) (p : PairingPolicy) : Prop :=
  p ≠ .Random ∧ (p = .SwitchOffsetHalf →
    g.val.length + g.val.length / 2 ≤ Usize.max + 1)

theorem valid (g : Grid) (w : Usize) (p : PairingPolicy) (uniform : Uniform g w)
    (fits : Fits g p) (i j : Nat) (atCell : Valid g i j) :
    Ready g i j g.len.val w.val p := by
  obtain ⟨hi, hj⟩ := atCell
  have bound := g.val[i].property
  rw [uniform _ (List.getElem_mem hi)] at hj bound
  have size : g.len.val = g.val.length := alloc.vec.Vec.len_val g
  rw [size]
  cases p with
  | Random => exact False.elim (fits.1 rfl)
  | SwitchOffsetHalf =>
    have safe := fits.2 rfl
    have lt := Nat.mod_lt (i + g.val.length / 2) (show 0 < g.val.length by omega)
    refine ⟨by omega, by omega, lt, ?_⟩
    rw [uniform _ (List.getElem_mem lt)]
    exact hj
  | SameSwitchNext =>
    refine ⟨by omega, by omega, hi, ?_⟩
    rw [uniform _ (List.getElem_mem hi)]
    exact Nat.mod_lt _ (by omega)

/-- The structural callback returns Result. The driver below preserves
    the first error and otherwise appends each pair in source order. -/
def collect (t : Table) (p : PairingPolicy) (g : Grid) (w : Usize) :
    List Usize → Result (core.result.Result (List (Nat × Nat)) String)
  | [] => ok (.Ok [])
  | src :: rest => do
    let r ← structural (t, p, g, g.len, w) src
    match r.1 with
    | .Err e => ok (.Err e)
    | .Ok x =>
      let tail ← collect t p g w rest
      match tail with
      | .Err e => ok (.Err e)
      | .Ok xs => ok (.Ok (pair x :: xs))

/-- Fold of the member equations at EcmpEventLog.lean:1065–1074 over the
    already selected host IDs. -/
def members (g : Grid) (w : Usize) (p : PairingPolicy) (sources : List Usize) :=
  (sources.map UScalar.val).mapM
    (expected (policy p) (matrix g) (posTable (matrix g) w.val) (matrix g).size w.val)

theorem collect_members (t : Table) (g : Grid) (w : Usize) (p : PairingPolicy)
    (uniform : Uniform g w) (fits : Fits g p) (sound : Sound g t)
    (same : positions t = posTable (matrix g) w.val)
    (sources : List Usize) (all : ∀ x ∈ sources, Attached g x) :
    ∃ pairs, collect t p g w sources = ok (.Ok pairs) ∧
      members g w p sources = some pairs ∧ pairs.length = sources.length := by
  induction sources with
  | nil => exact ⟨[], rfl, rfl, rfl⟩
  | cons src rest ih =>
    obtain ⟨tail, run, ref, count⟩ := ih (fun x h => all x (List.mem_cons_of_mem _ h))
    have got := present g w src uniform (all src List.mem_cons_self)
    rw [← same, (map_index t src).2] at got
    cases hit : lookup t src with
    | none => simp [hit] at got
    | some coord =>
      obtain ⟨sw, ord⟩ := coord
      have ready := valid g w p uniform fits _ _ (sound _ _ _ hit).1
      obtain ⟨dst, step, expectedStep⟩ := member t p g g.len w src sw ord hit ready
      have size : g.len.val = (matrix g).size := by simp [matrix]
      rw [size, same] at expectedStep
      refine ⟨(src.val, dst.val) :: tail, ?_, ?_, by simp [count]⟩
      · rw [collect, step]
        erw [bind_ok]
        simp only [run, bind_ok, pair]
      · unfold members at *
        rw [List.map_cons, List.mapM_cons, expectedStep, ref]
        rfl

theorem structural_batch (g : Grid) (w : Usize) (p : PairingPolicy)
    (widths_ok : ragged g.val w = ok false) (fits : Fits g p)
    (sources : List Usize) (all : ∀ x ∈ sources, Attached g x) :
    ∃ t pairs, (cells g.val.length w.val).foldlM (put g) [] = ok t ∧
      positions t = posTable (matrix g) w.val ∧
      collect t p g w sources = ok (.Ok pairs) ∧ members g w p sources = some pairs ∧
      pairs.length = sources.length := by
  have uniform := (width_check g w).2.mp widths_ok
  obtain ⟨t, built, same, sound⟩ := grid_positions g w uniform
  obtain ⟨out, proof⟩ := collect_members t g w p uniform fits sound same sources all
  exact ⟨t, out, built, same, proof⟩

end PairingProof
