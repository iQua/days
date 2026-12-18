import Proof.Pairing.Member

namespace PairingProof

open Aeneas Aeneas.Std Result RustPairing RustPairing.topos.build

/-- Hand composition of the generated attachment_grid width predicate
    with short-circuiting iteration. -/
def ragged (rows : List Rack) (w : Usize) : Result Bool :=
  rows.anyM (fun row => do let r ← differs w row; ok r.1)

theorem widths (rows : List Rack) (w : Usize) :
    ragged rows w = ok (!(rows.map hosts).all (·.size == w.val)) := by
  induction rows with
  | nil => rfl
  | cons row rows ih =>
    unfold ragged at *
    rw [List.anyM_cons, width]
    erw [bind_ok, bind_tc_ok, ih]
    cases h : (hosts row).size == w.val <;> simp [h]
    rfl

def Uniform (g : Grid) (w : Usize) : Prop :=
  ∀ row ∈ g.val, row.val.length = w.val

theorem width_check (g : Grid) (w : Usize) :
    ragged g.val w = ok (!((matrix g).all (·.size == w.val))) ∧
    (ragged g.val w = ok false ↔ Uniform g w) := by
  rw [widths]
  constructor
  · rw [matrix, List.all_toArray]
  · simp [Uniform, List.all_eq_true, hosts]

/-- Flatten the two switch-major loops in EcmpEventLog.lean:1060–1064. -/
def cells (switches width : Nat) : List (Nat × Nat) :=
  (List.range switches).flatMap fun i => (List.range width).map (fun j => (i, j))

def insertPos (m : Matrix) (t : Positions) (ij : Nat × Nat) : Positions :=
  t.insert ((m[ij.1]!)[ij.2]!) ij

def posTable (m : Matrix) (w : Nat) : Positions :=
  (cells m.size w).foldl (insertPos m) {}

def rank (v : alloc.vec.Vec α) (i : Nat) (hi : i < v.val.length) : Usize :=
  Usize.ofNatCore i (by scalar_tac)

theorem rank_val (v : alloc.vec.Vec α) (i : Nat) (hi : i < v.val.length) :
    (rank v i hi).val = i := by simp [rank]

/-- The hand-composed table records writes newest first, with first-hit
    lookup. This gives the update semantics of the nested insertions. -/
def put (g : Grid) (t : Table) (ij : Nat × Nat) : Result Table := do
  if hi : ij.1 < g.val.length then
    let row := g.val[ij.1]
    if hj : ij.2 < row.val.length then
      let output ← locate (rank g ij.1 hi) (rank row ij.2 hj, row.val[ij.2])
      ok (output.1 :: t)
    else fail .arrayOutOfBounds
  else fail .arrayOutOfBounds

def Sound (g : Grid) (t : Table) : Prop :=
  ∀ q sw ord, lookup t q = some (sw, ord) →
    Valid g sw.val ord.val ∧ ((matrix g)[sw.val]!)[ord.val]! = q.val

theorem insert_cell (g : Grid) (t : Table) (i j : Nat)
    (well : Sound g t) (atCell : Valid g i j) :
    ∃ out, put g t (i, j) = ok out ∧ positions out = insertPos (matrix g) (positions t) (i, j) ∧
      Sound g out := by
  obtain ⟨hi, hj⟩ := atCell
  let a := rank g i hi
  let b := rank g.val[i] j hj
  let host := g.val[i].val[j]
  have av : a.val = i := rank_val _ _ _
  have bv : b.val = j := rank_val _ _ _
  have entry : ((matrix g)[i]!)[j]! = host.val := by
    rw [rack_value g i hi, host_value _ j hj]
  refine ⟨(host, a, b) :: t, ?_, ?_, ?_⟩
  · simp only [put, dite_eq_left hi, dite_eq_left hj, location]
    erw [bind_ok]
  · simp only [positions, insertPos, pair, av, bv, entry]
  · intro q sw ord found
    rw [lookup] at found
    split at found
    next hit =>
      simp only [Option.some.injEq, Prod.mk.injEq] at found
      obtain ⟨rfl, rfl⟩ := found
      rw [av, bv, entry]
      exact ⟨⟨hi, hj⟩, hit⟩
    next => exact well _ _ _ found

private theorem entries (g : Grid) (t : Table) (is : List (Nat × Nat))
    (sound : Sound g t) (good : ∀ ij ∈ is, Valid g ij.1 ij.2) :
    ∃ out, is.foldlM (put g) t = ok out ∧
      positions out = is.foldl (insertPos (matrix g)) (positions t) ∧ Sound g out := by
  induction is generalizing t with
  | nil => exact ⟨t, rfl, rfl, sound⟩
  | cons ij rest ih =>
    obtain ⟨mid, step, insert, valid⟩ :=
      insert_cell g t ij.1 ij.2 sound (good ij List.mem_cons_self)
    obtain ⟨out, run, shape, final⟩ :=
      ih mid valid (fun ij h => good ij (List.mem_cons_of_mem _ h))
    refine ⟨out, ?_, ?_, final⟩
    · rw [List.foldlM_cons, step, bind_tc_ok, run]
    · rw [shape, insert, List.foldl_cons]

theorem grid_positions (g : Grid) (w : Usize) (uniform : Uniform g w) :
    ∃ t, (cells g.val.length w.val).foldlM (put g) [] = ok t ∧
      positions t = posTable (matrix g) w.val ∧ Sound g t := by
  have good (ij : Nat × Nat) (mem : ij ∈ cells g.val.length w.val) : Valid g ij.1 ij.2 := by
    simp only [cells, List.mem_flatMap, List.mem_range, List.mem_map] at mem
    obtain ⟨i, hi, j, hj, rfl⟩ := mem
    refine ⟨hi, ?_⟩
    change j < g.val[i].val.length
    rw [uniform _ (List.getElem_mem hi)]
    exact hj
  unfold posTable
  rw [show (matrix g).size = g.val.length by simp [matrix]]
  exact entries g [] _ (by simp [Sound, lookup]) good

end PairingProof
