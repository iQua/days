import Proof.Pairing.Access

namespace PairingProof

open Aeneas Aeneas.Std Result RustPairing RustPairing.topos.build
open LeanGuard.Days.MechanismEventLog.EcmpLog

def policy : PairingPolicy → Pairing
  | .SwitchOffsetHalf => .switchOffsetHalf
  | .SameSwitchNext => .sameSwitchNext
  | .Random => .random

/-- The member equation in checkFlowSets, EcmpEventLog.lean:1067–1073.
    The caller rejects Random before the structural callback runs. -/
def expected (p : Pairing) (g : Matrix) (pos : Positions) (switches width src : Nat) :
    Option (Nat × Nat) := do
  let (sw, ord) ← pos.get? src
  let dst := match p with
    | .switchOffsetHalf => (g[(sw + switches / 2) % switches]!)[ord]!
    | .sameSwitchNext => (g[sw]!)[(ord + 1) % width]!
    | .random => src
  return (src, dst)

def Valid (g : Grid) (i j : Nat) : Prop :=
  ∃ hi : i < g.val.length, j < g.val[i].val.length

/-- Branch-local arithmetic and indexing conditions. The unused dimension
    is unconstrained. Neither even switch count nor uniform widths are
    needed for the callback equation. -/
def Ready (g : Grid) (sw ord switches width : Nat) : PairingPolicy → Prop
  | .Random => False
  | .SwitchOffsetHalf => switches ≠ 0 ∧ sw + switches / 2 ≤ Usize.max ∧
      Valid g ((sw + switches / 2) % switches) ord
  | .SameSwitchNext => width ≠ 0 ∧ ord + 1 ≤ Usize.max ∧
      Valid g sw ((ord + 1) % width)

theorem cell (g : Grid) (i j : Usize) (valid : Valid g i.val j.val) :
    ∃ row dst,
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Rack) g i = ok row ∧
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Usize) row j = ok dst ∧
      dst.val = ((matrix g)[i.val]!)[j.val]! := by
  obtain ⟨hi, hj⟩ := valid
  refine ⟨_, _, vector g i hi, vector _ j hj, ?_⟩
  rw [rack_value g _ hi, host_value _ _ hj]

variable (t : Table) (p : PairingPolicy) (g : Grid) (s w src : Usize)

theorem missing (absent : lookup t src = none) :
    structural (t, p, g, s, w) src = fail .panic ∧
    expected (policy p) (matrix g) (positions t) s.val w.val src.val = none := by
  obtain ⟨run, pos⟩ := map_index t src
  rw [absent] at run pos
  unfold index at run
  constructor
  · simp [structural, HostAttachments.structural_flow_pairs.closure.Insts.CoreOpsFunctionFnMutTupleUsizeResultPairUsizeUsizeString.call_mut,
      run]
  · unfold expected
    rw [pos]
    rfl

theorem refused :
    structural (t, .Random, g, s, w) src = fail .panic := by
  have run := (map_index t src).1
  unfold index at run
  cases pick : lookup t src <;> rw [pick] at run <;>
    simp [structural, HostAttachments.structural_flow_pairs.closure.Insts.CoreOpsFunctionFnMutTupleUsizeResultPairUsizeUsizeString.call_mut,
      run, Aeneas.Std.uncurry]

theorem member (sw ord : Usize) (found : lookup t src = some (sw, ord))
    (ready : Ready g sw.val ord.val s.val w.val p) :
    ∃ dst, structural (t, p, g, s, w) src = ok (.Ok (src, dst), (t, p, g, s, w)) ∧
      expected (policy p) (matrix g) (positions t) s.val w.val src.val = some (src.val, dst.val) := by
  obtain ⟨run, pos⟩ := map_index t src
  rw [found] at run pos
  unfold index at run
  simp only [structural, HostAttachments.structural_flow_pairs.closure.Insts.CoreOpsFunctionFnMutTupleUsizeResultPairUsizeUsizeString.call_mut,
    run, bind_ok, Aeneas.Std.uncurry, expected, pos, pair, Option.map_some, Option.bind_eq_bind, Option.bind]
  cases p with
  | Random => exact False.elim ready
  | SwitchOffsetHalf =>
    obtain ⟨nz, safe, valid⟩ := ready
    obtain ⟨half, div, hv⟩ := Protocols.success (Usize.div_spec s (y := 2#usize) (by decide))
    rw [show (2#usize).val = 2 by rfl] at hv
    obtain ⟨sum, i, add, rem, ix⟩ := cycle sw half s nz (by rw [hv]; exact safe)
    rw [hv] at ix
    obtain ⟨row, dst, first, second, value⟩ := cell g i ord (by rw [ix]; exact valid)
    rw [ix] at value
    exact ⟨dst, by simp only [div, add, rem, first, second, bind_ok]; rfl, by rw [value]; rfl⟩
  | SameSwitchNext =>
    obtain ⟨nz, safe, valid⟩ := ready
    obtain ⟨sum, j, add, rem, ix⟩ := cycle ord 1#usize w nz safe
    rw [show (1#usize).val = 1 by rfl] at ix
    obtain ⟨row, dst, first, second, value⟩ := cell g sw j (by rw [ix]; exact valid)
    rw [ix] at value
    exact ⟨dst, by simp only [first, add, rem, second, bind_ok]; rfl, by rw [value]; rfl⟩

/-- The random distinct-source callback after shuffling, build.rs:276–281.
    This holds for any offset that permits the checked addition. -/
theorem shuffled (v : Rack) (off i : Usize) (valid : i.val < v.val.length)
    (safe : i.val + off.val ≤ Usize.max) :
    ∃ a b, sample (v, off) i = ok ((a, b), (v, off)) ∧
      (a.val, b.val) = ((hosts v)[i.val]!, (hosts v)[(i.val + off.val) % (hosts v).size]!) := by
  have size : v.len.val = v.val.length := alloc.vec.Vec.len_val v
  have nz : v.len.val ≠ 0 := by omega
  obtain ⟨sum, j, add, rem, ix⟩ := cycle i off v.len nz safe
  rw [size] at ix
  have valid' : j.val < v.val.length := by rw [ix]; exact Nat.mod_lt _ (by omega)
  refine ⟨v.val[i.val], v.val[j.val], ?_, ?_⟩
  · simp only [sample, HostAttachments.sample_flow_pairs_from.closure_1.Insts.CoreOpsFunctionFnMutTupleUsizePairUsizeUsize.call_mut,
      vector v i valid, bind_ok, add, rem, vector v j valid', Aeneas.Std.uncurry]
    rfl
  · rw [host_value v _ valid, show (hosts v).size = v.val.length by simp [hosts],
      ← ix, host_value v _ valid']

end PairingProof
