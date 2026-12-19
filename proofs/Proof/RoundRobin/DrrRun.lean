import Proof.RoundRobin.Guard
import Proof.RoundRobin.Refill

/-! Match the live unbounded scan to the minimum absolute visit.
Every pass either reaches that visit, advances one class, or reports
the checked overflow prescribed by the reference. -/

namespace RoundProof.Drr

open Aeneas Aeneas.Std Result
open Aeneas.Std.alloc.vec (Vec)
open LeanGuard.Days.Semantics
open RustTime.image RustTime.model RustTime.scalar

abbrev Run := Result (core.result.Result (Option (Usize × U128)) ExecutionError × DrrSchedulerState)

/-- State immediately after selection. Drain still has to consult the
physical queue, which the selector cannot see. -/
def debited (s : State) (v : Nat) (p : Packet) : List Nat :=
  let i := v % s.count
  ((paid s v).set! i ((paid s v)[i]! - p.sizeBytes)).toList

def Answer (s : State) (v : Nat) (p : Packet) (q : Vec U64) (xs : Slice PacketDescriptor)
    (node : U64) (run : Run) : Prop :=
  (Fits s v ∧ ∃ rank steps x after,
    run = ok (.Ok (some (rank, steps)), after) ∧ xs.val[rank.val]? = some x ∧
    packet x = p ∧ steps.val = v - s.cursor ∧ after.quanta_bytes = q ∧
    after.current_class.val = v % s.count ∧ values after.deficits_bytes = debited s v p) ∨
  (¬Fits s v ∧ ∃ after, run = ok (.Err (.InvalidSchedulerState node), after))

variable {s : State} {t v : Nat} {p : Packet} {d q : Vec U64} {xs : Slice PacketDescriptor}
  {current : Usize} {steps : U128}

private theorem debit (fixed : Fixed s q xs) (valid : Valid s) (width : s.credit.size = s.count)
    (first : First s v p) (h : Holds s v d) (index : current.val = v % s.count)
    (count : steps.val = v - s.cursor) (cursor node : U64) :
    Answer s v p q xs node
      (round_robin.drr_loop current ⟨q, d, cursor⟩ xs node q.len steps) := by
  have inside : current.val < s.count := index ▸ Nat.mod_lt _ (Nat.zero_lt_of_lt valid.1)
  have bound : current.val < d.len.val := inside.trans_eq h.width.symm
  obtain ⟨o, scan, found⟩ := head_refines xs q.len current (inside.trans_eq fixed.count.symm)
  rw [fixed.heads, index, first.1.2.1] at found
  cases o with
  | none => contradiction
  | some rank =>
    obtain ⟨x, pos, xp⟩ := found
    obtain rfl := Option.some.inj xp
    obtain ⟨credit, get, val⟩ := word d current bound
    rw [h.paid_eq valid first width] at val
    have enough : x.size_bytes.val ≤ credit.val := by
      rw [← val, index]
      exact no_underflow valid first width
    obtain ⟨left, sub, diff⟩ := Protocols.success (U64.sub_spec enough)
    refine .inl ⟨h.fits, rank, steps, x, ⟨q, d.set current left, UScalar.cast .U64 current⟩,
      ?_, pos, rfl, count, rfl, (widen _).trans index, ?_⟩
    · rw [round_robin.drr_loop]
      simp only [scan, bind_ok, Slice.index_usize, Slice.getElem?_Usize_eq, pos, get,
        Vec.index_slice_index, Vec.index_mut_slice_index, Vec.index_mut_usize, bind_tc_ok, uncurry, UScalar.le_equiv,
        enough, ↓reduceIte, sub, lift]
    · change values (d.set current left) = debited s v (packet x)
      rw [← @List.toList_toArray _ (values (d.set current left)), array_set _ _ _ bound,
        h.paid_eq valid first width, diff.1, ← val, index]
      rfl

/-- The common continuation of the two compiler branches for a skipped
class. Only the scheduler's extracted refill and recursive call occur. -/
private def advance (i : Usize) (state : DrrSchedulerState) (xs : Slice PacketDescriptor)
    (node : U64) (n : Usize) (k : U128) : Run := do
  let j ← i + 1#usize
  let next ← k + 1#u128
  if j = n then
    let (r, state') ← round_robin.refill state xs node
    let cf ← core.result.Result.Insts.CoreOpsTry.branch r
    match cf with
    | core.ops.control_flow.ControlFlow.Continue _ =>
      round_robin.drr_loop 0#usize state' xs node n next
    | core.ops.control_flow.ControlFlow.Break residual =>
      let err ← core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
        (Option (Usize × U128)) (core.convert.FromSame ExecutionError) residual
      ok (err, state')
  else round_robin.drr_loop j state xs node n next

private theorem miss (fixed : Fixed s q xs) (valid : Valid s) (first : First s v p)
    (h : Holds s t d) (index : current.val = t % s.count)
    (start : s.cursor ≤ t) (early : t < v) (cursor node : U64) (k : U128) :
    round_robin.drr_loop current ⟨q, d, cursor⟩ xs node q.len k =
      advance current ⟨q, d, cursor⟩ xs node q.len k := by
  have inside : current.val < s.count := index ▸ Nat.mod_lt _ (Nat.zero_lt_of_lt valid.1)
  obtain ⟨o, scan, found⟩ := head_refines xs q.len current (inside.trans_eq fixed.count.symm)
  rw [round_robin.drr_loop, scan, bind_ok]
  cases o with
  | none => rfl
  | some rank =>
    obtain ⟨x, pos, head⟩ := found
    rw [fixed.heads, index] at head
    obtain ⟨credit, get, val⟩ := word d current (inside.trans_eq h.width.symm)
    have short : ¬ x.size_bytes.val ≤ credit.val := by
      intro enough
      rw [← val, h.atClass current.val inside, index, balance, head] at enough
      exact (Nat.not_le_of_lt early) (first.2 t (packet x) ⟨start, head, enough⟩)
    simp only [Slice.index_usize, Slice.getElem?_Usize_eq, pos, bind_ok, Vec.index_slice_index,
      get, UScalar.le_equiv, short, ↓reduceIte]
    rfl

theorem loop_refines {d : Vec U64} {t : Nat} {current : Usize} {steps : U128}
    (fixed : Fixed s q xs) (valid : Valid s) (width : s.credit.size = s.count)
    (first : First s v p) (limit : v < 2^128)
    (h : Holds s t d) (index : current.val = t % s.count)
    (start : s.cursor ≤ t) (upto : t ≤ v) (count : steps.val = t - s.cursor)
    (cursor node : U64) :
    Answer s v p q xs node
      (round_robin.drr_loop current ⟨q, d, cursor⟩ xs node q.len steps) := by
  rcases upto.eq_or_lt with rfl | early
  · exact debit fixed valid width first h index count cursor node
  rw [miss fixed valid first h index start early, advance]
  have inside : current.val < q.len.val := by
    rw [fixed.count, index]
    exact Nat.mod_lt _ (Nat.zero_lt_of_lt valid.1)
  obtain ⟨j, add, step, mod, _⟩ := cursor_step current q.len inside
  obtain ⟨k, plus, inc⟩ := Protocols.success (U128.add_spec (x := steps) (y := 1#u128) (by
    rw [U128.max_eq, show (1#u128).val = 1 by rfl]
    omega))
  change k.val = steps.val + 1 at inc
  have counted : k.val = t+1 - s.cursor := by omega
  rw [fixed.count, index, Nat.mod_add_mod] at mod
  simp only [add, plus, bind_ok, UScalar.eq_equiv, fixed.count]
  split
  case isFalse =>
    rename_i different
    rw [ite_eq_right different] at mod
    have next := h.next (by rw [← mod]; omega)
    exact loop_refines fixed valid width first limit next mod (by omega) (by omega) counted cursor node
  case isTrue =>
    rename_i last
    rw [ite_eq_left last] at mod
    have call := refill_refines fixed node mod.symm 0#usize (d := d) (by simpa using h.start)
    simp only [round_robin.refill]
    rcases call with ⟨after, okRun, more⟩ | ⟨after, err, overflow⟩
    · simp only [okRun, bind_ok, uncurry, core.result.Result.Insts.CoreOpsTry.branch]
      exact loop_refines fixed valid width first limit more
        (current := 0#usize) (by simpa using mod) (by omega) (by omega) counted cursor node
    · simp only [err, bind_ok, uncurry, core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame.from, bind_tc_ok]
      exact .inr ⟨fun fits => overflow (fits_before valid early fits), _, rfl⟩
termination_by v - t
decreasing_by all_goals omega

theorem drr_refines (q d : Vec U64) (cursor node : U64) (xs : Slice PacketDescriptor)
    (wf : WellFormed (values q) (values d) cursor.val) (live : xs.val ≠ []) :
    let s := initial (values q) (values d) cursor.val (xs.val.map packet)
    ∃ v p, First s v p ∧ Answer s v p q xs node (round_robin.drr ⟨q,d,cursor⟩ xs node) := by
  let s := initial (values q) (values d) cursor.val (xs.val.map packet)
  obtain ⟨v, p, first⟩ := first_exists wf (xs.val.map packet) (by simpa using live)
  have fixed : Fixed s q xs := fixed_initial q d cursor xs
  have valid : Valid s := valid_initial _ _ _ _ wf
  have bound : cursor.val < q.len.val := by rw [fixed.count]; exact valid.1
  have width : s.credit.size = s.count := by simpa [s, initial] using wf.2.1
  have lt : v % s.count < q.len.val := by
    rw [fixed.count]
    exact Nat.mod_lt _ (Nat.zero_lt_of_lt valid.1)
  have limit := scan_bound valid first (fixed.count ▸ class_count_bound q.len)
    (head_width xs _ _ _ lt (by rw [fixed.heads]; exact first.1.2.1))
  refine ⟨v, p, first, ?_⟩
  simp only [round_robin.drr, guard_pass wf, bind_ok, lift, ↓reduceIte]
  exact loop_refines fixed valid width first limit (holds_initial xs wf)
    (current := UScalar.cast .Usize cursor)
    (by rw [narrow bound, Nat.mod_eq_of_lt (show cursor.val < s.count from valid.1)])
    le_rfl first.1.1 (steps := 0#u128) (by simp [s, initial]) cursor node

end RoundProof.Drr
