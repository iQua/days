import Proof.RoundRobin.Guard
import Proof.RoundRobin.Refill

/-! Match the live unbounded scan to the first payable move.
Every pass either reaches that move, advances one class, or reports
the checked overflow prescribed by the reference. -/

namespace RoundProof.Drr

open Aeneas Aeneas.Std Result
open Aeneas.Std.alloc.vec (Vec)
open LeanGuard.Days.Semantics
open RustTime.image RustTime.model RustTime.scalar

abbrev Run := Result (core.result.Result (Option (Usize × U128)) ExecutionError × DrrSchedulerState)

/-- Reassemble the state from the two mutable fields returned by the loop. -/
def result (q : Vec U64) (run : LoopRun) : Run := do
  let (r, d, cursor) ← run
  ok (r, ⟨q, d, cursor⟩)

/-- State immediately after selection. Drain still has to consult the
physical queue, which the selector cannot see. -/
def debited (s : State) (v : Nat) (p : Packet) : List Nat :=
  let i := position s v
  ((paid s v).set! i ((paid s v)[i]! - p.sizeBytes)).toList

def Answer (s : State) (v : Nat) (p : Packet) (q : Vec U64) (xs : Slice PacketDescriptor)
    (node : U64) (run : Run) : Prop :=
  (Fits s v ∧ ∃ rank steps x after,
    run = ok (.Ok (some (rank, steps)), after) ∧ xs.val[rank.val]? = some x ∧
    packet x = p ∧ steps.val = v ∧ after.quanta_bytes = q ∧
    after.current_class.val = position s v ∧ values after.deficits_bytes = debited s v p) ∨
  (¬Fits s v ∧ ∃ after, run = ok (.Err (.InvalidSchedulerState node), after))

variable {s : State} {t v : Nat} {p : Packet} {d q : Vec U64} {xs : Slice PacketDescriptor}
  {current : Usize} {steps : U128}

private theorem debit (fixed : Fixed s q xs) (valid : Valid s) (width : s.credit.size = s.count)
    (first : First s v p) (h : Holds s v d) (index : current.val = position s v)
    (count : steps.val = v) (cursor node : U64) :
    Answer s v p q xs node
      (result q (attempt current q d cursor xs node steps)) := by
  have inside : current.val < s.count := index ▸ position_lt valid v
  have bound : current.val < d.len.val := inside.trans_eq h.width.symm
  obtain ⟨o, scan, found⟩ := head_refines xs q.len current (inside.trans_eq fixed.count.symm)
  rw [fixed.heads, index, first.1.1] at found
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
    · simp only [result, attempt, scan, bind_ok, Slice.index_usize, Slice.getElem?_Usize_eq,
        pos, get, Vec.index_mut_usize, bind_tc_ok, uncurry, UScalar.le_equiv,
        enough, ↓reduceIte, sub, lift]
    · change values (d.set current left) = debited s v (packet x)
      rw [← @List.toList_toArray _ (values (d.set current left)), array_set _ _ _ bound,
        h.paid_eq valid first width, diff.1, ← val, index]
      rfl

private theorem miss (fixed : Fixed s q xs) (valid : Valid s) (first : First s v p)
    (h : Holds s t d) (index : current.val = position s t)
    (early : t < v) (cursor node : U64) (k : U128) :
    attempt current q d cursor xs node k =
      advance current q d cursor xs node k := by
  have inside : current.val < s.count := index ▸ position_lt valid t
  obtain ⟨o, scan, found⟩ := head_refines xs q.len current (inside.trans_eq fixed.count.symm)
  rw [attempt, scan, bind_ok]
  cases o with
  | none => rfl
  | some rank =>
    obtain ⟨x, pos, head⟩ := found
    rw [fixed.heads, index] at head
    obtain ⟨credit, get, val⟩ := word d current (inside.trans_eq h.width.symm)
    have short : ¬ x.size_bytes.val ≤ credit.val := by
      intro enough
      rw [← val, h.atClass current.val inside, index, balance, head] at enough
      exact (Nat.not_le_of_lt early) (first.2 t (packet x) ⟨head, enough⟩)
    simp only [Slice.index_usize, Slice.getElem?_Usize_eq, pos, bind_ok, get, UScalar.le_equiv,
      short, ↓reduceIte]

theorem loop_refines {d : Vec U64} {t : Nat} {current : Usize} {steps : U128}
    (fixed : Fixed s q xs) (valid : Valid s) (width : s.credit.size = s.count)
    (first : First s v p) (limit : v < 2^128)
    (h : Holds s (t-1) d) (index : current.val = position s t)
    (upto : t ≤ v) (count : steps.val = t) (cursor node : U64) :
    Answer s v p q xs node
      (result q (round_robin.drr_loop current q d cursor xs node q.len steps)) := by
  rcases refill_refines fixed valid current index steps count h cursor node with
    ⟨after, paid, run⟩ | ⟨overflow, error⟩
  · rw [run]
    rcases upto.eq_or_lt with rfl | early
    · exact debit fixed valid width first paid index count cursor node
    rw [miss fixed valid first paid index early, advance]
    have inside : current.val < q.len.val := by
      rw [fixed.count, index]
      exact position_lt valid t
    obtain ⟨j, add, _, mod, _⟩ := cursor_step current q.len inside
    obtain ⟨k, plus, inc⟩ := Protocols.success (U128.add_spec (x := steps) (y := 1#u128) (by
      rw [U128.max_eq, show (1#u128).val = 1 by rfl]
      omega))
    change k.val = steps.val + 1 at inc
    rw [count] at inc
    rw [fixed.count, index, position, Nat.mod_add_mod, Nat.add_assoc] at mod
    simp only [add, plus, bind_ok, UScalar.eq_equiv, fixed.count]
    split
    · rename_i last
      rw [ite_eq_left last] at mod
      exact loop_refines fixed valid width first limit paid
        (current := 0#usize) (t := t+1) (by simpa [position] using mod) early inc cursor node
    · rename_i more
      rw [ite_eq_right more] at mod
      exact loop_refines (t := t+1) fixed valid width first limit paid mod early inc cursor node
  · rw [error]
    exact .inr ⟨fun fits => overflow (fits_before valid upto fits), ⟨q, d, cursor⟩,
      by simp only [result, bind_ok, uncurry]⟩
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
  have lt : position s v < q.len.val := by
    rw [fixed.count]
    exact position_lt valid v
  have limit := scan_bound valid first (fixed.count ▸ class_count_bound q.len)
    (head_width xs _ _ _ lt (by rw [fixed.heads]; exact first.1.1))
  refine ⟨v, p, first, ?_⟩
  simp only [round_robin.drr, guard_pass wf, bind_ok, lift, ↓reduceIte]
  exact loop_refines fixed valid width first limit (holds_initial xs wf)
    (current := UScalar.cast .Usize cursor) (t := 0)
    (by rw [narrow bound, position_zero valid]; rfl)
    (Nat.zero_le _) (steps := 0#u128) rfl cursor node

end RoundProof.Drr
