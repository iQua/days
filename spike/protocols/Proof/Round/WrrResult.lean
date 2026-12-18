import Proof.Round.Retire

namespace RoundProof.Wrr

open Aeneas Aeneas.Std Result
open Aeneas.Std.alloc.vec (Vec)
open LeanGuard.Days.Semantics
open RustRound.image (PacketDescriptor)

theorem location {head : Head} {weights : Counters} {n fuel i : Nat}
    {sent : Counters} {p : Packet} {j : Nat} {after : List Nat} (current : i < n)
    (hit : visit head weights n fuel sent i = some (p, j, after)) :
    j < n ∧ head j = some p ∧ after.length = sent.size := by
  induction fuel generalizing i sent with
  | zero => contradiction
  | succ fuel ih =>
    have advance (miss : visit head weights n fuel (sent.set! i 0) ((i + 1) % n) =
        some (p, j, after)) : j < n ∧ head j = some p ∧ after.length = sent.size := by
      have result := ih (Nat.mod_lt _ (by omega)) miss
      rwa [_root_.Array.size_set!] at result
    rw [visit] at hit
    split at hit
    next =>
      cases live : head i with
      | none => rw [live] at hit; exact advance hit
      | some x =>
        rw [live] at hit
        cases hit
        exact ⟨current, live, by simp⟩
    next => exact advance hit

/-- The actual scheduler selection and the class index witness agree for
    every eligible slice, initial cursor and sent vector of valid shape.
    There is no upper bound assumption on a class's existing count. -/
theorem select_refines (line : Nat) (waiting : List Packet) (weights sent : Vec U64)
    (cursor : U64) (xs : Slice PacketDescriptor)
    (valid : Valid (values weights) (values sent) cursor.val) (nonempty : xs.val ≠ []) :
    ∃ c j x after,
      wrrHead xs weights.len c = ok (some j) ∧ xs.val[j.val]? = some x ∧
      xs.val.findIdx? (belongs weights.len c) = some j.val ∧ after.length = weights.len.val ∧
      LeanGuard.Days.Scheduler.State.select (.wrr (values weights) cursor.val (values sent))
        line waiting (xs.val.map packet) = .ok (.wrr (values weights) c.val after, x.id.val) ∧
      ∀ fuel ≥ 2 * weights.len.val,
        visit (modelHeads xs weights.len) (values weights).toArray weights.len.val
            fuel (values sent).toArray cursor.val = some (packet x, c.val, after) := by
  obtain ⟨⟨p, i, after⟩, result, visit_eq⟩ :=
    winner line cursor.val (values weights) (values sent) xs weights.len _ (length_eq _)
      (heads_refine _ _) valid nonempty
  have current : cursor.val < weights.len.val := by rw [← length_eq]; exact valid.1
  obtain ⟨lt, live, width⟩ := location current (visit_eq _ (Nat.le_refl _))
  obtain ⟨c, j, x, rfl, _, wrr, mem, rfl, first⟩ :=
    head_position xs weights.len i p lt live
  refine ⟨c, j, x, after, wrr, mem, first, ?_, ?_, visit_eq⟩
  · rw [width, List.size_toArray, valid.2.1, length_eq]
  · simp only [LeanGuard.Days.Scheduler.State.select, result]
    rfl

end RoundProof.Wrr

namespace RoundProof

open LeanGuard.Days.Semantics
open LeanGuard.Shared (require)

theorem invalid (line cursor : Nat) (weights counts : List Nat)
    (waiting eligible : List Packet) (bad : ¬ Wrr.Valid weights counts cursor) :
    LeanGuard.Days.Semantics.Wrr.schedule line weights counts cursor eligible =
        .error s!"line {line}: {"invalid WRR state"}" ∧
    LeanGuard.Days.Semantics.Drr.schedule line weights counts cursor waiting eligible =
        .error s!"line {line}: {"invalid DRR state"}" := by
  have failed : (decide (cursor < weights.length) && counts.length == weights.length &&
      weights.all (fun x => decide (x > 0))) = false := by
    apply Bool.eq_false_iff.mpr
    unfold Ne
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, List.all_eq_true, and_assoc]
    exact bad
  unfold LeanGuard.Days.Semantics.Wrr.schedule LeanGuard.Days.Semantics.Drr.schedule
  simp only [failed, require, Bool.false_eq_true, ↓reduceIte]
  exact ⟨rfl, rfl⟩

end RoundProof
