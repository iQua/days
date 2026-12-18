import Batteries.Tactic.OpenPrivate
import LeanGuard.Days.MechanismEventLog

namespace Protocols.Candidates

open LeanGuard.Days
open private LeanGuard.Days.MechanismEventLog.checkRowCandidates
  from LeanGuard.Days.MechanismEventLog

private def allowed (retired : Std.HashSet (Nat × Nat)) (node : Nat)
    (seen : Std.HashSet Nat) (p : Semantics.Packet) : Bool :=
  0 < p.sizeBytes && p.sizeBytes < 2^64 && !seen.contains p.id && !retired.contains (node, p.id)

private def valid (retired : Std.HashSet (Nat × Nat)) (node : Nat)
    (seen : Std.HashSet Nat) (ps : List Semantics.Packet) : Prop :=
  (ps.map (·.id)).Nodup ∧ ∀ p ∈ ps, allowed retired node seen p

private theorem valid_cons (retired : Std.HashSet (Nat × Nat)) (node : Nat)
    (seen : Std.HashSet Nat) (p : Semantics.Packet) (ps : List Semantics.Packet) :
    valid retired node seen (p :: ps) ↔
      allowed retired node seen p ∧ valid retired node (seen.insert p.id) ps := by
  simp only [valid, List.map_cons, List.nodup_cons, List.mem_map, List.forall_mem_cons,
    allowed, Std.HashSet.contains_insert, Bool.and_eq_true, Bool.not_eq_true',
    Bool.or_eq_false_iff, beq_eq_false_iff_ne]
  grind

private theorem check_loop (retired : Std.HashSet (Nat × Nat)) (node selected : Nat)
    (seen : Std.HashSet Nat) (ps : List Semantics.Packet)
    (out : Std.HashSet (Nat × Nat))
    (f : Semantics.Packet → Std.HashSet Nat → Except String (ForInStep (Std.HashSet Nat)))
    (law : ∀ p seen, ∃ err, f p seen = if allowed retired node seen p then
      .ok (.yield (seen.insert p.id)) else .error err) :
    (forIn ps seen f >>= fun _ => pure (retired.insert (node, selected))) =
      .ok out ↔ valid retired node seen ps ∧ retired.insert (node, selected) = out := by
  induction ps generalizing seen with
  | nil => simp [valid, Bind.bind, Except.bind, Pure.pure, Except.pure]
  | cons p ps ih =>
    obtain ⟨err, step⟩ := law p seen
    rw [valid_cons, List.forIn_cons, step]
    cases ok : allowed retired node seen p with
    | false => simp [Bind.bind, Except.bind]
    | true =>
      simpa [Bind.bind, Except.bind, Pure.pure, Except.pure, and_assoc] using ih (seen.insert p.id)

/-- The common check in DRR and WRR records, including the exact
    retirement set. Membership of the winner is a scheduling obligation. -/
theorem check_iff (retired : Std.HashSet (Nat × Nat)) (line node selected : Nat)
    (ps : List Semantics.Packet) (out : Std.HashSet (Nat × Nat)) :
    LeanGuard.Days.MechanismEventLog.checkRowCandidates retired line node ps selected = .ok out ↔
      ((ps.map (·.id)).Nodup ∧ ∀ p ∈ ps, 0 < p.sizeBytes ∧ p.sizeBytes < 2^64 ∧
        (node, p.id) ∉ retired) ∧ retired.insert (node, selected) = out := by
  rw [LeanGuard.Days.MechanismEventLog.checkRowCandidates]
  refine Iff.trans (check_loop retired node selected ∅ ps out _ ?_) ?_
  · intro p seen
    rcases Bool.eq_false_or_eq_true (decide (0 < p.sizeBytes) && decide (p.sizeBytes < 2^64))
      with sz | sz <;>
      rcases Bool.eq_false_or_eq_true (seen.contains p.id) with dup | dup <;>
      rcases Bool.eq_false_or_eq_true (retired.contains (node, p.id)) with old | old <;>
      simp only [allowed, LeanGuard.Shared.require, sz, dup, old] <;>
      first | exact ⟨"", rfl⟩ | exact ⟨_, rfl⟩
  · simp [valid, allowed, and_assoc]

end Protocols.Candidates
