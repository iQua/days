import Proof.Round.Class

namespace RoundProof.Wrr

open LeanGuard.Days.Semantics
open LeanGuard.Shared (require)
open private LeanGuard.Days.Semantics.classHeads from LeanGuard.Days.Semantics

abbrev Pick := Packet × Nat × List Nat
abbrev Counters := Array Nat

/-- The cursor recurrence at scalar.rs:8855–8868. Only the class callback
    is extracted. Fuel counts visits, not completed rounds. -/
def visit (head : Head) (weights : Counters) (n : Nat) :
    Nat → Counters → Nat → Option Pick
  | 0, _, _ => none
  | fuel + 1, sent, current =>
    let next := visit head weights n fuel (sent.set! current 0) ((current + 1) % n)
    if sent[current]! < weights[current]! then
      match head current with
      | some p => some (p, current, (sent.set! current (sent[current]! + 1)).toList)
      | none => next
    else next

/-- A single body of the private reference loop, indexing from its
    original cursor. The last component on early exit is ignored. -/
private def step (head : Head) (weights : Counters) (n cursor offset : Nat)
    (s : Option Pick × Counters) : Except String (ForInStep (Option Pick × Counters)) :=
  let i := (cursor + offset) % n
  let sent := s.2
  let advance := pure (ForInStep.yield (none, sent.set! i 0))
  match head i with
  | some p =>
    if sent[i]! < weights[i]! then
      pure (ForInStep.done (some (p, i, (sent.set! i (sent[i]! + 1)).toList), sent))
    else advance
  | _ => advance

private theorem visits {head ref : Head} (weights : Counters) (n cursor : Nat)
    (count : 0 < n) (same : ∀ i, i < n → head i = ref i)
    (fuel start : Nat) (sent : Counters) :
    ∃ after, forIn (List.range' start fuel) (none, sent) (step ref weights n cursor) =
      .ok (visit head weights n fuel sent ((cursor + start) % n), after) := by
  induction fuel generalizing start sent with
  | zero => exact ⟨sent, rfl⟩
  | succ fuel ih =>
    let i := (cursor + start) % n
    have lt : i < n := Nat.mod_lt _ count
    obtain ⟨after, tail⟩ := ih (start + 1) (sent.set! i 0)
    have index : (i + 1) % n = (cursor + (start + 1)) % n := by
      rw [← Nat.add_assoc, ← Nat.mod_add_mod (cursor + start) n 1]
    rw [List.range'_succ, List.forIn_cons, visit]
    simp only [step, Bind.bind, Except.bind, Pure.pure, Except.pure]
    rw [← same ((cursor + start) % n) lt, index]
    cases h : head ((cursor + start) % n) <;>
      by_cases pass : sent[(cursor + start) % n]! < weights[(cursor + start) % n]!
    · exact ⟨after, by simpa [pass] using tail⟩
    · exact ⟨after, by simpa [pass] using tail⟩
    · exact ⟨sent, by simp [pass]⟩
    · exact ⟨after, by simpa [pass] using tail⟩

def output (line : Nat) : Option Pick → Except String Pick
  | some hit => .ok hit
  | none => .error s!"line {line}: WRR schedule with no eligible packet"

def Valid (weights counts : List Nat) (cursor : Nat) : Prop :=
  cursor < weights.length ∧ counts.length = weights.length ∧ ∀ w ∈ weights, 0 < w

open Aeneas.Std (Usize Slice)
open RustRound.image (PacketDescriptor)

/-- The original executable step returns exactly the result of repeated
    cursor visits with the extracted head interface, even on empty input. -/
theorem schedule_refines (line cursor : Nat) (weights counts : List Nat)
    (xs : Slice PacketDescriptor) (n : Usize) (head : Head)
    (size : weights.length = n.val) (heads : Heads xs n head) (valid : Valid weights counts cursor) :
    LeanGuard.Days.Semantics.Wrr.schedule line weights counts cursor (xs.val.map packet) =
      output line (visit head weights.toArray n.val (2 * n.val) counts.toArray cursor) := by
  obtain ⟨bound, width, pos⟩ := valid
  rw [size] at bound
  obtain ⟨after, run⟩ := visits weights.toArray n.val cursor (by omega)
    (heads_agree_on heads) (2 * n.val) 0 counts.toArray
  rw [Nat.add_zero, Nat.mod_eq_of_lt bound] at run
  have all : weights.all (fun x => decide (x > 0)) = true := by simpa using pos
  have success : require line
      (decide (cursor < weights.length) && counts.length == weights.length &&
        weights.all (fun x => decide (x > 0))) "invalid WRR state" = .ok () := by
    simp [require, width, size, bound, all]; rfl
  unfold LeanGuard.Days.Semantics.Wrr.schedule
  simp only [success, Bind.bind, Except.bind]
  simp only [size]
  rw [Std.Legacy.Range.forIn_eq_forIn_range']
  simp only [Std.Legacy.Range.size, Nat.sub_zero, Nat.add_sub_cancel, Nat.div_one]
  erw [run]
  cases visit head weights.toArray n.val (2 * n.val) counts.toArray cursor <;> rfl

end RoundProof.Wrr
