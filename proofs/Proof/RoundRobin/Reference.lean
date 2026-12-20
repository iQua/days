import Proof.RoundRobin.Select

namespace RoundProof.Drr

open LeanGuard.Days.Semantics
open LeanGuard.Shared (require)
open private LeanGuard.Days.Semantics.classHeads from LeanGuard.Days.Semantics

abbrev Outcome := Packet × Nat × List Nat × Nat
abbrev Balances := Array Nat

private def propose (s : State) (i : Nat) (first : Candidate) :
    Except String (ForInStep Candidate) :=
  match s.head i with
  | some p =>
    let v := due s i p
    if first.all (fun (best, _) => v < best) then
      pure (.yield (some (v, p)))
    else pure (.yield first)
  | _ => pure (.yield first)

private theorem proposals (s : State) (xs : List Nat) (init : Candidate) :
    forIn xs init (propose s) = .ok (xs.foldl (consider s) init) := by
  induction xs generalizing init with
  | nil => rfl
  | cons i xs ih =>
    have proposal : propose s i init = .ok (.yield (consider s init i)) := by
      unfold propose consider
      cases s.head i
      · rfl
      · dsimp only; split <;> rfl
    rw [List.forIn_cons, proposal]
    exact ih _

/-- Reference shape for one index of the grant loop. The value of
    'amount' will be justified by repeated conditional grants below. -/
def account (line : Nat) (s : State) (amount : Nat → Nat) (i : Nat) (after : Balances) :
    Except String (ForInStep Balances) := do
  match s.head i with
  | some p =>
    if s.credit[i]! < p.sizeBytes then
      require line (amount i < 2^64) "DRR deficit overflow before service"
      pure (.yield (after.set! i (amount i)))
    else pure (.yield after)
  | _ => pure (.yield after)

def flat (s : State) (v i : Nat) : Nat :=
  s.credit[i]! + (v / s.count) * s.quanta[i]!

def nonempty (n selected : Nat) (p : Packet) (waiting : List Packet) : Bool :=
  waiting.any fun x => x.id != p.id && packetClass x n == selected

def finish (s : State) (waiting : List Packet) (v : Nat) (p : Packet) (after : Balances) :
    Outcome :=
  let i := v % s.count
  let balance := if nonempty s.count i p waiting then after[i]! - p.sizeBytes else 0
  (p, i, (after.set! i balance).toList, v - s.cursor)

def reference (line : Nat) (s : State) (waiting : List Packet) : Except String Outcome := do
  let some (v, p) := select s | throw s!"line {line}: DRR schedule with no eligible packet"
  let after ← forIn (List.range s.count) s.credit (account line s (flat s v))
  pure (finish s waiting v p after)

def initial (quanta credit : List Nat) (cursor : Nat) (eligible : List Packet) : State :=
  ⟨quanta.length, cursor, quanta.toArray, credit.toArray,
    heads quanta.length eligible⟩

def WellFormed (quanta credit : List Nat) (cursor : Nat) : Prop :=
  cursor < quanta.length ∧ credit.length = quanta.length ∧ ∀ q ∈ quanta, 0 < q

theorem valid_initial (quanta credit : List Nat) (cursor : Nat) (eligible : List Packet)
    (wf : WellFormed quanta credit cursor) :
    Valid (initial quanta credit cursor eligible) := by
  refine ⟨wf.1, ?_⟩
  intro i lt
  change i < quanta.length at lt
  change 0 < quanta.toArray[i]!
  rw [List.getElem!_toArray, getElem!_pos quanta i lt]
  exact wf.2.2 _ (List.getElem_mem _)

/-- Separate the two actual loops without assuming a winner or success. -/
theorem decompose (line : Nat) (quanta credit : List Nat) (cursor : Nat)
    (waiting eligible : List Packet) (wf : WellFormed quanta credit cursor) :
    LeanGuard.Days.Semantics.Drr.schedule line quanta credit cursor waiting eligible =
      reference line (initial quanta credit cursor eligible) waiting := by
  obtain ⟨bound, width, pos⟩ := wf
  have all : quanta.all (fun x => decide (x > 0)) = true := by simpa using pos
  have success : require line
      (decide (cursor < quanta.length) && credit.length == quanta.length &&
        quanta.all (fun x => decide (x > 0))) "invalid DRR state" = .ok () := by
    simp [require, width, bound, all]; rfl
  let s := initial quanta credit cursor eligible
  have first : forIn (List.range quanta.length) (none : Candidate) (propose s) = .ok (select s) :=
    proposals s (List.range quanta.length) none
  unfold LeanGuard.Days.Semantics.Drr.schedule
  simp only [success, Bind.bind, Except.bind, Std.Legacy.Range.forIn_eq_forIn_range',
    Std.Legacy.Range.size, Nat.sub_zero, Nat.add_sub_cancel, Nat.div_one, ← List.range_eq_range']
  erw [first]
  change _ = reference line s waiting
  unfold reference
  cases h : select s with
  | none => rfl
  | some c => cases c; rfl

end RoundProof.Drr
