import Proof.Round.Words

namespace RoundProof.Drr

open Aeneas Aeneas.Std Result
open Aeneas.Std.alloc.vec (Vec)
open LeanGuard.Days.Semantics
open RustRound.image (PacketDescriptor)

def machine (q d : Vec U64) (cursor : U64) (xs : Slice PacketDescriptor) : State :=
  ⟨q.len.val, cursor.val, (values q).toArray, (values d).toArray, modelHeads xs q.len⟩

variable {q d : Vec U64} {cursor : U64} {xs : Slice PacketDescriptor}

theorem machine_eq (q d : Vec U64) (cursor : U64) (xs : Slice PacketDescriptor) :
    machine q d cursor xs =
      initial (values q) (values d) cursor.val (xs.val.map packet) := by
  unfold machine initial modelHeads
  simp only [length_eq]

theorem machine_valid (wf : WellFormed (values q) (values d) cursor.val) (xs : Slice PacketDescriptor) :
    Valid (machine q d cursor xs) := by
  rw [machine_eq]
  exact valid_initial _ _ _ _ wf

theorem machine_width (wf : WellFormed (values q) (values d) cursor.val) :
    d.len.val = q.len.val := by simpa only [length_eq] using wf.2.1

theorem machine_fits (wf : WellFormed (values q) (values d) cursor.val) (xs : Slice PacketDescriptor) :
    ∀ i, i < (machine q d cursor xs).count → (machine q d cursor xs).credit[i]! < 2^64 := by
  intro i inside
  apply values_fit
  rw [machine_width wf]
  exact inside

/-- Index the real DRR head closure, read both words and run the
    checked addition at each wrap. Idle classes return the prior word. -/
def grantsAt (q d : Vec U64) (xs : Slice PacketDescriptor) (c : Usize) (k : Nat) :
    Result (Option U64) := do
  let selected ← drrHead (xs, q.len) c
  match d.val[c.val]?, selected with
  | some credit, none => ok (some credit)
  | some credit, some j =>
    match xs.val[j.val]?, q.val[c.val]? with
    | some x, some quantum => ok (checked x.size_bytes credit quantum k)
    | _, _ => fail .arrayOutOfBounds
  | none, _ => fail .arrayOutOfBounds

theorem grantsAt_refines (wf : WellFormed (values q) (values d) cursor.val)
    (xs : Slice PacketDescriptor) (v : Nat) (c : Usize) (inside : c.val < q.len.val) :
    let s := machine q d cursor xs
    ∃ o, grantsAt q d xs c (v / q.len.val) = ok o ∧
      o.map (·.val) =
        if balance s v c.val < 2^64 then some (balance s v c.val) else none := by
  obtain ⟨credit, dc, de⟩ := at_word d c.val (by rwa [machine_width wf])
  obtain ⟨quantum, qc, qe⟩ := at_word q c.val inside
  obtain ⟨o, head, _, _, found⟩ := heads_refine xs q.len c inside
  simp only [grantsAt, dc, qc, head, bind_ok, balance, machine, ← found, de, qe]
  cases o with
  | none =>
    have lt : credit.val < 2^64 := BitVec.isLt credit.bv
    refine ⟨some credit, rfl, ?_⟩
    simp only [returned, Option.bind_none, Option.map_none, lt, ↓reduceIte, Option.map_some]
  | some j =>
    obtain ⟨k, actual, _, idx⟩ := head_index_refines xs q.len c
    rw [head, Result.ok.injEq] at actual
    subst k
    have lt := (List.findIdx?_eq_some_iff_getElem.mp idx.symm).1
    simp only [returned, Option.bind_some, getElem?_pos xs.val j.val lt, Option.map_some]
    exact ⟨_, rfl, checked_refines xs.val[j.val].size_bytes credit quantum _⟩

theorem grants_fit_iff (wf : WellFormed (values q) (values d) cursor.val)
    (xs : Slice PacketDescriptor) (v : Nat) :
    Fits (machine q d cursor xs) v ↔
      ∀ c : Usize, c.val < q.len.val → ∃ w, grantsAt q d xs c (v / q.len.val) = ok (some w) := by
  constructor
  · intro fits c lt
    obtain ⟨o, run, eq⟩ := grantsAt_refines wf xs v c lt
    rw [ite_eq_left (fits _ lt)] at eq
    obtain ⟨w, rfl, _⟩ := Option.map_eq_some_iff.mp eq
    exact ⟨w, run⟩
  · intro okAll i lt
    obtain ⟨c, rfl⟩ := class_word q.len i lt
    obtain ⟨w, done⟩ := okAll c lt
    obtain ⟨o, run, eq⟩ := grantsAt_refines wf xs v c lt
    rw [done, Result.ok.injEq] at run
    subst o
    split at eq
    · assumption
    · contradiction

end RoundProof.Drr
