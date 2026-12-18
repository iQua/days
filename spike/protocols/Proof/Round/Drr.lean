import Proof.Round.Machine

namespace RoundProof.Drr

open Aeneas Aeneas.Std Result
open Aeneas.Std.alloc.vec (Vec)
open LeanGuard.Days.Semantics
open RustRound.image (PacketDescriptor)
open RustRound.scalar (ResidentPacket)

variable {q d : Vec U64} {cursor : U64} {xs : Slice PacketDescriptor} {v : Nat} {p : Packet}

theorem first_exists (wf : WellFormed (values q) (values d) cursor.val)
    (nonempty : xs.val ≠ []) :
    ∃ v p, First (machine q d cursor xs) v p := by
  have valid := machine_valid wf xs
  cases h : select (machine q d cursor xs) with
  | none =>
    have n : 0 < q.len.val := Nat.zero_lt_of_lt valid.1
    obtain ⟨i, lt, p, live⟩ := class_available (heads_refine xs q.len) n nonempty
    have absent : modelHeads xs q.len i = none := (no_service_iff _).mp h i lt
    rw [absent] at live
    contradiction
  | some c =>
    obtain ⟨t, packet⟩ := c
    exact ⟨_, _, first_service valid h⟩

theorem schedule_at_first (line : Nat) (waiting : List Packet)
    (wf : WellFormed (values q) (values d) cursor.val)
    (first : First (machine q d cursor xs) v p) :
    LeanGuard.Days.Semantics.Drr.schedule line (values q) (values d) cursor.val
        waiting (xs.val.map packet) = served line (machine q d cursor xs) waiting v p := by
  rw [decompose _ _ _ _ _ _ wf, ← machine_eq]
  exact service_result line waiting (machine_valid wf xs) (machine_fits wf xs) first

theorem schedule_refines (line : Nat) (waiting : List Packet)
    (wf : WellFormed (values q) (values d) cursor.val) (nonempty : xs.val ≠ []) :
    let s := machine q d cursor xs
    ∃ v p, First s v p ∧ v < 2^128 ∧
      LeanGuard.Days.Semantics.Drr.schedule line (values q) (values d) cursor.val
        waiting (xs.val.map packet) = served line s waiting v p ∧
      ∀ fuel, v - cursor.val < fuel →
        scan line s waiting fuel cursor.val = some (served line s waiting v p) := by
  obtain ⟨v, p, first⟩ := first_exists wf nonempty
  have valid := machine_valid wf xs
  obtain ⟨c, j, x, _, _, _, _, rfl, _⟩ := head_position xs q.len (v % q.len.val) p
    (Nat.mod_lt _ (Nat.zero_lt_of_lt valid.1)) first.1.2.1
  refine ⟨v, packet x, first, scan_bound valid first (class_count_bound q.len)
    (BitVec.isLt x.size_bytes.bv), schedule_at_first line waiting wf first, ?_⟩
  intro fuel enough
  exact scan_to_first line waiting valid first fuel (Nat.le_refl _) first.1.1 enough

theorem overflow_iff (line : Nat) (waiting : List Packet)
    (wf : WellFormed (values q) (values d) cursor.val)
    (first : First (machine q d cursor xs) v p) :
    LeanGuard.Days.Semantics.Drr.schedule line (values q) (values d) cursor.val
        waiting (xs.val.map packet) = .error (overflow line) ↔
      ∃ c : Usize, c.val < q.len.val ∧ grantsAt q d xs c (v / q.len.val) = ok none := by
  rw [schedule_at_first line waiting wf first, served]
  split
  next fits =>
    constructor
    · intro; contradiction
    · rintro ⟨c, lt, fail⟩
      obtain ⟨w, paid⟩ := (grants_fit_iff wf xs v).mp fits c lt
      rw [paid, Result.ok.injEq] at fail
      contradiction
  next failed =>
    constructor
    · intro
      by_contra absent
      apply failed
      apply (grants_fit_iff wf xs v).mpr
      intro c lt
      obtain ⟨o, run, _⟩ := grantsAt_refines wf xs v c lt
      cases o with
      | none => exact False.elim (absent ⟨c, lt, run⟩)
      | some w => exact ⟨w, run⟩
    · intro; rfl

theorem paid_word (wf : WellFormed (values q) (values d) cursor.val)
    (first : First (machine q d cursor xs) v p)
    (fits : Fits (machine q d cursor xs) v) (c : Usize) (lt : c.val < q.len.val) :
    ∃ w, grantsAt q d xs c (v / q.len.val) = ok (some w) ∧
      (paid (machine q d cursor xs) v)[c.val]! = w.val := by
  obtain ⟨w, okWord⟩ := (grants_fit_iff wf xs v).mp fits c lt
  obtain ⟨o, run, eq⟩ := grantsAt_refines wf xs v c lt
  rw [okWord, Result.ok.injEq] at run
  subst o
  rw [ite_eq_left (fits _ lt)] at eq
  have width : (machine q d cursor xs).credit.size = (machine q d cursor xs).count := by
    simp only [machine, List.size_toArray, length_eq, machine_width wf]
  rw [paid_get (machine_valid wf xs) first width lt]
  exact ⟨w, okWord, (Option.some.inj eq).symm⟩

theorem debit (wf : WellFormed (values q) (values d) cursor.val)
    (first : First (machine q d cursor xs) v p)
    (fits : Fits (machine q d cursor xs) v) :
    let s := machine q d cursor xs
    ∃ c j x w remaining, c.val = v % q.len.val ∧ drrHead (xs, q.len) c = ok (some j) ∧
      xs.val[j.val]? = some x ∧ packet x = p ∧ grantsAt q d xs c (v / q.len.val) = ok (some w) ∧
      w - x.size_bytes = ok remaining ∧
      remaining.val = (paid s v)[c.val]! - p.sizeBytes := by
  have valid := machine_valid wf xs
  have lt : v % q.len.val < q.len.val := Nat.mod_lt _ (Nat.zero_lt_of_lt valid.1)
  obtain ⟨c, j, x, eq, hit, _, entry, rfl, _⟩ := head_position xs q.len _ p lt first.1.2.1
  obtain ⟨w, granted, value⟩ := paid_word wf first fits c (by rwa [eq])
  have width : (machine q d cursor xs).credit.size = (machine q d cursor xs).count := by
    simp only [machine, List.size_toArray, length_eq, machine_width wf]
  have safe : x.size_bytes.val ≤ w.val := by
    rw [← value, eq]
    exact no_underflow valid first width
  obtain ⟨remaining, sub, rest, _⟩ := Protocols.success (U64.sub_spec safe)
  refine ⟨c, j, x, w, remaining, eq, hit, entry, rfl, granted, sub, ?_⟩
  rw [value]
  exact rest

end RoundProof.Drr
