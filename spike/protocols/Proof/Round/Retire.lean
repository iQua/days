import Proof.Round.Drr

namespace RoundProof.Drr

open Aeneas Aeneas.Std Result
open Aeneas.Std.alloc.vec (Vec)
open LeanGuard.Days.Semantics
open RustRound.image (PacketDescriptor)
open RustRound.scalar (ResidentPacket)

variable {q d : Vec U64} {cursor : U64} {xs : Slice PacketDescriptor} {v : Nat} {p : Packet}

/-- Common post-removal update at scalar.rs:6347–6359 and 7618–7630.
    The branch at zero skips the queue scan. -/
def retire (test : ResidentPacket → Result Bool) (rest : List ResidentPacket)
    (remaining : U64) : Result U64 := do
  if remaining.val ≠ 0 then
    let present ← rest.anyM test
    if !present then ok 0#u64 else ok remaining
  else ok remaining

theorem retire_refines (q : Vec U64) (c : Usize) (p : Packet) (left right : List ResidentPacket)
    (remaining : U64) (inside : c.val < q.len.val)
    (unique : ∀ x ∈ left ++ right, (descriptor x).id ≠ p.id) :
    let waiting := left.map descriptor ++ p :: right.map descriptor
    ∃ kept, retire (ordinary (q, c)) (left ++ right) remaining = ok kept ∧
      retire (creditPort (q, c)) (left ++ right) remaining = ok kept ∧
      kept.val = if nonempty q.len.val c.val p waiting then remaining.val else 0 := by
  obtain ⟨a, b⟩ := drain_refines q c p left right inside unique
  dsimp only
  simp only [retire, a, b, bind_ok]
  by_cases zero : remaining.val = 0
  · refine ⟨remaining, ?_, ?_, ?_⟩ <;> simp [zero]
  · cases h : nonempty q.len.val c.val p (left.map descriptor ++ p :: right.map descriptor)
    · exact ⟨0#u64, by simp [zero], by simp [zero], rfl⟩
    · exact ⟨remaining, by simp [zero], by simp [zero], rfl⟩

/-- A real selection index in the eligible slice, machine debit and both
    physical-queue callbacks specify the same state and selected ID as
    the scheduler used by the link replay. Mapping the index back to the
    queue and reading the residents are caller obligations. -/
theorem select_refines (line : Nat) (left right : List ResidentPacket)
    (wf : WellFormed (values q) (values d) cursor.val)
    (first : First (machine q d cursor xs) v p)
    (fits : Fits (machine q d cursor xs) v)
    (unique : ∀ x ∈ left ++ right, (descriptor x).id ≠ p.id) :
    let before := left.map descriptor ++ p :: right.map descriptor
    let s := machine q d cursor xs
    ∃ c j x w remaining kept, c.val = v % q.len.val ∧
      drrHead (xs, q.len) c = ok (some j) ∧ xs.val[j.val]? = some x ∧ packet x = p ∧
      grantsAt q d xs c (v / q.len.val) = ok (some w) ∧ w - x.size_bytes = ok remaining ∧
      retire (ordinary (q, c)) (left ++ right) remaining = ok kept ∧
      retire (creditPort (q, c)) (left ++ right) remaining = ok kept ∧
      let after := ((paid s v).set! c.val kept.val).toList
      LeanGuard.Days.Scheduler.State.select (.drr (values q) cursor.val (values d))
        line before (xs.val.map packet) = .ok (.drr (values q) c.val after, p.id) ∧
      LeanGuard.Days.Semantics.Drr.schedule line (values q) (values d)
        cursor.val before (xs.val.map packet) = .ok (p, c.val, after, v - cursor.val) := by
  obtain ⟨c, j, x, w, remaining, pos, hit, entry, matchesP, granted, sub, rest⟩ :=
    debit wf first fits
  have inside : c.val < q.len.val := by
    rw [pos]
    exact Nat.mod_lt _ (Nat.zero_lt_of_lt (machine_valid wf xs).1)
  obtain ⟨kept, ordinaryRan, creditRan, balanceAfter⟩ :=
    retire_refines q c p left right remaining inside unique
  refine ⟨c, j, x, w, remaining, kept, pos, hit, entry, matchesP, granted, sub,
    ordinaryRan, creditRan, ?_⟩
  dsimp only
  simp only [LeanGuard.Days.Scheduler.State.select,
    schedule_at_first _ _ wf first, served, ite_eq_left fits]
  simp only [finish, machine, balanceAfter,
    rest, pos]
  exact ⟨rfl, rfl⟩

end RoundProof.Drr
