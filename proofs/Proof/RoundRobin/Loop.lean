import Proof.RoundRobin.Balances

namespace RoundProof.Drr

open LeanGuard.Days.Semantics

def served (line : Nat) (s : State) (waiting : List Packet) (v : Nat) (p : Packet) :
    Except String Outcome :=
  if Fits s v then .ok (finish s waiting v p (paid s v)) else .error (overflow line)

theorem first_exists {quanta credit : List Nat} {cursor : Nat}
    (wf : WellFormed quanta credit cursor) (eligible : List Packet) (live : eligible ≠ []) :
    ∃ v p, First (initial quanta credit cursor eligible) v p := by
  let s := initial quanta credit cursor eligible
  cases h : select s with
  | none =>
    obtain ⟨i, lt, p, existsHead⟩ := class_available (Nat.zero_lt_of_lt wf.1) live
    have absent : heads quanta.length eligible i = none := (no_service_iff s).mp h i lt
    rw [absent] at existsHead
    contradiction
  | some c =>
    obtain ⟨t, packet⟩ := c
    exact ⟨_, _, first_service (valid_initial _ _ _ _ wf) h⟩

variable {s : State} {v t : Nat} {p : Packet}

theorem fits_before (valid : Valid s) (upto : t ≤ v) (fits : Fits s v) : Fits s t := by
  intro i lt
  have small := fits _ lt
  have mono : balance s t i ≤ balance s v i := by
    unfold balance
    cases s.head i
    · exact Nat.le_refl _
    · simp only [funding_closed (valid.2 i lt)]
      exact Nat.add_le_add_left (Nat.mul_le_mul_right _ (min_le_min_right _
        (arrivals_mono upto s i))) _
  exact mono.trans_lt small

theorem service_result (line : Nat) (waiting : List Packet) (valid : Valid s)
    (small : ∀ i, i < s.count → s.credit[i]! < 2^64) (first : First s v p) :
    reference line s waiting = served line s waiting v p := by
  unfold reference
  rw [(select_iff valid).mpr first]
  simp only [Bind.bind, Except.bind, account_refines line valid first small, served]
  split_ifs <;> rfl

/-- Only the winning packet needs a byte bound to justify the scan
    counter. Even the first arrival costs at most one cycle. -/
theorem scan_bound (valid : Valid s) (first : First s v p)
    (classes : s.count < 2^64) (width : p.sizeBytes < 2^64) :
    v < 2^128 := by
  let i := position s v
  have lt : i < s.count := position_lt valid v
  have q := valid.2 i lt
  have grantsLe : grants p.sizeBytes s.credit[i]! s.quanta[i]! ≤ p.sizeBytes := by
    apply (needed_iff q _ _ _).mpr
    have le := Nat.mul_le_mul_left p.sizeBytes q
    rw [Nat.mul_one] at le
    omega
  have le : v ≤ due s i p := first.2 _ _ (due_eligible valid lt first.1.1)
  have upto : (grants p.sizeBytes s.credit[i]! s.quanta[i]! - 1 + 1) * s.count ≤
      2^64 * (2^64 - 1) := Nat.mul_le_mul (by omega) (by omega)
  rw [Nat.succ_mul] at upto
  have distance := arrival_le valid i
  unfold due at le
  dsimp only at le
  split at le <;> omega

end RoundProof.Drr
