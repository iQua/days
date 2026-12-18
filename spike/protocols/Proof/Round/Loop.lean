import Proof.Round.Balances

namespace RoundProof.Drr

open LeanGuard.Days.Semantics

/-- A visit-by-visit model of scalar.rs:8814–8841. The absolute visit
    determines how many conditional grants have run on each class.
    A failed grant stops the scan before a head can spend the grant. -/
def scan (line : Nat) (s : State) (waiting : List Packet) :
    Nat → Nat → Option (Except String Outcome)
  | 0, _ => none
  | fuel + 1, t =>
    if Fits s t then
      let i := t % s.count
      match s.head i with
      | some p =>
        if p.sizeBytes ≤ balance s t i then some (.ok (finish s waiting t p (paid s t)))
        else scan line s waiting fuel (t + 1)
      | none => scan line s waiting fuel (t + 1)
    else some (.error (overflow line))

def served (line : Nat) (s : State) (waiting : List Packet) (v : Nat) (p : Packet) :
    Except String Outcome :=
  if Fits s v then .ok (finish s waiting v p (paid s v)) else .error (overflow line)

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
        (Nat.div_le_div_right upto))) _
  exact mono.trans_lt small

theorem service_result (line : Nat) (waiting : List Packet) (valid : Valid s)
    (small : ∀ i, i < s.count → s.credit[i]! < 2^64) (first : First s v p) :
    reference line s waiting = served line s waiting v p := by
  unfold reference
  rw [(select_iff valid).mpr first]
  simp only [Bind.bind, Except.bind, account_refines line valid first small, served]
  split_ifs <;> rfl

theorem scan_to_first (line : Nat) (waiting : List Packet) (valid : Valid s)
    (first : First s v p) (fuel : Nat) (start : s.cursor ≤ t) (upto : t ≤ v)
    (enough : v - t < fuel) :
    scan line s waiting fuel t = some (served line s waiting v p) := by
  induction fuel generalizing t with
  | zero => omega
  | succ fuel ih =>
    rw [scan]
    split
    next fits =>
      dsimp only
      by_cases last : t = v
      · subst t
        have enoughCredit : p.sizeBytes ≤ balance s v (v % s.count) := by
          rw [balance, first.1.2.1]
          exact first.1.2.2
        rw [served, ite_eq_left fits]
        simp only [first.1.2.1, enoughCredit, ↓reduceIte]
      · have next := ih (t := t + 1) (by omega) (by omega) (by omega)
        cases live : s.head (t % s.count) with
        | none => exact next
        | some q =>
          have miss : ¬q.sizeBytes ≤ balance s t (t % s.count) := by
            intro ok
            rw [balance, live] at ok
            have le := first.2 t q ⟨start, live, ok⟩
            omega
          simp only [miss, ↓reduceIte, next]
    next failed =>
      have fail := mt (fits_before valid upto) failed
      simp only [served, fail, ↓reduceIte]

theorem scan_refines (line : Nat) (waiting : List Packet) (valid : Valid s)
    (small : ∀ i, i < s.count → s.credit[i]! < 2^64) (first : First s v p)
    (fuel : Nat) (enough : v - s.cursor < fuel) :
    scan line s waiting fuel s.cursor = some (reference line s waiting) := by
  rw [service_result line waiting valid small first]
  exact scan_to_first line waiting valid first fuel (Nat.le_refl _) first.1.1 enough

/-- Only the winning packet needs a byte bound to justify the scan
    counter. Starting above class zero may force one extra wrap. -/
theorem scan_bound (valid : Valid s) (first : First s v p)
    (classes : s.count < 2^64) (width : p.sizeBytes < 2^64) :
    v < 2^128 := by
  let i := v % s.count
  have lt : i < s.count := Nat.mod_lt _ (Nat.zero_lt_of_lt valid.1)
  have q := valid.2 i lt
  have grantsLe : grants p.sizeBytes s.credit[i]! s.quanta[i]! ≤ p.sizeBytes := by
    apply (needed_iff q _ _ _).mpr
    have le := Nat.mul_le_mul_left p.sizeBytes q
    rw [Nat.mul_one] at le
    omega
  have turnsLt : turns s i p < 2^64 := by
    unfold turns
    split <;> omega
  have le : v ≤ turns s i p * s.count + i :=
    first.2 _ _ (due_eligible valid lt first.1.2.1)
  have upto : (turns s i p + 1) * s.count ≤ 2^64 * 2^64 :=
    Nat.mul_le_mul turnsLt (Nat.le_of_lt classes)
  rw [Nat.succ_mul] at upto
  omega

end RoundProof.Drr
