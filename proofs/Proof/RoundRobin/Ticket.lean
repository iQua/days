import Proof.RoundRobin.Grant

namespace RoundProof.Drr

open LeanGuard.Days.Semantics

/-- The eligible class heads stay fixed until one packet starts service.
    Visits start at cursor. Visit n is the first visit after a grant. -/
structure State where
  count : Nat
  cursor : Nat
  quanta : Array Nat
  credit : Array Nat
  head : Head

def Valid (s : State) : Prop :=
  s.cursor < s.count ∧ ∀ i, i < s.count → 0 < s.quanta[i]!

def turns (s : State) (i : Nat) (p : Packet) : Nat :=
  max (grants p.sizeBytes s.credit[i]! s.quanta[i]!) (if i < s.cursor then 1 else 0)

def due (s : State) (i : Nat) (p : Packet) : Nat := turns s i p * s.count + i

def canSpend (s : State) (visit : Nat) (p : Packet) : Prop :=
  s.cursor ≤ visit ∧ s.head (visit % s.count) = some p ∧
  p.sizeBytes ≤ funding p.sizeBytes s.credit[visit % s.count]! s.quanta[visit % s.count]!
    (visit / s.count)

def First (s : State) (visit : Nat) (p : Packet) : Prop :=
  canSpend s visit p ∧ ∀ t q, canSpend s t q → visit ≤ t

variable {s : State} {i v : Nat} {p : Packet}

theorem visit_class (inside : i < s.count) (p : Packet) :
    due s i p % s.count = i := by
  rw [due, Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt inside]

theorem visit_turn (inside : i < s.count) (p : Packet) :
    due s i p / s.count = turns s i p := by
  rw [due, Nat.mul_comm, Nat.mul_add_div (by omega), Nat.div_eq_of_lt inside, Nat.add_zero]

theorem visit_iff (valid : Valid s) (inside : i < s.count) (live : s.head i = some p)
    (k : Nat) : due s i p ≤ k * s.count + i ↔ canSpend s (k * s.count + i) p := by
  have n : 0 < s.count := by omega
  have m : (k * s.count + i) % s.count = i := by
    rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt inside]
  have d : (k * s.count + i) / s.count = k := by
    rw [Nat.mul_comm, Nat.mul_add_div n, Nat.div_eq_of_lt inside, Nat.add_zero]
  have cur : s.cursor < s.count := valid.1
  have start : s.cursor ≤ k * s.count + i ↔ (if i < s.cursor then 1 else 0) ≤ k := by
    cases k with
    | zero => simp
    | succ k => rw [Nat.succ_mul]; split <;> omega
  unfold due canSpend
  rw [m, d, live, funded_iff (valid.2 i inside), start, Nat.add_le_add_iff_right,
    Nat.mul_le_mul_right_iff n, turns, max_le_iff]
  tauto

theorem due_eligible (valid : Valid s) (inside : i < s.count) (live : s.head i = some p) :
    canSpend s (due s i p) p :=
  (visit_iff valid inside live (turns s i p)).mp le_rfl

theorem earlier_due (valid : Valid s) (works : canSpend s v p) :
    due s (v % s.count) p ≤ v := by
  have eq : v / s.count * s.count + v % s.count = v := by
    rw [Nat.mul_comm, Nat.div_add_mod]
  have lt := Nat.mod_lt v (Nat.zero_lt_of_lt valid.1)
  simpa only [eq] using (visit_iff valid lt works.2.1 (v / s.count)).mpr (by rwa [eq])

theorem turns_before_service (valid : Valid s) (first : First s v p)
    (inside : i < s.count) {other : Packet} (live : s.head i = some other) :
    v / s.count ≤ max (grants other.sizeBytes s.credit[i]! s.quanta[i]!) 1 := by
  have earliest := first.2 _ _ (due_eligible valid inside live)
  have le := Nat.div_le_div_right earliest (c := s.count)
  rw [visit_turn inside] at le
  unfold turns at le
  split at le <;> omega

theorem credit_at_service (valid : Valid s) (first : First s v p)
    (inside : i < s.count) {other : Packet} (live : s.head i = some other) :
    funding other.sizeBytes s.credit[i]! s.quanta[i]! (v / s.count) =
      if s.credit[i]! < other.sizeBytes then s.credit[i]! + (v / s.count) * s.quanta[i]!
      else s.credit[i]! := by
  exact stops_at_fit (valid.2 i inside) _ _ _ (turns_before_service valid first inside live)

end RoundProof.Drr
