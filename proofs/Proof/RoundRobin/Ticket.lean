import Proof.RoundRobin.Grant

namespace RoundProof.Drr

open LeanGuard.Days.Semantics

/-- The eligible heads stay fixed until one packet starts service.
    Move zero tests the outstanding credit at the cursor. -/
structure State where
  count : Nat
  cursor : Nat
  quanta : Array Nat
  credit : Array Nat
  head : Head

def Valid (s : State) : Prop :=
  s.cursor < s.count ∧ ∀ i, i < s.count → 0 < s.quanta[i]!

def position (s : State) (v : Nat) : Nat := (s.cursor + v) % s.count

/-- First strictly positive distance to class i, including a full cycle
    for the class whose visit is already under way. -/
def arrival (s : State) (i : Nat) : Nat := (i + s.count - s.cursor - 1) % s.count + 1

def arrivals (s : State) (v i : Nat) : Nat := (v + s.count - arrival s i) / s.count

def due (s : State) (i : Nat) (p : Packet) : Nat :=
  let g := grants p.sizeBytes s.credit[i]! s.quanta[i]!
  if i = s.cursor && g = 0 then 0 else arrival s i + (g - 1) * s.count

def canSpend (s : State) (v : Nat) (p : Packet) : Prop :=
  s.head (position s v) = some p ∧
  p.sizeBytes ≤ funding p.sizeBytes s.credit[position s v]! s.quanta[position s v]!
    (arrivals s v (position s v))

def First (s : State) (v : Nat) (p : Packet) : Prop :=
  canSpend s v p ∧ ∀ t q, canSpend s t q → v ≤ t

variable {s : State} {i v : Nat} {p : Packet}

theorem position_lt (valid : Valid s) (v : Nat) : position s v < s.count :=
  Nat.mod_lt _ (Nat.zero_lt_of_lt valid.1)

theorem position_zero (valid : Valid s) : position s 0 = s.cursor :=
  Nat.mod_eq_of_lt valid.1

theorem arrival_le (valid : Valid s) (i : Nat) : arrival s i ≤ s.count :=
  Nat.mod_lt _ (Nat.zero_lt_of_lt valid.1)

theorem arrivals_zero (valid : Valid s) (i : Nat) : arrivals s 0 i = 0 := by
  have pos : 0 < s.count := Nat.zero_lt_of_lt valid.1
  exact Nat.div_eq_of_lt (by unfold arrival; omega)

theorem arrivals_mono {t : Nat} (upto : t ≤ v) (s : State) (i : Nat) :
    arrivals s t i ≤ arrivals s v i :=
  Nat.div_le_div_right (Nat.sub_le_sub_right (Nat.add_le_add_right upto _) _)

/-- Counting arrivals shifts the origin to the class in question.
    The shifted distance is divisible by n exactly when the cursor is there. -/
private theorem at_class (valid : Valid s) (inside : i < s.count) (v : Nat) :
    (v + s.count - arrival s i) % s.count = 0 ↔ position s v = i := by
  have cur := valid.1
  let x := v + s.count - arrival s i
  have shifted : position s v = (x + i) % s.count := by
    unfold position
    by_cases ahead : s.cursor < i
    · have eq : x + i = s.cursor + v + s.count := by
        unfold x arrival
        rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
        omega
      rw [eq, Nat.add_mod_right]
    · have eq : x + i = s.cursor + v := by
        unfold x arrival
        rw [Nat.mod_eq_of_lt (by omega)]
        omega
      rw [eq]
  change x % s.count = 0 ↔ _
  rw [shifted, ← Nat.mod_add_mod]
  have bound := Nat.mod_lt x (Nat.zero_lt_of_lt cur)
  by_cases small : x % s.count + i < s.count
  · rw [Nat.mod_eq_of_lt small]; omega
  · have lt : x % s.count + i - s.count < s.count := by omega
    rw [Nat.mod_eq_sub_mod (Nat.le_of_not_lt small), Nat.mod_eq_of_lt lt]; omega

theorem arrivals_step (valid : Valid s) (inside : i < s.count) (v : Nat) :
    arrivals s (v+1) i =
      if i = position s (v+1) then arrivals s v i + 1 else arrivals s v i := by
  have bound := arrival_le valid i
  have hit := at_class valid inside (v+1)
  have eq : v+1 + s.count - arrival s i = v + s.count - arrival s i + 1 := by omega
  rw [eq] at hit
  unfold arrivals
  rw [eq]
  split
  · rename_i same
    exact Nat.succ_div_of_mod_eq_zero (hit.mpr same.symm)
  · rename_i other
    exact Nat.succ_div_of_mod_ne_zero (mt hit.mp (Ne.symm other))

private theorem cycle (valid : Valid s) (inside : i < s.count) (k : Nat) :
    position s (arrival s i + k * s.count) = i ∧
    arrivals s (arrival s i + k * s.count) i = k+1 := by
  have eq : arrival s i + k * s.count + s.count - arrival s i = (k+1) * s.count := by
    rw [Nat.succ_mul]; omega
  rw [← at_class valid inside, arrivals, eq, Nat.mul_mod_left,
    Nat.mul_div_cancel _ (Nat.zero_lt_of_lt valid.1)]
  exact ⟨rfl, rfl⟩

theorem due_eligible (valid : Valid s) (inside : i < s.count) (live : s.head i = some p) :
    canSpend s (due s i p) p := by
  simp only [canSpend, due, Bool.and_eq_true, decide_eq_true_eq]
  split
  · rename_i now
    rw [position_zero valid, ← now.1, live, arrivals_zero valid,
      funded_iff (valid.2 i inside), now.2]
    exact ⟨rfl, le_rfl⟩
  · rw [(cycle valid inside _).1, live, (cycle valid inside _).2,
      funded_iff (valid.2 i inside)]
    exact ⟨rfl, by omega⟩

theorem earlier_due (valid : Valid s) (works : canSpend s v p) :
    due s (position s v) p ≤ v := by
  have lt := position_lt valid v
  have enough := (funded_iff (valid.2 _ lt) _ _ _).mp works.2
  simp only [due, Bool.and_eq_true, decide_eq_true_eq]
  split
  · exact Nat.zero_le _
  · rename_i later
    cases v with
    | zero =>
      rw [arrivals_zero valid] at enough
      exact (later ⟨position_zero valid, Nat.eq_zero_of_le_zero enough⟩).elim
    | succ t =>
      have positive : 0 < arrivals s (t+1) (position s (t+1)) := by
        rw [arrivals_step valid lt, ite_eq_left rfl]
        omega
      have le : grants p.sizeBytes s.credit[position s (t+1)]! s.quanta[position s (t+1)]! - 1 + 1
          ≤ arrivals s (t+1) (position s (t+1)) := by omega
      rw [arrivals, Nat.le_div_iff_mul_le (Nat.zero_lt_of_lt valid.1), Nat.succ_mul] at le
      have bound := arrival_le valid (position s (t+1))
      omega

theorem turns_before_service (valid : Valid s) (first : First s v p)
    (inside : i < s.count) {other : Packet} (live : s.head i = some other) :
    arrivals s v i ≤ max (grants other.sizeBytes s.credit[i]! s.quanta[i]!) 1 := by
  apply (arrivals_mono (first.2 _ _ (due_eligible valid inside live)) s i).trans
  unfold due
  dsimp only
  split
  · rw [arrivals_zero valid]; omega
  · rw [(cycle valid inside _).2]; omega

theorem credit_at_service (valid : Valid s) (first : First s v p)
    (inside : i < s.count) {other : Packet} (live : s.head i = some other) :
    funding other.sizeBytes s.credit[i]! s.quanta[i]! (arrivals s v i) =
      if s.credit[i]! < other.sizeBytes then s.credit[i]! + arrivals s v i * s.quanta[i]!
      else s.credit[i]! := by
  exact stops_at_fit (valid.2 i inside) _ _ _ (turns_before_service valid first inside live)

end RoundProof.Drr
