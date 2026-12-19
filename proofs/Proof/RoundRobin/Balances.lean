import Proof.RoundRobin.Reference

namespace RoundProof.Drr

open LeanGuard.Days.Semantics
open LeanGuard.Shared (require)

/-- Apply one conditional grant at each wrap, holding the heads fixed
    until service. Empty and paused classes keep their credit. -/
def balance (s : State) (v i : Nat) : Nat :=
  match s.head i with
  | some p => funding p.sizeBytes s.credit[i]! s.quanta[i]! (v / s.count)
  | none => s.credit[i]!

def short (s : State) (i : Nat) : Bool :=
  (s.head i).any fun p => decide (s.credit[i]! < p.sizeBytes)

def update (s : State) (v : Nat) (after : Balances) (i : Nat) : Balances :=
  if short s i then after.set! i (balance s v i) else after

def paid (s : State) (v : Nat) : Balances :=
  (List.range s.count).foldl (update s v) s.credit

abbrev Fits (s : State) (v : Nat) : Prop :=
  ∀ i, i < s.count → balance s v i < 2^64

def overflow (line : Nat) : String := s!"line {line}: {"DRR deficit overflow before service"}"

variable {s : State} {i v : Nat} {p : Packet}

theorem balance_at_service (valid : Valid s) (first : First s v p) (inside : i < s.count) :
    balance s v i = if short s i then flat s v i else s.credit[i]! := by
  cases live : s.head i with
  | none => simp [balance, short, live]
  | some other =>
    simp only [balance, short, live, Option.any_some, decide_eq_true_eq,
      credit_at_service valid first inside live, flat]

private theorem step (line : Nat) (valid : Valid s) (first : First s v p)
    (inside : i < s.count) (fits : s.credit[i]! < 2^64) (after : Balances) :
    account line s (flat s v) i after =
      if balance s v i < 2^64 then .ok (.yield (update s v after i))
      else .error (overflow line) := by
  unfold update
  rw [balance_at_service valid first inside]
  cases live : s.head i with
  | none =>
    simp only [account, short, live, Option.any_none, Bool.false_eq_true, fits, ↓reduceIte]
    rfl
  | some x =>
    by_cases low : s.credit[i]! < x.sizeBytes
    · by_cases ok : flat s v i < 2^64 <;>
        simp only [account, short, live, Option.any_some, decide_eq_true_eq, low, require, ok,
          ↓reduceIte] <;> rfl
    · simp only [account, short, live, Option.any_some, decide_eq_true_eq, low, fits, ↓reduceIte]
      rfl

private theorem account_all (line : Nat) (valid : Valid s) (first : First s v p)
    (small : ∀ i, i < s.count → s.credit[i]! < 2^64)
    (xs : List Nat) (bound : ∀ i ∈ xs, i < s.count) (after : Balances) :
    forIn xs after (account line s (flat s v)) =
      if ∀ i ∈ xs, balance s v i < 2^64 then .ok (xs.foldl (update s v) after)
      else .error (overflow line) := by
  induction xs generalizing after with
  | nil => simp; rfl
  | cons i xs ih =>
    have lt := bound i (by simp)
    have tail (j : Nat) (m : j ∈ xs) := bound j (List.mem_cons_of_mem _ m)
    rw [List.forIn_cons, step line valid first lt (small _ lt)]
    by_cases fit : balance s v i < 2^64
    · simp only [fit, ↓reduceIte, Bind.bind, Except.bind, List.foldl_cons]
      rw [ih tail]
      simp only [List.forall_mem_cons, fit, true_and]
    · simp only [List.forall_mem_cons, fit, false_and, ↓reduceIte]; rfl

theorem account_refines (line : Nat) (valid : Valid s) (first : First s v p)
    (small : ∀ i, i < s.count → s.credit[i]! < 2^64) :
    forIn (List.range s.count) s.credit (account line s (flat s v)) =
      if Fits s v then .ok (paid s v)
      else .error (overflow line) := by
  simpa only [paid, Fits, List.mem_range] using
    account_all line valid first small (List.range s.count) (by simp) s.credit
private theorem fold_size (s : State) (v : Nat) (xs : List Nat) (after : Balances) :
    (xs.foldl (update s v) after).size = after.size := by
  induction xs generalizing after with
  | nil => rfl
  | cons i xs ih =>
    rw [List.foldl_cons, ih, update]
    split
    · exact Array.size_set! ..
    · rfl

private theorem fold_get (s : State) (v i : Nat) (xs : List Nat) (after : Balances)
    (lt : i < after.size) :
    (xs.foldl (update s v) after)[i]! =
      if i ∈ xs ∧ short s i then balance s v i else after[i]! := by
  induction xs generalizing after with
  | nil => simp
  | cons j xs ih =>
    have bound : i < (update s v after j).size := by
      unfold update
      split
      · rwa [Array.size_set!]
      · exact lt
    rw [List.foldl_cons, ih _ bound]
    simp only [List.mem_cons]
    by_cases eq : j = i
    · subst j
      by_cases low : short s i
      · simp only [update, low, ↓reduceIte, Array.getElem!_set!_self after i _ lt]
        simp
      · simp [update, low]
    · have same : (update s v after j)[i]! = after[i]! := by
        unfold update
        split
        · exact Array.getElem!_set!_ne _ _ _ _ eq
        · rfl
      simp only [same, Ne.symm eq, false_or]

theorem paid_size (s : State) (v : Nat) : (paid s v).size = s.credit.size :=
  fold_size s v _ _

theorem paid_get (valid : Valid s) (first : First s v p)
    (width : s.credit.size = s.count) (inside : i < s.count) :
    (paid s v)[i]! = balance s v i := by
  rw [paid, fold_get s v i _ _ (by omega)]
  simp only [List.mem_range, and_iff_right inside]
  split
  · rfl
  · rename_i enough
    rw [balance_at_service valid first inside, ite_eq_right enough]

theorem no_underflow (valid : Valid s) (first : First s v p)
    (width : s.credit.size = s.count) :
    p.sizeBytes ≤ (paid s v)[v % s.count]! := by
  rw [paid_get valid first width (Nat.mod_lt _ (Nat.zero_lt_of_lt valid.1)), balance, first.1.2.1]
  exact first.1.2.2

end RoundProof.Drr
