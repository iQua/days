import Mathlib.Data.List.Basic
import Mathlib.Order.MinMax

/-!
# A windowed maximum in a ring

The specification keeps a list of the rounds of the window, the newest first, with the largest volume of each. Rust keeps the
volumes alone, in a ring with one place for each of the ten rounds. `Fits` relates the two, and each kind of step keeps it.
-/

namespace BbrProof

/-- The largest volume of a list. -/
def top (l : List (ℕ × ℕ)) : ℕ := l.foldl (fun m e => max m e.2) 0

/-- `ring` holds the volumes of `l`, whose rounds are the last ten up to `round`. As long as the pipe has not been full, only
the present round is there. -/
structure Fits (l : List (ℕ × ℕ)) (ring : ℕ → ℕ) (round : ℕ) (full : Bool) : Prop where
  window : ∀ e ∈ l, e.1 ≤ round ∧ round < e.1 + 10
  order : l.Pairwise fun x y => y.1 < x.1
  held : ∀ e ∈ l, ring (e.1 % 10) = e.2
  empty : ∀ i < 10, (∀ e ∈ l, e.1 % 10 ≠ i) → ring i = 0
  present : full = false → ∀ e ∈ l, e.1 = round

theorem foldl_le (l : List (ℕ × ℕ)) (x : ℕ) : ∀ m, l.foldl (fun m e => max m e.2) m ≤ x ↔ m ≤ x ∧ ∀ e ∈ l, e.2 ≤ x := by
  induction l with
  | nil => intro m; simp
  | cons e l ih => intro m; simp only [List.foldl_cons, ih, List.mem_cons, forall_eq_or_imp, max_le_iff, and_assoc]

theorem top_le (l : List (ℕ × ℕ)) (x : ℕ) : top l ≤ x ↔ ∀ e ∈ l, e.2 ≤ x := by
  unfold top; rw [foldl_le]; simp

theorem top_cons (e : ℕ × ℕ) (l : List (ℕ × ℕ)) : top (e :: l) = max e.2 (top l) := by
  refine eq_of_forall_ge_iff fun x => ?_
  rw [top_le, max_le_iff, top_le]
  simp

/-- The largest volume of the ring is that of the list. -/
theorem Fits.top_eq {l ring round full} (h : Fits l ring round full) (x : ℕ) : top l ≤ x ↔ ∀ i < 10, ring i ≤ x := by
  rw [top_le]
  constructor
  · intro le i hi
    by_cases found : ∃ e ∈ l, e.1 % 10 = i
    · obtain ⟨e, mem, slot⟩ := found
      rw [← slot, h.held e mem]
      exact le e mem
    · rw [h.empty i hi (fun e mem slot => found ⟨e, mem, slot⟩)]
      exact Nat.zero_le x
  · intro le e mem
    rw [← h.held e mem]
    exact le _ (Nat.mod_lt _ (by decide))

/-- Put `value` into the present round. -/
def enter (l : List (ℕ × ℕ)) (round value : ℕ) : List (ℕ × ℕ) :=
  match l with
  | (t, v) :: rest => if t = round then (t, max v value) :: rest else (round, value) :: (t, v) :: rest
  | [] => [(round, value)]

variable {l : List (ℕ × ℕ)} {ring : ℕ → ℕ} {round : ℕ} {full : Bool}

/-- A step within a round. -/
theorem Fits.within (h : Fits l ring round full) (value : ℕ) {l' : List (ℕ × ℕ)}
    (e : l' = enter l round value) :
    Fits l' (Function.update ring (round % 10) (max (ring (round % 10)) value)) round full ∧ top l' = max (top l) value := by
  have others : ∀ x : ℕ × ℕ, x.1 < round → round < x.1 + 10 → x.1 % 10 ≠ round % 10 := by intro x; omega
  unfold enter at e
  cases l with
  | nil =>
    subst e
    have zero : ring (round % 10) = 0 := h.empty _ (Nat.mod_lt _ (by decide)) (by simp)
    refine ⟨⟨by simp, by simp, by simp [zero], ?_, by simp⟩, by simp [top]⟩
    intro i hi none
    have ne : i ≠ round % 10 := fun e => none (round, value) (by simp) e.symm
    rw [Function.update_of_ne ne]
    exact h.empty i hi (by simp)
  | cons head rest =>
    obtain ⟨t, v⟩ := head
    dsimp only at e
    have order := List.pairwise_cons.mp h.order
    have headIn := h.window (t, v) (by simp)
    by_cases now : t = round
    · rw [ite_eq_left now] at e
      subst now e
      have here : ring (t % 10) = v := h.held (t, v) (by simp)
      have other : ∀ x ∈ rest, x.1 % 10 ≠ t % 10 := fun x mem => others x (order.1 x mem) (h.window x (by simp [mem])).2
      refine ⟨⟨?_, List.pairwise_cons.mpr ⟨order.1, order.2⟩, ?_, ?_, ?_⟩, ?_⟩
      · intro x mem
        rcases List.mem_cons.mp mem with rfl | mem
        · exact headIn
        · exact h.window x (by simp [mem])
      · intro x mem
        rcases List.mem_cons.mp mem with rfl | mem
        · simp [here]
        · rw [Function.update_of_ne (other x mem)]
          exact h.held x (by simp [mem])
      · intro i hi none
        rw [Function.update_of_ne (fun e => none (t, max v value) (by simp) e.symm)]
        refine h.empty i hi fun x mem => ?_
        rcases List.mem_cons.mp mem with rfl | mem
        · exact none (t, max v value) (by simp)
        · exact none x (by simp [mem])
      · intro early x mem
        rcases List.mem_cons.mp mem with rfl | mem
        · rfl
        · exact h.present early x (by simp [mem])
      · rw [top_cons, top_cons]
        dsimp only
        omega
    · rw [ite_eq_right now] at e
      subst e
      have before : ∀ x ∈ (t, v) :: rest, x.1 < round := by
        intro x mem
        rcases List.mem_cons.mp mem with rfl | mem
        · exact lt_of_le_of_ne headIn.1 now
        · exact lt_of_lt_of_le (order.1 x mem) headIn.1
      have other : ∀ x ∈ (t, v) :: rest, x.1 % 10 ≠ round % 10 := fun x mem => others x (before x mem) (h.window x mem).2
      have zero : ring (round % 10) = 0 := h.empty _ (Nat.mod_lt _ (by decide)) other
      refine ⟨⟨?_, List.pairwise_cons.mpr ⟨before, h.order⟩, ?_, ?_, ?_⟩, ?_⟩
      · intro x mem
        rcases List.mem_cons.mp mem with rfl | mem
        · simp
        · exact h.window x mem
      · intro x mem
        rcases List.mem_cons.mp mem with rfl | mem
        · simp [zero]
        · rw [Function.update_of_ne (other x mem)]
          exact h.held x mem
      · intro i hi none
        rw [Function.update_of_ne (fun e => none (round, value) (by simp) e.symm)]
        exact h.empty i hi fun x mem => none x (List.mem_cons_of_mem _ mem)
      · intro early x mem
        rcases List.mem_cons.mp mem with rfl | mem
        · rfl
        · exact h.present early x mem
      · rw [top_cons]
        dsimp only
        omega

/-- The first step of a round. -/
theorem Fits.next (h : Fits l ring round full) (value : ℕ) :
    Fits ((round + 1, value) :: l.filter fun e => decide (round + 1 < e.1 + 10))
      (Function.update ring ((round + 1) % 10) value) (round + 1) true := by
  have kept : ∀ x ∈ l.filter (fun e => decide (round + 1 < e.1 + 10)), x ∈ l ∧ x.1 ≤ round ∧ round + 1 < x.1 + 10 := by
    intro x mem
    rw [List.mem_filter, decide_eq_true_iff] at mem
    exact ⟨mem.1, (h.window x mem.1).1, mem.2⟩
  refine ⟨?_, List.pairwise_cons.mpr ⟨fun x mem => Nat.lt_succ_of_le (kept x mem).2.1, h.order.filter _⟩, ?_, ?_, by simp⟩
  · intro x mem
    rcases List.mem_cons.mp mem with rfl | mem
    · simp
    · have := kept x mem; omega
  · intro x mem
    rcases List.mem_cons.mp mem with rfl | mem
    · simp
    · have k := kept x mem
      rw [Function.update_of_ne (by omega)]
      exact h.held x k.1
  · intro i hi none
    have ne : (round + 1) % 10 ≠ i := none (round + 1, value) (by simp)
    rw [Function.update_of_ne ne.symm]
    refine h.empty i hi fun x mem slot => ?_
    have w := h.window x mem
    by_cases inside : round + 1 < x.1 + 10
    · exact none x (List.mem_cons_of_mem _ (List.mem_filter.mpr ⟨mem, by simpa using inside⟩)) slot
    · omega

/-- The first step of a round, as long as the pipe has not been full. -/
theorem fits_single (round value : ℕ) (full : Bool) :
    Fits [(round, value)] (Function.update (fun _ => 0) (round % 10) value) round full := by
  refine ⟨by simp, by simp, by simp, ?_, by simp⟩
  intro i _ none
  rw [Function.update_of_ne (fun e => none (round, value) (by simp) e.symm)]

end BbrProof
