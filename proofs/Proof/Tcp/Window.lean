import Proof.Tcp.Host

/-! The new-data part of a burst. The final packet may spend the remainder of a
Reno window, costing one more packet than the reduction in the nominal count.
The estimate telescopes even when the same byte window is split repeatedly. -/

namespace TcpProof.Window

open TcpHost

theorem amount_bounds (c : Bool) (m left room : ℕ) :
    amount c m left room ≤ m ∧ amount c m left room ≤ left ∧
    amount c m left room ≤ room := by
  unfold amount
  split <;> omega

theorem zero_room (c r : Bool) (m left : ℕ) : lengths c r m left 0 = [] := by
  rw [lengths]
  have h := (amount_bounds c m left 0).2.2
  simp [Nat.eq_zero_of_le_zero h]

theorem zero_left (c r : Bool) (m room : ℕ) : lengths c r m 0 room = [] := by
  rw [lengths]
  have h := (amount_bounds c m 0 room).2.1
  simp [Nat.eq_zero_of_le_zero h]

theorem nominal_zero {m : ℕ} (hm : 0 < m) : nominal 0 m = 0 := by
  exact Nat.div_eq_of_lt (by omega)

theorem nominal_step {m left : ℕ} (hm : 0 < m) (hl : 0 < left) :
    nominal left m = 1 + (left - 1) / m := by
  unfold nominal
  rw [show left + (m - 1) = left - 1 + m by omega, Nat.add_div_right _ hm, Nat.add_comm]

theorem nominal_packet {m left : ℕ} (hm : 0 < m) (hl : 0 < left) :
    nominal left m = 1 + nominal (left - min m left) m := by
  rw [nominal_step hm hl]
  by_cases h : left ≤ m
  · rw [min_eq_right h, Nat.sub_self, nominal_zero hm, Nat.div_eq_of_lt (by omega : left - 1 < m)]
  · rw [min_eq_left (by omega : m ≤ left)]
    unfold nominal
    rw [show left - m + (m - 1) = left - 1 by omega]

theorem nominal_mono {a b : ℕ} (h : a ≤ b) (m : ℕ) : nominal a m ≤ nominal b m :=
  Nat.div_le_div_right (Nat.add_le_add_right h _)

/-- A list of positive sends within both budgets, and at most one packet in
recovery. The last inequality is the amortized cost of a window split. -/
structure Fits (r : Bool) (m left room : ℕ) (ns : List ℕ) : Prop where
  sizes : ∀ n ∈ ns, 0 < n ∧ n ≤ m
  bytes : ns.sum ≤ left
  window : ns.sum ≤ room
  recovery : r → ns.length ≤ 1
  cost : ns.length + nominal (left - ns.sum) m ≤ nominal left m + 1

theorem empty (r : Bool) (m left room : ℕ) : Fits r m left room [] := by
  constructor <;> simp

theorem single {r : Bool} {m left room n : ℕ} (pos : 0 < n)
    (hm : n ≤ m) (hl : n ≤ left) (hr : n ≤ room) : Fits r m left room [n] := by
  have := nominal_mono (Nat.sub_le left n) m
  constructor <;> simp [pos, hm, hl, hr]
  omega

theorem full_head {r : Bool} {m left room n : ℕ} {ns : List ℕ}
    (hm : 0 < m) (h : n = min m left) (pos : 0 < n) (hr : n ≤ room)
    (tail : Fits r m (left - n) (room - n) ns) (mode : r = false) :
    Fits r m left room (n :: ns) := by
  have hl : n ≤ left := by omega
  have hn := nominal_packet hm (show 0 < left by omega)
  rw [← h] at hn
  obtain ⟨sizes, bytes, window, _, cost⟩ := tail
  constructor
  · intro k hk
    rcases List.mem_cons.mp hk with rfl | mem
    · omega
    · exact sizes _ mem
  · rw [List.sum_cons]; omega
  · rw [List.sum_cons]; omega
  · simp [mode]
  · rw [List.sum_cons, List.length_cons, ← Nat.sub_sub]
    omega

theorem fits (c r : Bool) {m : ℕ} (hm : 0 < m) (left room : ℕ) :
    Fits r m left room (lengths c r m left room) := by
  let n := amount c m left room
  obtain ⟨hm', hl, hr⟩ : n ≤ m ∧ n ≤ left ∧ n ≤ room := amount_bounds c m left room
  rw [lengths]
  by_cases z : n = 0
  · simp only [show amount c m left room = 0 from z, ↓reduceDIte]
    exact empty _ _ _ _
  have pos : 0 < n := Nat.pos_of_ne_zero z
  simp only [show amount c m left room ≠ 0 from z, ↓reduceDIte]
  cases r
  · simp only [Bool.false_eq_true, ↓reduceIte]
    by_cases h : n = min m left
    · exact full_head hm h pos hr (fits c false hm (left - n) (room - n)) rfl
    · have hr' : room - n = 0 := by
        unfold n amount at *
        split_ifs at * <;> omega
      rw [show room - amount c m left room = 0 from hr', zero_room]
      exact single pos hm' hl hr
  · simp only [↓reduceIte]
    exact single pos hm' hl hr
termination_by left
decreasing_by omega

theorem burst_length (owner nodes flow now seq cursor : ℕ) (retry : Option (ℕ × ℕ))
    (ns : List ℕ) :
    (burst owner nodes flow now seq cursor retry ns).length =
      retry.toList.length + ns.length := by
  have aux (s i : ℕ) : (fresh owner nodes flow now s i ns).length = ns.length := by
    induction ns generalizing s i with
    | nil => rfl
    | cons x xs ih => simp only [fresh, List.length_cons, ih]
  cases retry <;> simp [burst, aux, Nat.add_comm]

end TcpProof.Window
