import Proof.TcpRx.Sort

namespace TcpRxProof

/-- Half-open byte ranges, in order, with a genuine hole between neighbors. -/
def Runs (floor : Nat) (xs : List Span) : Prop :=
  (∀ x ∈ xs, floor ≤ x.1 ∧ x.1 < x.2) ∧ xs.Pairwise (fun x y => x.2 < y.1)

def Covers (xs : List Span) (b : Nat) : Prop :=
  ∃ x ∈ xs, x.1 ≤ b ∧ b < x.2

def Seen (frontier : Nat) (xs : List Span) (b : Nat) : Prop :=
  b < frontier ∨ Covers xs b

theorem runs_cons {n : Nat} {x : Span} {xs : List Span} :
    Runs n (x :: xs) ↔ n ≤ x.1 ∧ x.1 < x.2 ∧ Runs (x.2 + 1) xs := by
  simp only [Runs, List.forall_mem_cons, List.pairwise_cons]
  constructor
  · rintro ⟨⟨⟨hn, hp⟩, hxs⟩, hgap, ht⟩
    exact ⟨hn, hp, fun y hy => ⟨hgap y hy, (hxs y hy).2⟩, ht⟩
  · rintro ⟨hn, hp, hxs, ht⟩
    refine ⟨⟨⟨hn, hp⟩, ?_⟩, fun y hy => (hxs y hy).1, ht⟩
    intro y hy
    have := hxs y hy
    omega

theorem covers_cons {x : Span} {xs : List Span} {b : Nat} :
    Covers (x :: xs) b ↔ (x.1 ≤ b ∧ b < x.2) ∨ Covers xs b := by
  simp [Covers]

theorem covers_append {xs ys : List Span} {b : Nat} :
    Covers (xs ++ ys) b ↔ Covers xs b ∨ Covers ys b := by
  simp only [Covers, List.mem_append]
  grind

theorem covers_floor {n b : Nat} {xs : List Span} (h : Runs n xs) (hc : Covers xs b) :
    n ≤ b := by
  obtain ⟨x, hx, hb, _⟩ := hc
  exact (h.1 x hx).1.trans hb

private theorem first_bound {n : Nat} {x y : Span} {xs ys : List Span}
    (hx : Runs n (x :: xs)) (hy : Runs n (y :: ys))
    (h : ∀ b, Covers (x :: xs) b → Covers (y :: ys) b) :
    y.1 ≤ x.1 ∧ (y.1 = x.1 → x.2 ≤ y.2) := by
  obtain ⟨_, hxx, _⟩ := runs_cons.mp hx
  obtain ⟨_, hyy, hys⟩ := runs_cons.mp hy
  constructor
  · have hh := h x.1 (covers_cons.mpr (.inl ⟨le_rfl, hxx⟩))
    rcases covers_cons.mp hh with h0 | h0
    · exact h0.1
    · have := covers_floor hys h0
      omega
  · intro he
    by_contra! hlt
    have hh := h y.2 (covers_cons.mpr (.inl ⟨by omega, hlt⟩))
    rcases covers_cons.mp hh with h0 | h0
    · omega
    · have := covers_floor hys h0
      omega

/-- A strict gap makes both the first and last byte boundaries observable.
    The exact range list follows from byte membership, including all holes. -/
theorem runs_unique {n : Nat} {xs ys : List Span} (hx : Runs n xs) (hy : Runs n ys)
    (h : ∀ b, Covers xs b ↔ Covers ys b) : xs = ys := by
  induction xs generalizing ys n with
  | nil =>
    cases ys with
    | nil => rfl
    | cons y ys =>
      have hy0 := (runs_cons.mp hy).2.1
      have := (h y.1).mpr (covers_cons.mpr (.inl ⟨le_rfl, hy0⟩))
      simp [Covers] at this
  | cons x xs ih =>
    cases ys with
    | nil =>
      have hx0 := (runs_cons.mp hx).2.1
      have := (h x.1).mp (covers_cons.mpr (.inl ⟨le_rfl, hx0⟩))
      simp [Covers] at this
    | cons y ys =>
      obtain ⟨ha, ha'⟩ := first_bound hx hy (fun b => (h b).mp)
      obtain ⟨hb, hb'⟩ := first_bound hy hx (fun b => (h b).mpr)
      have he : x = y := Prod.ext (by omega) (by omega)
      subst y
      have hxs := (runs_cons.mp hx).2.2
      have hys := (runs_cons.mp hy).2.2
      congr 1
      apply ih hxs hys
      intro b
      have h0 := h b
      rw [covers_cons, covers_cons] at h0
      constructor
      · intro hc
        have := covers_floor hxs hc
        exact (h0.mp (.inr hc)).resolve_left (by omega)
      · intro hc
        have := covers_floor hys hc
        exact (h0.mpr (.inr hc)).resolve_left (by omega)

theorem seen_unique {f g : Nat} {xs ys : List Span}
    (hx : Runs (f + 1) xs) (hy : Runs (g + 1) ys)
    (h : ∀ b, Seen f xs b ↔ Seen g ys b) : f = g ∧ xs = ys := by
  have he : f = g := by
    rcases Nat.lt_trichotomy f g with hf | he | hg
    · have hc := ((h f).mpr (.inl hf)).resolve_left (Nat.lt_irrefl _)
      have := covers_floor hx hc
      omega
    · exact he
    · have hc := ((h g).mp (.inl hg)).resolve_left (Nat.lt_irrefl _)
      have := covers_floor hy hc
      omega
  subst g
  refine ⟨rfl, runs_unique hx hy ?_⟩
  intro b
  constructor
  · intro hc
    have := covers_floor hx hc
    exact ((h b).mp (.inr hc)).resolve_left (by omega)
  · intro hc
    have := covers_floor hy hc
    exact ((h b).mpr (.inr hc)).resolve_left (by omega)

end TcpRxProof
