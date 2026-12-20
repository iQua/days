import Proof.Tcp.Stream
import Mathlib.Data.Nat.Find

/-! The receive merge over canonical held ranges, as lists of natural numbers. The ordered pass
keeps the ranges wholly before the segment (`before`), joins the ranges that overlap or touch
it (`absorb`), and keeps the rest; this file proves that the result is exactly
`TcpStream.Receive`. `Receive.lean` connects it to the extracted Rust loops. -/

namespace TcpProof.Merge

open TcpStream

/-- Bytes in a held range. -/
def In (b : ℕ) (r : Range) : Prop := r.1 ≤ b ∧ b < r.2

/-- Bytes in some held range. -/
def Covered (L : List Range) (b : ℕ) : Prop := ∃ r ∈ L, In b r

theorem covered_append (A B : List Range) (b : ℕ) :
    Covered (A ++ B) b ↔ Covered A b ∨ Covered B b := by
  simp only [Covered, List.mem_append]
  constructor
  · rintro ⟨r, h | h, i⟩
    · exact Or.inl ⟨r, h, i⟩
    · exact Or.inr ⟨r, h, i⟩
  · rintro (⟨r, h, i⟩ | ⟨r, h, i⟩)
    · exact ⟨r, Or.inl h, i⟩
    · exact ⟨r, Or.inr h, i⟩

theorem covered_cons (r : Range) (L : List Range) (b : ℕ) :
    Covered (r :: L) b ↔ In b r ∨ Covered L b := by
  simp only [Covered, List.mem_cons]
  constructor
  · rintro ⟨x, rfl | h, i⟩
    · exact Or.inl i
    · exact Or.inr ⟨x, h, i⟩
  · rintro (i | ⟨x, h, i⟩)
    · exact ⟨r, Or.inl rfl, i⟩
    · exact ⟨x, Or.inr h, i⟩

theorem covered_nil (b : ℕ) : ¬Covered [] b := by simp [Covered]

theorem received_iff (f : ℕ) (L : List Range) (b : ℕ) : Received f L b ↔ b < f ∨ Covered L b := by
  rfl

theorem canonical_append (a : ℕ) (A B : List Range) :
    Canonical a (A ++ B) ↔ Canonical a A ∧ Canonical (lastEnd a A) B := by
  induction A generalizing a with
  | nil => simp [Canonical, lastEnd]
  | cons r A ih =>
    simp only [List.cons_append, Canonical, lastEnd, ih]
    tauto

/-- Every range of a canonical list starts beyond its lower bound and ends after it starts. -/
theorem canonical_mem {a : ℕ} {L : List Range} (h : Canonical a L) :
    ∀ r ∈ L, a < r.1 ∧ r.1 < r.2 := by
  induction L generalizing a with
  | nil => simp
  | cons x L ih =>
    obtain ⟨ax, xx, rest⟩ := h
    intro r hr
    rcases List.mem_cons.mp hr with rfl | hr
    · exact ⟨ax, xx⟩
    · obtain ⟨p, q⟩ := ih rest r hr
      exact ⟨by omega, q⟩

/-- The last end bounds every end of a canonical list. -/
theorem canonical_last {a : ℕ} {L : List Range} (h : Canonical a L) :
    a ≤ lastEnd a L ∧ ∀ r ∈ L, r.2 ≤ lastEnd a L := by
  induction L generalizing a with
  | nil => simp [lastEnd]
  | cons x L ih =>
    obtain ⟨ax, xx, rest⟩ := h
    obtain ⟨p, q⟩ := ih rest
    refine ⟨by simp only [lastEnd]; omega, fun r hr => ?_⟩
    rcases List.mem_cons.mp hr with rfl | hr
    · exact p
    · exact q r hr

/-- Split `L` before its first range that does not end before `s`. -/
def cut (s : ℕ) : List Range → List Range × List Range
  | [] => ([], [])
  | r :: L => if r.2 < s then ((r :: (cut s L).1), (cut s L).2) else ([], r :: L)

theorem cut_append (s : ℕ) (L : List Range) : (cut s L).1 ++ (cut s L).2 = L := by
  induction L with
  | nil => rfl
  | cons r L ih => simp only [cut]; split_ifs <;> simp [ih]

theorem cut_before (s : ℕ) (L : List Range) : ∀ r ∈ (cut s L).1, r.2 < s := by
  induction L with
  | nil => simp [cut]
  | cons x L ih =>
    simp only [cut]; split_ifs with h
    · intro r hr; rcases List.mem_cons.mp hr with rfl | hr
      · exact h
      · exact ih r hr
    · simp

theorem cut_after (s : ℕ) (L : List Range) :
    match (cut s L).2 with
    | [] => True
    | y :: _ => s ≤ y.2 := by
  induction L with
  | nil => trivial
  | cons x L ih => simp only [cut]; split_ifs with h
                   · exact ih
                   · show s ≤ x.2; omega

/-- Join the ranges that start at or below the current end into `[l, h)`; return the joined
interval and the ranges after it. -/
def absorb : ℕ → ℕ → List Range → ℕ × ℕ × List Range
  | l, h, [] => (l, h, [])
  | l, h, x :: xs => if x.1 ≤ h then absorb (min l x.1) (max h x.2) xs else (l, h, x :: xs)

theorem absorb_spec (l h : ℕ) (xs : List Range) (a : ℕ) (can : Canonical a xs)
    (lh : l < h) (ends : ∀ y ∈ xs, l ≤ y.2) :
    let o := absorb l h xs
    o.1 ≤ l ∧ h ≤ o.2.1 ∧
      (∃ pre, xs = pre ++ o.2.2 ∧
        (∀ b, (o.1 ≤ b ∧ b < o.2.1) ↔ (l ≤ b ∧ b < h) ∨ Covered pre b) ∧
        (∀ r ∈ pre, r.2 ≤ o.2.1)) ∧
      (∀ m, m < l → (∀ y ∈ xs, m < y.1) → m < o.1) ∧
      (match o.2.2 with
        | [] => True
        | z :: zs => o.2.1 < z.1 ∧ Canonical z.2 zs) := by
  induction xs generalizing l h a with
  | nil =>
    simp only [absorb]
    refine ⟨le_refl _, le_refl _, ⟨[], rfl, fun b => ?_, by simp⟩, fun m ml _ => ml, trivial⟩
    simp [covered_nil]
  | cons x xs ih =>
    obtain ⟨ax, xx, rest⟩ := can
    simp only [absorb]
    split_ifs with joins
    · have lh' : min l x.1 < max h x.2 := by omega
      have ends' : ∀ y ∈ xs, min l x.1 ≤ y.2 :=
        fun y hy => le_trans (min_le_left _ _) (ends y (List.mem_cons_of_mem _ hy))
      obtain ⟨lo, hi, ⟨pre, eq, set, bnd⟩, below, tail⟩ := ih (min l x.1) (max h x.2) x.2 rest lh' ends'
      have xl : l ≤ x.2 := ends x (List.mem_cons_self ..)
      refine ⟨le_trans lo (min_le_left _ _), le_trans (le_max_left _ _) hi,
        ⟨x :: pre, by rw [List.cons_append, ← eq], fun b => ?_, ?_⟩, fun m ml all => ?_, tail⟩
      · rw [set, covered_cons]
        simp only [In]
        constructor
        · rintro ((⟨p, q⟩) | c)
          · by_cases hx : x.1 ≤ b ∧ b < x.2
            · exact Or.inr (Or.inl hx)
            · exact Or.inl ⟨by omega, by omega⟩
          · exact Or.inr (Or.inr c)
        · rintro ((⟨p, q⟩) | (⟨p, q⟩) | c)
          · exact Or.inl ⟨by omega, by omega⟩
          · exact Or.inl ⟨by omega, by omega⟩
          · exact Or.inr c
      · intro r hr
        rcases List.mem_cons.mp hr with rfl | hr
        · exact le_trans (le_max_right _ _) hi
        · exact bnd r hr
      · have mx : m < x.1 := all x (List.mem_cons_self ..)
        exact below m (lt_min ml mx) (fun y hy => all y (List.mem_cons_of_mem _ hy))
    · refine ⟨le_refl _, le_refl _, ⟨[], rfl, fun b => ?_, by simp⟩, fun m ml _ => ml, ?_⟩
      · simp [covered_nil]
      · exact ⟨show h < x.1 by omega, rest⟩

theorem lastEnd_le {a t : ℕ} {L : List Range} (at' : a ≤ t) (ends : ∀ r ∈ L, r.2 ≤ t) :
    lastEnd a L ≤ t := by
  induction L generalizing a with
  | nil => exact at'
  | cons x L ih =>
    exact ih (ends x (List.mem_cons_self ..)) (fun r hr => ends r (List.mem_cons_of_mem _ hr))

theorem lastEnd_mem (a : ℕ) {L : List Range} (ne : L ≠ []) : ∃ r ∈ L, lastEnd a L = r.2 := by
  induction L generalizing a with
  | nil => exact absurd rfl ne
  | cons x L ih =>
    cases L with
    | nil => exact ⟨x, List.mem_cons_self .., rfl⟩
    | cons y L =>
      obtain ⟨r, hr, eq⟩ := ih x.2 (List.cons_ne_nil _ _)
      exact ⟨r, List.mem_cons_of_mem _ hr, eq⟩

/-- The ordered merge: keep the ranges before the segment, join those touching it, and either
advance the frontier over the joined interval or hold it. -/
def merge (frontier : ℕ) (held : List Range) (start stop : ℕ) : ℕ × List Range :=
  if stop ≤ start ∨ stop ≤ frontier then (frontier, held)
  else
    let o := absorb start stop (cut start held).2
    if o.1 ≤ frontier then (o.2.1, (cut start held).1 ++ o.2.2)
    else (frontier, (cut start held).1 ++ (o.1, o.2.1) :: o.2.2)

theorem canonical_ends {a : ℕ} {y : Range} {ys : List Range} (h : Canonical a (y :: ys)) :
    ∀ z ∈ ys, y.2 < z.1 :=
  fun z hz => (canonical_mem h.2.2 z hz).1

/-- The ordered merge of a segment into canonical held ranges is `TcpStream.Receive`. -/
theorem merge_receive (frontier : ℕ) (held : List Range) (start stop : ℕ)
    (can : Canonical frontier held) :
    Receive frontier held start stop (merge frontier held start stop).1
      (merge frontier held start stop).2 := by
  unfold merge
  split_ifs with early
  · refine ⟨can, fun b => ?_⟩
    simp only [received_iff]
    constructor
    · exact Or.inl
    · rintro (h | ⟨p, q⟩)
      · exact h
      · exact Or.inl (by omega)
  have segment : start < stop ∧ frontier < stop := by omega
  set A := (cut start held).1 with hA
  set xs := (cut start held).2 with hxs
  have hsplit : held = A ++ xs := (cut_append start held).symm
  have inA := cut_before start held
  have headX := cut_after start held
  rw [← hA] at inA
  rw [← hxs] at headX
  have can0 := can
  rw [hsplit, canonical_append] at can0
  obtain ⟨canA, canX⟩ := can0
  have ends : ∀ y ∈ xs, start ≤ y.2 := by
    intro y hy
    cases hx : xs with
    | nil => rw [hx] at hy; simp at hy
    | cons z zs =>
      rw [hx] at headX hy canX
      rcases List.mem_cons.mp hy with rfl | hy
      · exact headX
      · have := canonical_ends canX y hy
        have := (canonical_mem canX.2.2 y hy).2
        omega
  obtain ⟨lo, hi, ⟨pre, eq, set, bnd⟩, below, tail⟩ :=
    absorb_spec start stop xs (lastEnd frontier A) canX segment.1 ends
  have afterF : ∀ y ∈ xs, frontier < y.1 := fun y hy =>
    (canonical_mem can y (by rw [hsplit]; exact List.mem_append_right _ hy)).1
  set o := absorb start stop xs with ho
  dsimp only
  split_ifs with low
  · -- The segment reaches the frontier: no range lies before it, and the frontier advances.
    have hA0 : A = [] := by
      cases hAc : A with
      | nil => rfl
      | cons r rs =>
        exfalso
        rw [hAc] at canA inA
        have r1 := canA.1
        have r2 := canA.2.1
        have r3 := inA r (List.mem_cons_self ..)
        have := below frontier (by omega) afterF
        omega
    rw [hA0, List.nil_append]
    rw [hA0, List.nil_append] at hsplit
    refine ⟨?_, fun b => ?_⟩
    · cases h : o.2.2 with
      | nil => trivial
      | cons z zs =>
        rw [h] at tail
        exact ⟨tail.1, (canonical_mem canX z (by rw [eq, h]; simp)).2, tail.2⟩
    · have sb := set b
      simp only [received_iff, hsplit, eq, covered_append] at *
      constructor
      · rintro (lt | c)
        · by_cases bf : b < frontier
          · exact Or.inl (Or.inl bf)
          · rcases sb.mp ⟨by omega, lt⟩ with sg | c
            · exact Or.inr sg
            · exact Or.inl (Or.inr (Or.inl c))
        · exact Or.inl (Or.inr (Or.inr c))
      · rintro ((lt | c | c) | sg)
        · exact Or.inl (by omega)
        · exact Or.inl (sb.mpr (Or.inr c)).2
        · exact Or.inr c
        · exact Or.inl (sb.mpr (Or.inl sg)).2
  · -- The joined interval stays held beyond the frontier.
    have lastLt : lastEnd frontier A < o.1 := by
      by_cases hAe : A = []
      · rw [hAe]; simp only [lastEnd]; omega
      · obtain ⟨r, hr, req⟩ := lastEnd_mem frontier hAe
        have r3 := inA r hr
        exact below _ (by omega) (fun y hy => (canonical_mem canX y hy).1)
    refine ⟨?_, fun b => ?_⟩
    · rw [canonical_append]
      refine ⟨canA, lastLt, by omega, ?_⟩
      cases h : o.2.2 with
      | nil => trivial
      | cons z zs =>
        rw [h] at tail
        exact ⟨tail.1, (canonical_mem canX z (by rw [eq, h]; simp)).2, tail.2⟩
    · have sb := set b
      simp only [received_iff, hsplit, eq, covered_append, covered_cons, In] at *
      constructor
      · rintro (lt | c | ⟨p, q⟩ | c)
        · exact Or.inl (Or.inl lt)
        · exact Or.inl (Or.inr (Or.inl c))
        · rcases sb.mp ⟨p, q⟩ with sg | c
          · exact Or.inr sg
          · exact Or.inl (Or.inr (Or.inr (Or.inl c)))
        · exact Or.inl (Or.inr (Or.inr (Or.inr c)))
      · rintro ((lt | c | c | c) | sg)
        · exact Or.inl lt
        · exact Or.inr (Or.inl c)
        · exact Or.inr (Or.inr (Or.inl (sb.mpr (Or.inr c))))
        · exact Or.inr (Or.inr (Or.inr c))
        · exact Or.inr (Or.inr (Or.inl (sb.mpr (Or.inl sg))))

/-- A canonical receiver whose received bytes all lie below `t` is within `t`. -/
theorem admitted_of_bound {f t : ℕ} {L : List Range} (can : Canonical f L)
    (below : ∀ b, Received f L b → b < t) : f ≤ t ∧ lastEnd f L ≤ t := by
  have ft : f ≤ t := by
    by_contra h
    exact absurd (below t (Or.inl (by omega))) (by omega)
  refine ⟨ft, lastEnd_le ft fun r hr => ?_⟩
  have := (canonical_mem can r hr).2
  have := below (r.2 - 1) (Or.inr ⟨r, hr, by omega, by omega⟩)
  omega

/-- Receiving a segment within the flow keeps the receiver admitted. -/
theorem merge_admitted {total frontier : ℕ} {held : List Range} (start stop : ℕ)
    (adm : ReceiverAdmitted total frontier held) (fits : stop ≤ total) :
    ReceiverAdmitted total (merge frontier held start stop).1 (merge frontier held start stop).2 := by
  obtain ⟨ft, can, lt⟩ := adm
  obtain ⟨can', eq⟩ := merge_receive frontier held start stop can
  have last := canonical_last can
  obtain ⟨a, b⟩ := admitted_of_bound (t := total) can' fun b r => by
    rcases (eq b).mp r with (lt' | ⟨x, hx, p, q⟩) | ⟨p, q⟩
    · omega
    · have := last.2 x hx; omega
    · omega
  exact ⟨a, can', b⟩

end TcpProof.Merge
