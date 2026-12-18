import Proof.TcpRx.OrderedMap
import LeanGuard.Days.TcpWitness
import Batteries.Tactic.OpenPrivate

namespace TcpRxProof

open private Receiver Receiver.mk Receiver.frontier Receiver.ranges LeanGuard.Days.TcpWitness.insert
  from LeanGuard.Days.TcpWitness

/-- The exact set of received bytes after one segment, in canonical form. -/
def Accounts (r : Receiver) (f : Nat) (t : Table) (a b : Nat) : Prop :=
  Runs (Receiver.frontier r + 1) (Receiver.ranges r).toList ∧
  ∀ i, Seen (Receiver.frontier r) (Receiver.ranges r).toList i ↔
    Seen f t.toList i ∨ (a ≤ i ∧ i < b)

/-- Combining with a neighbor moves its bytes from the table into the
    segment. The remaining union is unchanged. -/
private theorem restore {r : Receiver} {f a b lo hi : Nat} {t : Table} {x : Span}
    (hx : x ∈ t.toList) (h : Accounts r f (t.erase x.1) lo hi)
    (hu : ∀ i, (lo ≤ i ∧ i < hi) ↔ (x.1 ≤ i ∧ i < x.2) ∨ (a ≤ i ∧ i < b)) :
    Accounts r f t a b := by
  refine ⟨h.1, fun i => ?_⟩
  rw [h.2, hu]
  simp only [Seen, erase_union hx, or_assoc]

private theorem add_separated {t : Table} {f lo hi : Nat}
    (hr : Runs (f + 1) t.toList) (hlo : f < lo) (hh : lo < hi)
    (hg : ∀ x ∈ t.toList, x.2 < lo ∨ hi < x.1) :
    Accounts (Receiver.mk f (t.insert lo hi)) f t lo hi := by
  have mem : ∀ x, x ∈ (t.insert lo hi).toList ↔ x = (lo, hi) ∨ x ∈ t.toList := by
    intro x
    rw [inserted]
    constructor
    · exact fun h => h.imp_right And.right
    · rintro (h | hx)
      · exact .inl h
      · have := hr.1 x hx
        have := hg x hx
        exact .inr ⟨by omega, hx⟩
  constructor
  · change Runs (f + 1) (t.insert lo hi).toList
    apply table_runs
    · intro x hx
      rcases (mem x).mp hx with rfl | hx
      · exact ⟨hlo, hh⟩
      · exact hr.1 x hx
    · intro x hx y hy hlt
      rcases (mem x).mp hx with rfl | hx <;> rcases (mem y).mp hy with rfl | hy
      · omega
      · have := hr.1 y hy
        have := hg y hy
        omega
      · have := hg x hx
        omega
      · exact runs_gap hr hx hy hlt
  · intro i
    change Seen f (t.insert lo hi).toList i ↔ _
    simp only [Seen, Covers, mem, or_and_right, exists_or, exists_eq_left]
    simp only [or_left_comm, or_comm]

/-- The final branch of TcpWitness.insert, definitionally after its
    predecessor and successor lookups have reduced. -/
private def finish (f lo hi : Nat) (t : Table) : Receiver :=
  if lo == f then Receiver.mk hi t else Receiver.mk f (t.insert lo hi)

private theorem finish_spec {t : Table} {f lo hi : Nat}
    (hr : Runs (f + 1) t.toList) (hlo : f ≤ lo) (hh : lo < hi)
    (hg : ∀ x ∈ t.toList, x.2 < lo ∨ hi < x.1) :
    Accounts (finish f lo hi t) f t lo hi := by
  unfold finish
  by_cases h : lo = f
  · subst lo
    simp only [beq_self_eq_true, ite_true]
    constructor
    · change Runs (hi + 1) t.toList
      refine ⟨?_, hr.2⟩
      intro x hx
      have := hr.1 x hx
      have := hg x hx
      exact ⟨by omega, by omega⟩
    · intro i
      change Seen hi t.toList i ↔ _
      unfold Seen
      by_cases hc : Covers t.toList i
      · simp [hc]
      · simp only [hc, or_false]
        omega
  · simp only [beq_iff_eq, h, ite_false]
    exact add_separated hr (by omega) hh hg

/-- The remaining continuation after the predecessor lookup. -/
private def right (f k lo hi : Nat) (t : Table) : Receiver :=
  match t.getEntryGE? k with
  | some (a, b) =>
    if a == hi then finish f lo b (t.erase a)
    else finish f lo hi t
  | _ => finish f lo hi t

private theorem right_spec {t : Table} {f k lo hi : Nat}
    (hr : Runs (f + 1) t.toList) (hlo : f ≤ lo) (hleft : lo ≤ k) (hh : k < hi)
    (hg : ∀ x ∈ t.toList, x.2 < lo ∨ hi ≤ x.1) :
    Accounts (right f k lo hi t) f t lo hi := by
  unfold right
  cases hp : t.getEntryGE? k with
  | none =>
    apply finish_spec hr hlo (by omega)
    intro x hx
    have := ge_none hp x hx
    have := hg x hx
    omega
  | some x =>
    obtain ⟨hx, hk, hn⟩ := ge_some hp
    have hxv := hr.1 x hx
    have hgap := hg x hx
    rcases x with ⟨u, v⟩
    simp only [beq_iff_eq]
    by_cases he : u = hi
    · simp only [he, ite_true]
      subst u
      apply restore hx
      · apply finish_spec (erase_runs hr hi) hlo (by omega)
        intro z hz
        obtain ⟨hne, hm⟩ := erased.mp hz
        rcases hg z hm with hleft' | hright
        · exact .inl hleft'
        · exact .inr (runs_gap hr hx hm (by omega))
      · intro i
        omega
    · simp only [he, ite_false]
      apply finish_spec hr hlo (by omega)
      intro z hz
      rcases hg z hz with hleft' | hright
      · exact .inl hleft'
      · have := hn z hz (by omega)
        omega

private theorem left_join {t : Table} {f a b : Nat} {x : Span}
    (hr : Runs (f + 1) t.toList) (hab : a < b)
    (hseg : ∀ z ∈ t.toList, a < z.1 → b ≤ z.1)
    (hp : t.getEntryLE? a = some x) (hj : a ≤ x.2) :
    Accounts (right f a x.1 (max x.2 b) (t.erase x.1)) f t a b := by
  obtain ⟨hx, hk, hn⟩ := le_some hp
  have hxv := hr.1 x hx
  apply restore hx
  · apply right_spec (erase_runs hr x.1) (by omega) hk (by omega)
    intro z hz
    obtain ⟨hne, hm⟩ := erased.mp hz
    by_cases hlt : z.1 < x.1
    · exact .inl (runs_gap hr hm hx hlt)
    · have hz' : a < z.1 := by
        by_contra! h
        have := hn z hm h
        omega
      have := hseg z hm hz'
      have := runs_gap hr hx hm (by omega)
      omega
  · intro i
    omega

theorem witness_ignore (r : Receiver) (a b : Nat) (h : b ≤ Receiver.frontier r) :
    LeanGuard.Days.TcpWitness.insert r a b = r := by
  simp [LeanGuard.Days.TcpWitness.insert, h]

/-- A fresh segment may touch a later run, and a retransmission may be
    contained in a run. A segment cannot straddle a later run's start. -/
theorem witness_normalizes (r : Receiver) (a b : Nat)
    (hr : Runs (Receiver.frontier r + 1) (Receiver.ranges r).toList)
    (ha : Receiver.frontier r ≤ a) (hab : a < b)
    (hseg : ∀ x ∈ (Receiver.ranges r).toList, a < x.1 → b ≤ x.1) :
    Accounts (LeanGuard.Days.TcpWitness.insert r a b) (Receiver.frontier r) (Receiver.ranges r) a b := by
  have hnew : ¬b ≤ Receiver.frontier r := by omega
  simp only [LeanGuard.Days.TcpWitness.insert, hnew, ite_false]
  cases hp : (Receiver.ranges r).getEntryLE? a with
  | none =>
    apply right_spec hr ha (le_refl _) hab
    intro x hx
    exact .inr (hseg x hx (le_none hp x hx))
  | some x =>
    rcases x with ⟨u, v⟩
    by_cases hj : v ≥ a
    · simp only [hj, ite_true]
      exact left_join hr hab hseg hp hj
    · simp only [hj, ite_false]
      apply right_spec hr ha (le_refl _) hab
      intro z hz
      by_cases hlt : a < z.1
      · exact .inr (hseg z hz hlt)
      · obtain ⟨hx, hk, hn⟩ := le_some hp
        have := hn z hz (by omega)
        by_cases he : z.1 = u
        · rw [same_start hz hx he]
          omega
        · have := runs_gap hr hz hx (by omega)
          omega

/-- An active positive segment must respect the current contiguous prefix
    and the starts of later runs for the witness to remain canonical. -/
def Canonical (r : Receiver) : Prop :=
  Runs (Receiver.frontier r + 1) (Receiver.ranges r).toList

private theorem finish_floor {f lo hi : Nat} {t : Table}
    (h : Canonical (finish f lo hi t)) : f ≤ lo := by
  by_cases he : lo = f
  · exact he.ge
  simp only [finish, beq_iff_eq, he, ite_false] at h
  change Runs (f + 1) (t.insert lo hi).toList at h
  exact Nat.le_of_lt (h.1 (lo, hi) (inserted.mpr (.inl rfl))).1

private theorem right_floor {f k lo hi : Nat} {t : Table}
    (h : Canonical (right f k lo hi t)) : f ≤ lo := by
  unfold right at h
  cases hp : t.getEntryGE? k with
  | none =>
    rw [hp] at h
    exact finish_floor h
  | some x =>
    rcases x with ⟨u, v⟩
    by_cases he : u = hi
    · simp only [hp, beq_iff_eq, he, ite_true] at h
      exact finish_floor h
    · simp only [hp, beq_iff_eq, he, ite_false] at h
      exact finish_floor h

private theorem right_bound {f k lo hi : Nat} {t : Table}
    (h : Canonical (right f k lo hi t)) (hl : lo ≤ k) :
    ∀ x ∈ t.toList, k < x.1 → hi ≤ x.1 := by
  intro x hx hk
  by_contra! hlt
  unfold right at h
  cases hp : t.getEntryGE? k with
  | none =>
    have := ge_none hp x hx
    omega
  | some y =>
    obtain ⟨_, _, hn⟩ := ge_some hp
    rcases y with ⟨u, v⟩
    have hu : u < hi := (hn x hx hk.le).trans_lt hlt
    simp only [hp, beq_iff_eq, hu.ne, ite_false, finish] at h
    split at h
    · change Runs (hi + 1) t.toList at h
      have := h.1 x hx
      omega
    · change Runs (f + 1) (t.insert lo hi).toList at h
      have hm : x ∈ (t.insert lo hi).toList := inserted.mpr (.inr ⟨by omega, hx⟩)
      have hm' : (lo, hi) ∈ (t.insert lo hi).toList := inserted.mpr (.inl rfl)
      have := runs_gap h hm' hm (by omega)
      omega

theorem witness_canonical_iff (r : Receiver) (a b : Nat)
    (hr : Canonical r) (hab : a < b) (hnew : Receiver.frontier r < b) :
    Canonical (LeanGuard.Days.TcpWitness.insert r a b) ↔
      Receiver.frontier r ≤ a ∧
      ∀ x ∈ (Receiver.ranges r).toList, a < x.1 → b ≤ x.1 := by
  constructor
  · intro hc
    have h : ¬ b ≤ Receiver.frontier r := by omega
    simp only [LeanGuard.Days.TcpWitness.insert, h, ite_false] at hc
    cases hp : (Receiver.ranges r).getEntryLE? a with
    | none =>
      rw [hp] at hc
      change Canonical (right (Receiver.frontier r) a a b (Receiver.ranges r)) at hc
      exact ⟨right_floor hc, right_bound hc le_rfl⟩
    | some y =>
      obtain ⟨_, hy, _⟩ := le_some hp
      rcases y with ⟨u, v⟩
      by_cases hj : v ≥ a
      · simp only [hp, hj, ite_true] at hc
        change Canonical (right (Receiver.frontier r) a u (max v b)
          ((Receiver.ranges r).erase u)) at hc
        refine ⟨(right_floor hc).trans hy, ?_⟩
        intro x hx ha
        have hm : x ∈ ((Receiver.ranges r).erase u).toList :=
          erased.mpr ⟨by omega, hx⟩
        exact (Nat.le_max_right v b).trans (right_bound hc hy x hm ha)
      · simp only [hp, hj, ite_false] at hc
        change Canonical (right (Receiver.frontier r) a a b (Receiver.ranges r)) at hc
        exact ⟨right_floor hc, right_bound hc le_rfl⟩
  · rintro ⟨ha, hseg⟩
    exact (witness_normalizes r a b hr ha hab hseg).1

end TcpRxProof
