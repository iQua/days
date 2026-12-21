import Proof.Fel.Choose

/-! # Duplicate diagnostics, minimum removal and the Scalar caller's guard -/

namespace FelProof

open DaysExecutor

def sameHead (k : EventKey) (es : List Event) :=
  es.head?.any fun e => e.key = k

def peekKey (q : Layout) : Option EventKey :=
  match q.heap, q.timers with
  | [], [] => none
  | a :: _, [] => some a.key
  | [], t :: _ => some t.key
  | a :: _, t :: _ => some (if t.key < a.key then t.key else a.key)

/-- The small-queue model checks one minimum. The shared Rust merge checks
    both heads. The two tests agree after a minimum removal. -/
def duplicate (q : Layout) (k : EventKey) : Bool :=
  if q.floor = none then decide (peekKey q = some k)
  else sameHead k q.heap || sameHead k q.timers

variable {q next : Layout} {e : Event} {p : List Event}

private theorem sameHead_iff (es : List Event) (k : EventKey)
    (ordered : Ordered es) (lo : ∀ a ∈ es, k ≤ a.key) :
    sameHead k es = true ↔ ∃ a ∈ es, a.key = k := by
  cases es with
  | nil => simp [sameHead]
  | cons a tail =>
    simp only [sameHead, List.head?_cons, Option.any_some, decide_eq_true_eq]
    constructor
    · exact fun h => ⟨a, List.mem_cons_self, h⟩
    · rintro ⟨x, hx, rfl⟩
      exact EventKey.le_antisymm (ordered.first _ hx) (lo _ List.mem_cons_self)

private theorem peekKey_iff (c : Choice q e next) :
    peekKey next = some e.key ↔ sameHead e.key next.heap ∨ sameHead e.key next.timers := by
  cases hh : next.heap with
  | nil => cases ht : next.timers <;> simp [peekKey, sameHead, hh, ht]
  | cons a as =>
    cases ht : next.timers with
    | nil => simp [peekKey, sameHead, hh, ht]
    | cons t ts =>
      simp only [peekKey, hh, ht, Option.some.injEq, sameHead, List.head?_cons,
        Option.any_some, decide_eq_true_eq]
      have ha := c.heap a (by simp [hh])
      have htim := c.timers t (by simp [ht])
      split
      next lt =>
        refine ⟨Or.inr, fun h => h.elim (fun eq => ?_) id⟩
        exact EventKey.le_antisymm (eq ▸ EventKey.lt_implies_le lt) htim
      next ge =>
        refine ⟨Or.inl, fun h => h.elim id (fun eq => ?_)⟩
        rcases (EventKey.lt_trichotomy t.key a.key).resolve_left ge with same | lt
        · exact same.symm.trans eq
        · exact EventKey.le_antisymm (eq ▸ EventKey.lt_implies_le lt) ha

theorem duplicate_heads (c : Choice q e next) :
    duplicate next e.key = (sameHead e.key next.heap || sameHead e.key next.timers) := by
  apply Bool.eq_iff_iff.mpr
  rw [Bool.or_eq_true]
  unfold duplicate
  split
  · rw [decide_eq_true_eq, peekKey_iff c]
  · rw [Bool.or_eq_true]

theorem duplicate_iff (c : Choice q e next) :
    duplicate next e.key = true ↔ e.key ∈ next.contents.map Event.key := by
  rw [duplicate_heads c, Bool.or_eq_true, sameHead_iff _ _ c.shape.heap c.heap,
    sameHead_iff _ _ c.shape.timers c.timers]
  simp only [Layout.contents, List.map_append, List.mem_append, List.mem_map]
  constructor
  · exact Or.imp_right Or.inl
  · rintro (a | b | ⟨v, ⟨x, hx, rfl⟩, eq⟩)
    · exact .inl a
    · exact .inr b
    · have lt := c.later x hx
      rw [eq] at lt
      exact False.elim (Nat.lt_irrefl _ lt)

/-- The exact key test comes after removal, even on the small path. -/
def popHot (q : Layout) : Except EventKey (Option (Event × Layout)) :=
  match choose (prepare q) with
  | none => .ok none
  | some (a, after) =>
    if duplicate after a.key then .error a.key else .ok (some (a, after))

theorem Choice.refines (c : Choice q e next) (r : Rep q p) :
    ∃ rest, p = e :: rest ∧ Rep next rest ∧ duplicate next e.key ≠ true ∧
      next.base ≤ e.key.timeNs := by
  have pm := c.perm.symm.trans r.perm
  have he := pm.subset List.mem_cons_self
  have minKey : ∀ x ∈ p, e.key ≤ x.key := by
    intro x hx
    rcases List.mem_cons.mp (pm.symm.subset hx) with rfl | h
    · exact EventKey.le_refl _
    · exact c.least x h
  cases p with
  | nil => contradiction
  | cons a rest =>
    have eq := least_head r.valid e he minKey
    subst a
    have pm' := pm.cons_inv
    refine ⟨rest, rfl, ⟨c.shape, (List.pairwise_cons.mp r.valid).2, pm',
      fun x hx => r.fits _ (List.mem_cons_of_mem _ hx),
      fun fl => c.size.trans (r.small (c.floor.symm.trans fl))⟩, ?_, ?_⟩
    · rw [Ne, duplicate_iff c, (pm'.map Event.key).mem_iff]
      exact (List.nodup_cons.mp (keys_nodup r.valid)).1
    · rw [Layout.base, c.floor]
      exact r.floor_le he

/-- Peeking and popping agree including the empty case. In particular an
    eligible peek cannot lead to the caller's failed expectation. -/
theorem pop_refines (r : Rep q p) :
    match p with
    | [] => peek q = none ∧ popHot q = .ok none
    | a :: rest => peek q = some a.key.timeNs ∧
        ∃ after, popHot q = .ok (some (a, after)) ∧ Rep after rest ∧
          after.base ≤ a.key.timeNs := by
  obtain ⟨rp, ready, pe⟩ := prepare_spec r
  have result := choose_spec rp.toShape ready
  unfold popHot
  cases h : choose (prepare q) with
  | none =>
    rw [h] at result
    have nil : p = [] := List.Perm.eq_nil (by rw [← result.1]; exact rp.perm.symm)
    subst p
    exact ⟨pe.trans result.2, rfl⟩
  | some pair =>
    obtain ⟨a, after⟩ := pair
    rw [h] at result
    have c : Choice (prepare q) a after := result
    obtain ⟨rest, eq, rep, no, floor⟩ := c.refines rp
    subst p
    exact ⟨pe.trans c.time, after, by simp [no], rep, floor⟩

/-- A single iteration up to the dispatch boundary. On a stopped iteration
    there is no pull, cancellation or other mutation of the pending set.
    An error without a key represents the caller's failed expectation. -/
def step (q : Layout) (stop : Nat) (horizon : Option Nat) :
    Except (Option EventKey) (Option Event × Layout) :=
  if (peek q).any (within stop horizon) then
    match popHot q with
    | .error k => .error (some k)
    | .ok none => .error none
    | .ok (some (a, after)) => .ok (some a, after)
  else .ok (none, q)

theorem step_refines (r : Rep q p) (stop : Nat) (horizon : Option Nat) :
    ∃ out after rest, step q stop horizon = .ok (out, after) ∧ Rep after rest ∧
      FelSpec.Next stop horizon p out rest ∧
      (out = none → after = q) ∧ (∀ a, out = some a → after.base ≤ a.key.timeNs) := by
  cases p with
  | nil =>
    have pe : peek q = none := (pop_refines r).1
    exact ⟨none, q, [], by simp [step, pe], r, ⟨by simp [NoEligibleEvent], rfl⟩,
      fun _ => rfl, by simp⟩
  | cons a rest =>
    obtain ⟨pe, after, popped, rep, floor⟩ := pop_refines r
    have valid := eligible_head r.valid stop horizon
    split at valid
    next yes =>
      exact ⟨some a, after, rest, by simp [step, pe, yes, popped], rep, valid,
        by simp, by simpa using floor⟩
    next no =>
      exact ⟨none, q, _, by simp [step, pe, no], r, valid, fun _ => rfl, by simp⟩

end FelProof
