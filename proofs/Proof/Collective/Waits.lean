import Proof.Collective.Follow

/-! The walk's model against the specification: the local and inbound keys it collects for a
dependent `g` at host `h` are exactly `Local P g h` and `Inbound P g h`, each once, with the
inbound bytes summed over them. -/

namespace CollectiveProof

open Aeneas Aeneas.Std Result Protocols RustEndpoints DependencySpec

theorem mem_insL_iff (d : Bool) (L : List DKey) (x k : DKey) : k ∈ insL d L x ↔ k ∈ L ∨ k = x := by
  constructor
  · exact mem_insL
  · rintro (h | rfl)
    · exact (insL_prefix d L _).subset h
    · unfold insL; split
      · next h => exact h.2
      · simp

/-- What the listed name `nm` contributes locally at `h`, unless `skip` names it. -/
def NameL (P : Plan) (skip direct : List String) (h : Nat) (nm : String) (k : DKey) : Prop :=
  nm ∉ skip ∧ ∃ q, find P nm = some q ∧ h ∈ q.hosts ∧ ContribL P direct q h k

theorem rankIn_iff {hosts : List Nat} {h : Nat} :
    (rankIn hosts h = none ↔ h ∉ hosts) ∧ ∀ r, rankIn hosts h = some r → h ∈ hosts ∧ r = hosts.idxOf h := by
  unfold rankIn
  constructor
  · split <;> simp_all
  · intro r e; split at e
    · next hm => cases e; exact ⟨hm, rfl⟩
    · cases e

theorem mem_stepC_local (P : Plan) (fuel : Nat) (direct : List String) (d : Bool) (q : Group)
    (C : CollectiveSpec.Collective) (r h : Nat) (st : St) (k : DKey)
    (IH : ∀ st' : St, k ∈ (mFollow P fuel direct direct true q h st').1 ↔
      k ∈ st'.1 ∨ ∃ q', ListedAt P q q' h ∧ q'.name ∉ direct ∧ ContribL P direct q' h k) :
    k ∈ (stepC P fuel direct d q C r h st).1 ↔ k ∈ st.1 ∨ k ∈ sentAt q.name C r ∨
      (silent C r ∧ ∃ q', ListedAt P q q' h ∧ q'.name ∉ direct ∧ ContribL P direct q' h k) := by
  unfold stepC
  split
  · next hs =>
    rw [IH]; simp only [mem_foldL]
    constructor
    · rintro ((h1 | h1) | h1)
      · exact Or.inl h1
      · exact Or.inr (Or.inl h1)
      · exact Or.inr (Or.inr ⟨hs, h1⟩)
    · rintro (h1 | h1 | ⟨-, h1⟩)
      · exact Or.inl (Or.inl h1)
      · exact Or.inl (Or.inr h1)
      · exact Or.inr h1
  · next hs =>
    simp only [mem_foldL]
    constructor
    · rintro (h1 | h1)
      · exact Or.inl h1
      · exact Or.inr (Or.inl h1)
    · rintro (h1 | h1 | ⟨h2, -⟩)
      · exact Or.inl h1
      · exact Or.inr h1
      · exact absurd h2 hs

/-- **Local keys of the model.** -/
theorem mem_mFollow_local (P : Plan) (depth : String → Nat) (hP : PlanOk P depth) :
    ∀ (fuel : Nat) (X : Group), X ∈ P → depth X.name < fuel →
    ∀ (skip direct : List String) (d : Bool) (h : Nat) (st : St) (k : DKey),
      k ∈ (mFollow P fuel skip direct d X h st).1 ↔
        k ∈ st.1 ∨ ∃ q, ListedAt P X q h ∧ q.name ∉ skip ∧ ContribL P direct q h k
  | 0, _, _, hd, _, _, _, _, _, _ => absurd hd (Nat.not_lt_zero _)
  | fuel + 1, X, hX, hd, skip, direct, d, h, st, k => by
    rw [mFollow_succ]
    have step : ∀ (nm : String), nm ∈ X.after → ∀ st : St,
        k ∈ (mStep P fuel skip direct d h st nm).1 ↔ k ∈ st.1 ∨ NameL P skip direct h nm k := by
      intro nm hnm st
      unfold mStep NameL
      by_cases hs : nm ∈ skip
      · rw [if_pos hs]; simp [hs]
      · rw [if_neg hs]
        cases hf : find P nm with
        | none => simp
        | some q =>
          obtain ⟨hqP, hqn⟩ := find_mem hf
          have hdq : depth q.name < fuel := by
            have := hP.down X hX nm hnm; rw [hqn]; omega
          simp only
          cases hr : rankIn q.hosts h with
          | none =>
            have hh := (rankIn_iff.1).mp hr
            simp only
            constructor
            · exact Or.inl
            · rintro (h1 | ⟨-, q', hq', hm, -⟩)
              · exact h1
              · cases hq'; exact absurd hm hh
          | some r =>
            obtain ⟨hm, rfl⟩ := (rankIn_iff.2) r hr
            simp only
            have one : (∃ q', some q = some q' ∧ h ∈ q'.hosts ∧ ContribL P direct q' h k) ↔
                ContribL P direct q h k := by
              constructor
              · rintro ⟨q', hq', -, hc⟩; cases hq'; exact hc
              · intro hc; exact ⟨q, rfl, hm, hc⟩
            rw [one]
            unfold ContribL
            cases hk : q.kind with
            | compute =>
              simp only [mem_insL_iff]
              constructor
              · rintro (h1 | rfl)
                · exact Or.inl h1
                · exact Or.inr ⟨hs, Or.inl ⟨trivial, rfl⟩⟩
              · rintro (h1 | ⟨-, ⟨-, rfl⟩ | ⟨C, hC, -⟩⟩)
                · exact Or.inl h1
                · exact Or.inr rfl
                · cases hC
            | collective C =>
              rw [mem_stepC_local P fuel direct d q C _ h st k (fun st' =>
                mem_mFollow_local P depth hP fuel q hqP hdq direct direct true h st' k)]
              simp only [hs, not_false_eq_true, true_and]
              have lsiff := localS_iff P direct q h k
              constructor
              · rintro (h1 | h1 | ⟨hsil, h1⟩)
                · exact Or.inl h1
                · exact Or.inr (Or.inr ⟨C, rfl, Or.inl h1⟩)
                · exact Or.inr (Or.inr ⟨C, rfl, Or.inr ⟨hsil, lsiff.mpr h1⟩⟩)
              · rintro (h1 | ⟨h2, -⟩ | ⟨C', hC', h1 | ⟨hsil, h1⟩⟩)
                · exact Or.inl h1
                · cases h2
                · cases hC'; exact Or.inr (Or.inl h1)
                · cases hC'; exact Or.inr (Or.inr ⟨hsil, lsiff.mp h1⟩)
    have fold : ∀ (names : List String), (∀ nm ∈ names, nm ∈ X.after) → ∀ st : St,
        k ∈ (names.foldl (mStep P fuel skip direct d h) st).1 ↔
          k ∈ st.1 ∨ ∃ nm ∈ names, NameL P skip direct h nm k := by
      intro names hsub
      induction names with
      | nil => intro st; simp
      | cons nm rest ih =>
        intro st
        simp only [List.foldl_cons]
        rw [ih (fun x hx => hsub x (List.mem_cons_of_mem _ hx)), step nm (hsub nm List.mem_cons_self)]
        simp only [List.mem_cons, exists_eq_or_imp]
        tauto
    rw [fold X.after (fun _ h => h) st]
    unfold NameL ListedAt
    constructor
    · rintro (h1 | ⟨nm, hnm, hs, q, hq, hm, hc⟩)
      · exact Or.inl h1
      · obtain ⟨-, hqn⟩ := find_mem hq
        exact Or.inr ⟨q, ⟨by rw [hqn]; exact hnm, by rw [hqn]; exact hq, hm⟩, by rw [hqn]; exact hs, hc⟩
    · rintro (h1 | ⟨q, ⟨hnm, hq, hm⟩, hs, hc⟩)
      · exact Or.inl h1
      · exact Or.inr ⟨q.name, hnm, hs, q, hq, hm, hc⟩

end CollectiveProof
