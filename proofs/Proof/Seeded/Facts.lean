import Proof.Seeded.Rows

/-! Distribution-free facts of the specification: draws without replacement are distinct
within a token, and each source routes `tokens x topk` copies. -/

namespace SeededProof

open SeededSpec

theorem pick_fresh {ws ch : List Nat} {u e : Nat} (h : pick ws ch u = some e) :
    e ∉ ch ∧ e < ws.length := by
  unfold pick at h
  have hp := List.find?_some h
  have hm := List.mem_of_find?_eq_some h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hp
  exact ⟨hp.1.1, List.mem_range.mp hm⟩

/-- A token's experts are distinct and in range. -/
theorem tokenDraws_nodup (ws : List Nat) (seed first : Nat) :
    ∀ k ch r, ch.Nodup → tokenDraws ws seed first k ch = some r → r.Nodup := by
  intro k
  induction k with
  | zero => intro ch r hn h; simp [tokenDraws] at h; subst h; exact hn
  | succ k ih =>
    intro ch r hn h
    rw [tokenDraws_succ] at h
    cases hp : pick ws ch (draw seed (first + ch.length + 1) (remaining ws ch)) with
    | none => rw [hp] at h; simp at h
    | some e =>
      rw [hp, Option.bind_some] at h
      apply ih _ _ _ h
      exact List.nodup_append.mpr ⟨hn, List.nodup_singleton _, by
        intro a ha b hb
        rw [List.mem_singleton] at hb
        subst hb
        exact fun h' => (pick_fresh hp).1 (h' ▸ ha)⟩

/-- Each source routes `tokens x topk` copies. -/
theorem copies_length (p : Params) (ws : List Nat) (s : Nat) {flat : List Nat}
    (h : copies p ws s = some flat) : flat.length = p.tokens * p.topk := by
  unfold copies at h
  cases hm : (List.range p.tokens).mapM
      (fun t => tokenDraws ws (sourceSeed p s) (t * p.topk) p.topk []) with
  | none => rw [hm] at h; simp at h
  | some draws =>
    rw [hm] at h
    simp only [Option.map_some, Option.some.injEq] at h
    subst h
    have hlen := mapM_length _ _ _ hm
    have each : ∀ l ∈ draws, l.length = p.topk := by
      intro l hl
      obtain ⟨t, -, ht⟩ := mapM_some _ _ _ hm l hl
      simpa using tokenDraws_len ws _ _ _ _ _ ht
    rw [List.length_flatten, List.sum_eq_length_nsmul _ p.topk (by
      intro x hx
      obtain ⟨l, hl, rfl⟩ := List.mem_map.mp hx
      exact each l hl)]
    simp [hlen, Nat.mul_comm]

end SeededProof
