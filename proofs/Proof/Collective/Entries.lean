import Proof.Collective.Acyclic

/-! What a stage waits for from the groups its group follows (`entries`): the key operations,
the completion of one collective at a rank, the walk over an `after` list with the zero-send
inheritance, and the entry of a root stage. -/

namespace CollectiveProof

open Aeneas Aeneas.Std Result Protocols RustEndpoints

abbrev SKey := scenario.compile.StageKey
abbrev PKeys := scenario.compile.PredecessorKeys

/-- The keys a predecessor list holds, in order. -/
def keysOf : PKeys → List SKey
  | .None => []
  | .One k => [k]
  | .Many v => v.val

/-! ## Key operations -/

theorem phase_disc_eq (p q : days_executor.image.CollectivePhase) :
    (UScalar.cast .U8 (read_discriminant p) = UScalar.cast .U8 (read_discriminant q)) ↔ p = q := by
  cases p <;> cases q <;> simp [read_discriminant, RustTime.image.CollectivePhase.read_discriminant]

theorem same_spec (a b : SKey) :
    ∃ r, scenario.compile.entries.same a b = ok r ∧ (r = true ↔ a = b) := by
  unfold scenario.compile.entries.same
  cases a with
  | Collective c d s =>
    cases b with
    | Collective c' d' s' =>
      obtain ⟨p, ch, r, st⟩ := s
      obtain ⟨p', ch', r', st'⟩ := s'
      simp only [lift, bind_ok]
      by_cases h1 : c = c'
      · by_cases h2 : d = d'
        · by_cases h3 : p = p'
          · subst h1 h2 h3
            simp only [ite_true]
            by_cases h4 : ch = ch'
            · by_cases h5 : r = r'
              · subst h4 h5; simp
              · simp [h5]
            · simp [h4]
          · have : ¬ UScalar.cast .U8 (read_discriminant p) = UScalar.cast .U8 (read_discriminant p') :=
              fun h => h3 ((phase_disc_eq p p').mp h)
            simp [h1, h2, this, h3]
        · simp [h1, h2]
      · simp [h1]
    | Compute _ _ => simp
  | Compute c r =>
    cases b with
    | Collective _ _ _ => simp
    | Compute c' r' =>
      by_cases h1 : c = c'
      · subst h1; by_cases h2 : r = r' <;> simp [h2]
      · simp [h1]

theorem listed_loop_spec (keys : alloc.vec.Vec SKey) (key : SKey) :
    ∀ (index : Usize), index.val ≤ keys.val.length →
      ∃ r, scenario.compile.entries.listed_loop keys key index = ok r ∧
        (r = true ↔ key ∈ keys.val.drop index.val) := by
  intro index hle
  rw [scenario.compile.entries.listed_loop.eq_def]
  by_cases hl : index < alloc.vec.Vec.len keys
  · simp only [hl, ite_true]
    have hl' : index.val < keys.val.length := by simpa using hl
    obtain ⟨x, hx, xv⟩ := success (alloc.vec.Vec.index_usize_spec keys index hl')
    obtain ⟨b, hb, bv⟩ := same_spec x key
    simp only [alloc.vec.Vec.index_slice_index, hx, bind_ok, hb]
    have drop : keys.val.drop index.val = x :: keys.val.drop (index.val + 1) := by
      rw [List.drop_eq_getElem_cons hl']; simp [xv]
    rw [drop]
    by_cases e : b = true
    · simp only [e, ite_true]
      exact ⟨true, rfl, by simp [bv.mp e]⟩
    · simp only [e, Bool.false_eq_true, ite_false]
      obtain ⟨i2, hi2, i2v⟩ := success (Usize.add_spec (x := index) (y := 1#usize) (by
        have := keys.property; scalar_tac))
      simp only [hi2, bind_ok]
      obtain ⟨r, hr, rv⟩ := listed_loop_spec keys key i2 (by simp at i2v; omega)
      refine ⟨r, hr, ?_⟩
      rw [rv]
      have ne : key ≠ x := fun h => e (bv.mpr h.symm)
      have : i2.val = index.val + 1 := by simp at i2v; omega
      simp [this, ne]
  · have : ¬ index.val < keys.val.length := by simpa using hl
    simp only [hl, ite_false]
    have e1 : keys.val.drop index.val = [] := List.drop_eq_nil_of_le (by omega)
    exact ⟨false, rfl, by simp [e1]⟩
termination_by index => keys.val.length - index.val
decreasing_by all_goals (simp_wf; scalar_tac)

theorem listed_spec (keys : PKeys) (key : SKey) :
    ∃ r, scenario.compile.entries.listed keys key = ok r ∧ (r = true ↔ key ∈ keysOf keys) := by
  unfold scenario.compile.entries.listed
  cases keys with
  | None => exact ⟨false, rfl, by simp [keysOf]⟩
  | One k =>
    obtain ⟨b, hb, bv⟩ := same_spec k key
    exact ⟨b, hb, by rw [bv]; simp [keysOf, eq_comm]⟩
  | Many v =>
    obtain ⟨r, hr, rv⟩ := listed_loop_spec v key 0#usize (by simp)
    exact ⟨r, hr, by simpa [keysOf] using rv⟩

theorem keys_push_spec (keys : PKeys) (key : SKey) (room : (keysOf keys).length + 1 < Usize.max) :
    ∃ k', scenario.compile.entries.push keys key = ok k' ∧ keysOf k' = keysOf keys ++ [key] := by
  unfold scenario.compile.entries.push
  cases keys with
  | None => exact ⟨_, rfl, rfl⟩
  | One k =>
    obtain ⟨m1, hm1, m1v⟩ := success (alloc.vec.Vec.push_spec
      (alloc.vec.Vec.with_capacity SKey 2#usize) k (by simp [alloc.vec.Vec.with_capacity]; scalar_tac))
    obtain ⟨m2, hm2, m2v⟩ := success (alloc.vec.Vec.push_spec m1 key (by
      rw [m1v]; simp [alloc.vec.Vec.with_capacity]; simp [keysOf] at room; scalar_tac))
    refine ⟨.Many m2, by simp [hm1, hm2], ?_⟩
    simp [keysOf, m2v, m1v, alloc.vec.Vec.with_capacity]
  | Many v =>
    obtain ⟨m1, hm1, m1v⟩ := success (alloc.vec.Vec.push_spec v key (by simp [keysOf] at room; omega))
    exact ⟨.Many m1, by simp [hm1], by simp [keysOf, m1v]⟩

theorem insert_spec (keys : PKeys) (key : SKey) (dedup : Bool)
    (room : (keysOf keys).length + 1 < Usize.max) :
    ∃ fresh k', scenario.compile.entries.insert keys key dedup = ok (fresh, k') ∧
      (fresh = true ↔ ¬ (dedup = true ∧ key ∈ keysOf keys)) ∧
      keysOf k' = if fresh then keysOf keys ++ [key] else keysOf keys := by
  unfold scenario.compile.entries.insert
  obtain ⟨k', hk', kv⟩ := keys_push_spec keys key room
  by_cases hd : dedup = true
  · obtain ⟨b, hb, bv⟩ := listed_spec keys key
    simp only [hd, ite_true, hb, bind_ok]
    by_cases hm : key ∈ keysOf keys
    · have : b = true := bv.mpr hm
      exact ⟨false, keys, by simp [this], by simp [hm], by simp⟩
    · have : b = false := by cases b <;> simp_all
      exact ⟨true, k', by simp [this, hk'], by simp [hm], by simp [kv]⟩
  · simp only [hd, Bool.false_eq_true, ite_false, hk', bind_ok]
    exact ⟨true, k', rfl, by simp [hd], by simp [kv]⟩

theorem add_spec (b m : U64) :
    (b.val + m.val ≤ U64.max → ∃ s : U64, scenario.compile.entries.add b m = ok (.Ok s) ∧
      s.val = b.val + m.val) ∧
    (U64.max < b.val + m.val → scenario.compile.entries.add b m = ok (.Err ())) := by
  unfold scenario.compile.entries.add
  have h := U64.checked_add_bv_spec b m
  simp only [lift, bind_ok]
  revert h
  cases U64.checked_add b m with
  | none => intro h; refine ⟨fun hle => ?_, fun _ => rfl⟩; simp at h; scalar_tac
  | some z => intro h; refine ⟨fun _ => ⟨z, rfl, h.2.1⟩, fun hgt => ?_⟩; simp at h; scalar_tac

end CollectiveProof
