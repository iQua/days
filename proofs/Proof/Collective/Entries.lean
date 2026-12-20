import Proof.Collective.Acyclic
import Proof.Collective.Lowering
import Proof.Collective.WaitsModel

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

/-! ## Spec keys as Rust keys -/

open DependencySpec

abbrev DKey := DependencySpec.Key

/-- A natural as a `u32` word (exact below `2^32`). -/
def u32 (n : Nat) : U32 := ⟨BitVec.ofNat _ n⟩

theorem u32_val (n : Nat) (h : n < 2 ^ 32) : (u32 n).val = n := by
  show (BitVec.ofNat UScalarTy.U32.numBits n).toNat = n
  simp only [BitVec.toNat_ofNat]
  exact Nat.mod_eq_of_lt (by simpa using h)

theorem u32_of_val (x : U32) : u32 x.val = x := by
  apply UScalar.eq_of_val_eq
  rw [u32_val _ (by have := x.hBounds; simpa using this)]

/-- The Rust key of a spec key, given each group name's ordinal in its table. -/
def toR (ordOf : String → U64) : DKey → SKey
  | .compute nm r => .Compute (ordOf nm) (u32 r)
  | .stage nm pos => .Collective (ordOf nm) 0#u64
      ⟨phaseOf pos.phase, u32 pos.channel, u32 pos.rank, u32 pos.step⟩

/-- A spec key's components fit their Rust words. -/
def Fits : DKey → Prop
  | .compute _ r => r < 2 ^ 32
  | .stage _ pos => pos.channel < 2 ^ 32 ∧ pos.rank < 2 ^ 32 ∧ pos.step < 2 ^ 32

/-- The group a key names. -/
def keyGroup : DKey → String
  | .compute nm _ => nm
  | .stage nm _ => nm

theorem phaseOf_inj (p q : CollectiveSpec.Phase) (h : phaseOf p = phaseOf q) : p = q := by
  cases p <;> cases q <;> first | rfl | (simp [phaseOf] at h)

/-- Two fitting keys of groups `ordOf` tells apart have the same Rust key only if equal. -/
theorem toR_inj (ordOf : String → U64) (k1 k2 : DKey) (f1 : Fits k1) (f2 : Fits k2)
    (hname : ordOf (keyGroup k1) = ordOf (keyGroup k2) → keyGroup k1 = keyGroup k2)
    (h : toR ordOf k1 = toR ordOf k2) : k1 = k2 := by
  cases k1 with
  | compute a r1 =>
    cases k2 with
    | compute b r2 =>
      simp only [toR, scenario.compile.StageKey.Compute.injEq] at h
      have ha : a = b := hname h.1
      have hr : r1 = r2 := by
        have := congrArg UScalar.val h.2
        rwa [u32_val _ f1, u32_val _ f2] at this
      rw [ha, hr]
    | stage _ _ => simp [toR] at h
  | stage a p1 =>
    cases k2 with
    | compute _ _ => simp [toR] at h
    | stage b p2 =>
      simp only [toR, scenario.compile.StageKey.Collective.injEq] at h
      obtain ⟨ho, -, hp⟩ := h
      have ha : a = b := hname ho
      simp only [scenario.compile.CollectiveStagePosition.mk.injEq] at hp
      obtain ⟨hph, hc, hr, hs⟩ := hp
      obtain ⟨c1, r1, s1⟩ := f1
      obtain ⟨c2, r2, s2⟩ := f2
      have e1 := congrArg UScalar.val hc
      have e2 := congrArg UScalar.val hr
      have e3 := congrArg UScalar.val hs
      rw [u32_val _ c1, u32_val _ c2] at e1
      rw [u32_val _ r1, u32_val _ r2] at e2
      rw [u32_val _ s1, u32_val _ s2] at e3
      have := phaseOf_inj _ _ hph
      rw [ha]; cases p1; cases p2; simp_all

/-! ## Insertion folds -/

open Classical in
/-- Insert `k` into `L`; under `d` only when absent. -/
noncomputable def insL (d : Bool) (L : List DKey) (k : DKey) : List DKey :=
  if d = true ∧ k ∈ L then L else L ++ [k]

/-- Insert the keys of `K` in order. -/
noncomputable def foldL (d : Bool) : List DKey → List DKey → List DKey
  | L, [] => L
  | L, k :: K => foldL d (insL d L k) K

open Classical in
/-- Insert a key with its bytes; under `d` only when the key is absent. -/
noncomputable def insI (d : Bool) (I : List (DKey × Nat)) (m : DKey × Nat) : List (DKey × Nat) :=
  if d = true ∧ m.1 ∈ I.map Prod.fst then I else I ++ [m]

noncomputable def foldI (d : Bool) : List (DKey × Nat) → List (DKey × Nat) → List (DKey × Nat)
  | I, [] => I
  | I, m :: K => foldI d (insI d I m) K

theorem mem_foldL (d : Bool) : ∀ (K L : List DKey) (k : DKey), k ∈ foldL d L K ↔ k ∈ L ∨ k ∈ K
  | [], L, k => by simp [foldL]
  | x :: K, L, k => by
    rw [foldL, mem_foldL d K]
    unfold insL
    split
    · next h => simp only [List.mem_cons]; constructor
                · rintro (h1 | h1) <;> simp_all
                · rintro (h1 | rfl | h1) <;> simp_all
    · simp only [List.mem_append, List.mem_singleton, List.mem_cons]; tauto

theorem nodup_foldL (d : Bool) : ∀ (K L : List DKey), L.Nodup → K.Nodup →
    (d = true ∨ ∀ k ∈ K, k ∉ L) → (foldL d L K).Nodup
  | [], L, hL, _, _ => by simpa [foldL] using hL
  | x :: K, L, hL, hK, hd => by
    rw [foldL]
    have hK' := List.nodup_cons.mp hK
    apply nodup_foldL d K _ _ hK'.2
    · rcases hd with hd | hd
      · exact Or.inl hd
      · right; intro k hk hin
        unfold insL at hin
        split at hin
        · exact hd k (List.mem_cons_of_mem _ hk) hin
        · rcases List.mem_append.mp hin with h | h
          · exact hd k (List.mem_cons_of_mem _ hk) h
          · simp at h; subst h; exact hK'.1 hk
    · unfold insL
      split
      · exact hL
      · next h =>
        apply List.nodup_append.mpr
        refine ⟨hL, List.nodup_singleton _, ?_⟩
        intro a ha b hb; simp at hb; subst hb
        intro e; subst e
        rcases hd with hd | hd
        · exact h ⟨hd, ha⟩
        · exact hd a (List.mem_cons_self) ha

theorem insI_keys (d : Bool) (I : List (DKey × Nat)) (m : DKey × Nat) :
    (insI d I m).map Prod.fst = insL d (I.map Prod.fst) m.1 := by
  unfold insI insL
  by_cases h : d = true ∧ m.1 ∈ I.map Prod.fst
  · rw [if_pos h, if_pos h]
  · rw [if_neg h, if_neg h]; simp

theorem foldI_keys (d : Bool) : ∀ (K I : List (DKey × Nat)),
    (foldI d I K).map Prod.fst = foldL d (I.map Prod.fst) (K.map Prod.fst)
  | [], I => by simp [foldI, foldL]
  | m :: K, I => by
    rw [foldI, foldI_keys d K, List.map_cons, foldL, insI_keys]

theorem mem_foldI (d : Bool) : ∀ (K I : List (DKey × Nat)) (m : DKey × Nat), m ∈ foldI d I K →
    m ∈ I ∨ m ∈ K
  | [], I, m, h => by simp [foldI] at h; exact Or.inl h
  | x :: K, I, m, h => by
    rw [foldI] at h
    rcases mem_foldI d K _ m h with h | h
    · unfold insI at h
      split at h
      · exact Or.inl h
      · rcases List.mem_append.mp h with h | h
        · exact Or.inl h
        · simp at h; subst h; exact Or.inr List.mem_cons_self
    · exact Or.inr (List.mem_cons_of_mem _ h)

theorem foldI_sum_le (d : Bool) : ∀ (K I : List (DKey × Nat)),
    (I.map Prod.snd).sum ≤ ((foldI d I K).map Prod.snd).sum
  | [], I => by simp [foldI]
  | m :: K, I => by
    rw [foldI]
    refine le_trans ?_ (foldI_sum_le d K _)
    unfold insI; split <;> simp

theorem foldL_length (d : Bool) : ∀ (K L : List DKey), (foldL d L K).length ≤ L.length + K.length
  | [], L => by simp [foldL]
  | k :: K, L => by
    rw [foldL]
    have := foldL_length d K (insL d L k)
    have : (insL d L k).length ≤ L.length + 1 := by unfold insL; split <;> simp
    simp; omega

/-! ## Inserting Rust keys -/

/-- `toR` tells apart the keys satisfying `V`. -/
def Inj (ordOf : String → U64) (V : DKey → Prop) : Prop :=
  ∀ k1 k2, V k1 → V k2 → toR ordOf k1 = toR ordOf k2 → k1 = k2

theorem mem_map_toR {ordOf : String → U64} {V : DKey → Prop} (hinj : Inj ordOf V) {L : List DKey}
    (hL : ∀ k ∈ L, V k) {k : DKey} (hk : V k) : toR ordOf k ∈ L.map (toR ordOf) ↔ k ∈ L := by
  constructor
  · intro h
    obtain ⟨k', hk', e⟩ := List.mem_map.mp h
    rw [hinj k' k (hL k' hk') hk e] at hk'; exact hk'
  · exact List.mem_map_of_mem

theorem insert_toR {ordOf : String → U64} {V : DKey → Prop} (hinj : Inj ordOf V)
    (pk : PKeys) (L : List DKey) (hpk : keysOf pk = L.map (toR ordOf)) (hL : ∀ k ∈ L, V k)
    (k : DKey) (hk : V k) (d : Bool) (room : L.length + 1 < Usize.max) :
    ∃ fresh pk', scenario.compile.entries.insert pk (toR ordOf k) d = ok (fresh, pk') ∧
      (fresh = true ↔ ¬ (d = true ∧ k ∈ L)) ∧ keysOf pk' = (insL d L k).map (toR ordOf) := by
  obtain ⟨fresh, pk', hi, hf, hv⟩ := insert_spec pk (toR ordOf k) d (by rw [hpk]; simpa using room)
  rw [hpk, mem_map_toR hinj hL hk] at hf
  refine ⟨fresh, pk', hi, hf, ?_⟩
  rw [hv, hpk]
  unfold insL
  by_cases h : d = true ∧ k ∈ L
  · have : fresh = false := by cases fresh <;> simp_all
    simp [this, h]
  · have : fresh = true := hf.mpr h
    simp [this, h]

theorem final_key_eq (ordOf : String → U64) (nm : String) (ordinal : U64) (ho : ordOf nm = ordinal)
    (ph : CollectiveSpec.Phase) (c r s : U32) :
    scenario.compile.entries.final_key ordinal (phaseOf ph) c r s =
      ok (toR ordOf (.stage nm ⟨ph, c.val, r.val, s.val⟩)) := by
  simp [scenario.compile.entries.final_key, toR, ho, u32_of_val]

/-- The key a walked all-to-all pair names. -/
def pairKey (nm : String) (x : U32 × U32 × U32 × U64) : DKey :=
  .stage nm ⟨.allToAll, 0, x.1.val, x.2.1.val⟩

theorem sends_run {ordOf : String → U64} {V : DKey → Prop} (hinj : Inj ordOf V) (nm : String)
    (ordinal : U64) (ho : ordOf nm = ordinal) (dedup : Bool) :
    ∀ (xs : List (U32 × U32 × U32 × U64)) (L : List DKey) (pk : PKeys),
      keysOf pk = L.map (toR ordOf) → (∀ k ∈ L, V k) → (∀ x ∈ xs, V (pairKey nm x)) →
      L.length + xs.length < Usize.max →
      ∃ pk', AllToAllProof.run
          scenario.compile.entries.Sends.Insts.DaysScenarioCompileAll_to_allStagesOverflow
          { ordinal, dedup, keys := pk } xs = ok (.Ok (), { ordinal, dedup, keys := pk' }) ∧
        keysOf pk' = (foldL dedup L (xs.map (pairKey nm))).map (toR ordOf)
  | [], L, pk, hpk, _, _, _ => ⟨pk, rfl, by simp [foldL, hpk]⟩
  | x :: xs, L, pk, hpk, hL, hx, room => by
    obtain ⟨a, b, c, m⟩ := x
    have hk : V (pairKey nm (a, b, c, m)) := hx _ List.mem_cons_self
    obtain ⟨fresh, pk1, hi, -, hv⟩ := insert_toR hinj pk L hpk hL _ hk dedup (by simp at room; omega)
    have hL1 : ∀ k ∈ insL dedup L (pairKey nm (a, b, c, m)), V k := by
      intro k hk'; unfold insL at hk'; split at hk'
      · exact hL k hk'
      · rcases List.mem_append.mp hk' with h | h
        · exact hL k h
        · simp at h; subst h; exact hk
    have len1 : (insL dedup L (pairKey nm (a, b, c, m))).length ≤ L.length + 1 := by
      unfold insL; split <;> simp
    obtain ⟨pk', hr, hv'⟩ := sends_run hinj nm ordinal ho dedup xs _ pk1 hv hL1
      (fun y hy => hx y (List.mem_cons_of_mem _ hy)) (by simp at room; omega)
    refine ⟨pk', ?_, by rw [hv']; simp [foldL]⟩
    simp only [AllToAllProof.run,
      scenario.compile.entries.Sends.Insts.DaysScenarioCompileAll_to_allStagesOverflow,
      scenario.compile.entries.Sends.Insts.DaysScenarioCompileAll_to_allStagesOverflow.send]
    have fk := final_key_eq ordOf nm ordinal ho .allToAll 0#u32 a b
    have e : toR ordOf (.stage nm ⟨.allToAll, (0#u32 : U32).val, a.val, b.val⟩) =
        toR ordOf (pairKey nm (a, b, c, m)) := by simp [pairKey]
    rw [e] at fk
    simp only [phaseOf] at fk
    rw [fk]
    simp only [bind_ok]
    rw [hi]
    simp [hr]

/-- The key and bytes of a walked all-to-all pair. -/
def pairMsg (nm : String) (x : U32 × U32 × U32 × U64) : DKey × Nat := (pairKey nm x, x.2.2.2.val)

theorem insI_fresh (d : Bool) (I : List (DKey × Nat)) (m : DKey × Nat) (h : ¬ (d = true ∧ m.1 ∈ I.map Prod.fst)) :
    insI d I m = I ++ [m] := by unfold insI; rw [if_neg h]

theorem insI_stale (d : Bool) (I : List (DKey × Nat)) (m : DKey × Nat) (h : d = true ∧ m.1 ∈ I.map Prod.fst) :
    insI d I m = I := by unfold insI; rw [if_pos h]

/-- The bytes a fold of inbound messages sums to. -/
def isum (I : List (DKey × Nat)) : Nat := (I.map Prod.snd).sum

theorem u64_le (x : U64) : x.val ≤ U64.max := by scalar_tac

theorem receipts_run {ordOf : String → U64} {V : DKey → Prop} (hinj : Inj ordOf V) (nm : String)
    (ordinal : U64) (ho : ordOf nm = ordinal) (dedup : Bool) :
    ∀ (xs : List (U32 × U32 × U32 × U64)) (I : List (DKey × Nat)) (pk : PKeys) (bytes : U64),
      keysOf pk = (I.map Prod.fst).map (toR ordOf) → (∀ k ∈ I.map Prod.fst, V k) →
      (∀ x ∈ xs, V (pairKey nm x)) → bytes.val = isum I → I.length + xs.length < Usize.max →
      ∃ res, AllToAllProof.run
          scenario.compile.entries.Receipts.Insts.DaysScenarioCompileAll_to_allStagesOverflow
          { ordinal, dedup, keys := pk, bytes } xs = ok res ∧
        (isum (foldI dedup I (xs.map (pairMsg nm))) ≤ U64.max →
          ∃ pk' b', res = (.Ok (), { ordinal, dedup, keys := pk', bytes := b' }) ∧
            keysOf pk' = ((foldI dedup I (xs.map (pairMsg nm))).map Prod.fst).map (toR ordOf) ∧
            b'.val = isum (foldI dedup I (xs.map (pairMsg nm)))) ∧
        (U64.max < isum (foldI dedup I (xs.map (pairMsg nm))) → res.1 = .Err ())
  | [], I, pk, bytes, hpk, _, _, hb, _ => by
    refine ⟨_, rfl, fun _ => ⟨pk, bytes, rfl, by simp [foldI, hpk], by simp [foldI, hb]⟩, ?_⟩
    intro h; exfalso; simp only [foldI, List.map_nil] at h; rw [← hb] at h
    have := u64_le bytes; omega
  | x :: xs, I, pk, bytes, hpk, hI, hx, hb, room => by
    obtain ⟨a, b, c, m⟩ := x
    have hk : V (pairKey nm (a, b, c, m)) := hx _ List.mem_cons_self
    obtain ⟨fresh, pk1, hi, hf, hv⟩ := insert_toR hinj pk (I.map Prod.fst) hpk hI _ hk dedup
      (by simp only [List.length_map]; simp only [List.length_cons] at room; omega)
    have fk := final_key_eq ordOf nm ordinal ho .allToAll 0#u32 a b
    have e : toR ordOf (.stage nm ⟨.allToAll, (0#u32 : U32).val, a.val, b.val⟩) =
        toR ordOf (pairKey nm (a, b, c, m)) := by simp [pairKey]
    rw [e] at fk
    simp only [phaseOf] at fk
    simp only [AllToAllProof.run,
      scenario.compile.entries.Receipts.Insts.DaysScenarioCompileAll_to_allStagesOverflow,
      scenario.compile.entries.Receipts.Insts.DaysScenarioCompileAll_to_allStagesOverflow.send,
      fk, bind_ok, hi]
    have hrest : ∀ y ∈ xs, V (pairKey nm y) := fun y hy => hx y (List.mem_cons_of_mem _ hy)
    have fold_cons : foldI dedup I ((a, b, c, m) :: xs |>.map (pairMsg nm)) =
        foldI dedup (insI dedup I (pairMsg nm (a, b, c, m))) (xs.map (pairMsg nm)) := by
      simp [foldI]
    rw [fold_cons]
    by_cases hfr : fresh = true
    · have nd : ¬ (dedup = true ∧ (pairMsg nm (a, b, c, m)).1 ∈ I.map Prod.fst) := hf.mp hfr
      rw [insI_fresh _ _ _ nd]
      have I1 : ∀ k ∈ (I ++ [pairMsg nm (a, b, c, m)]).map Prod.fst, V k := by
        intro k hk'; simp at hk'; rcases hk' with ⟨b', h⟩ | h
        · exact hI k (List.mem_map.mpr ⟨_, h, rfl⟩)
        · rw [h]; exact hk
      have keys1 : keysOf pk1 = ((I ++ [pairMsg nm (a, b, c, m)]).map Prod.fst).map (toR ordOf) := by
        have nd' : ¬ (dedup = true ∧ pairKey nm (a, b, c, m) ∈ I.map Prod.fst) := by
          simpa [pairMsg] using nd
        rw [hv]; unfold insL; rw [if_neg nd']; simp [pairMsg]
      have mono := foldI_sum_le dedup (xs.map (pairMsg nm)) (I ++ [pairMsg nm (a, b, c, m)])
      obtain ⟨hle, hgt⟩ := add_spec bytes m
      by_cases fits : bytes.val + m.val ≤ U64.max
      · obtain ⟨s1, hs1, s1v⟩ := hle fits
        simp only [hfr, ite_true, hs1, core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
        obtain ⟨res, hres, hok, herr⟩ := receipts_run hinj nm ordinal ho dedup xs _ pk1 s1 keys1 I1
          hrest (by rw [s1v, hb]; simp [isum, pairMsg]) (by simp at room ⊢; omega)
        exact ⟨res, by simp [hres], hok, herr⟩
      · have hs := hgt (by omega)
        simp only [hfr, ite_true, hs, core.result.Result.Insts.CoreOpsTry.branch, bind_ok,
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
          core.convert.FromSame, core.convert.FromSame.from]
        refine ⟨(.Err (), { ordinal, dedup, keys := pk1, bytes }), by simp, fun h => ?_,
          fun _ => rfl⟩
        exfalso
        have : isum (I ++ [pairMsg nm (a, b, c, m)]) = bytes.val + m.val := by
          simp [isum, pairMsg, hb]
        unfold isum at mono this h; omega
    · have st : dedup = true ∧ (pairMsg nm (a, b, c, m)).1 ∈ I.map Prod.fst := by
        by_contra nd; exact hfr (hf.mpr nd)
      rw [insI_stale _ _ _ st]
      have keys1 : keysOf pk1 = (I.map Prod.fst).map (toR ordOf) := by
        have st' : dedup = true ∧ pairKey nm (a, b, c, m) ∈ I.map Prod.fst := by
          simpa [pairMsg] using st
        rw [hv]; unfold insL; rw [if_pos st']
      have hfr' : fresh = false := by cases fresh <;> simp_all
      simp only [hfr', Bool.false_eq_true, ite_false]
      obtain ⟨res, hres, hok, herr⟩ := receipts_run hinj nm ordinal ho dedup xs I pk1 bytes keys1 hI
        hrest hb (by simp at room; omega)
      exact ⟨res, by simp [hres], hok, herr⟩

/-! ## A ring's completion -/

open CollectiveSpec in
/-- The final steps a ring's rank sends on channels `j …`. -/
def ringSent (nm : String) (C : Collective) (r j : Nat) : List DKey :=
  (List.range' j (C.c - j)).map fun k => .stage nm ⟨lastPhase C, k, r, C.n - 1⟩

open CollectiveSpec in
/-- The final steps delivered to a ring's rank on channels `j …`, with their bytes. -/
def ringRecv (nm : String) (C : Collective) (r j : Nat) : List (DKey × Nat) :=
  (List.range' j (C.c - j)).map fun k =>
    let before := prev (C.rings.getD k []) C.n r
    (.stage nm ⟨lastPhase C, k, before, C.n - 1⟩,
      (ringStage C (C.algorithm.phases.length - 1) k before (C.n - 1)).bytes)

theorem ringSent_cons (nm : String) (C : CollectiveSpec.Collective) (r j : Nat) (h : j < C.c) :
    ringSent nm C r j = .stage nm ⟨lastPhase C, j, r, C.n - 1⟩ :: ringSent nm C r (j + 1) := by
  unfold ringSent
  rw [show C.c - j = (C.c - (j + 1)) + 1 by omega, List.range'_succ]; rfl

theorem ringRecv_cons (nm : String) (C : CollectiveSpec.Collective) (r j : Nat) (h : j < C.c) :
    ringRecv nm C r j = (.stage nm ⟨lastPhase C, j, CollectiveSpec.prev (C.rings.getD j []) C.n r,
      C.n - 1⟩,
      (CollectiveSpec.ringStage C (C.algorithm.phases.length - 1) j
        (CollectiveSpec.prev (C.rings.getD j []) C.n r) (C.n - 1)).bytes)
      :: ringRecv nm C r (j + 1) := by
  unfold ringRecv
  rw [show C.c - j = (C.c - (j + 1)) + 1 by omega, List.range'_succ]; rfl

theorem ringSent_end (nm : String) (C : CollectiveSpec.Collective) (r j : Nat) (h : C.c ≤ j) :
    ringSent nm C r j = [] := by unfold ringSent; rw [show C.c - j = 0 by omega]; rfl

theorem ringRecv_end (nm : String) (C : CollectiveSpec.Collective) (r j : Nat) (h : C.c ≤ j) :
    ringRecv nm C r j = [] := by unfold ringRecv; rw [show C.c - j = 0 by omega]; rfl

theorem cast64 (x : U32) : (UScalar.cast .U64 x).val = x.val := by
  rw [UScalar.cast_val_mod_pow_of_inBounds_eq]; scalar_tac

theorem lastPhase_mem (a : CollectiveSpec.Algorithm) (h : a.phases ≠ []) (C : CollectiveSpec.Collective)
    (hC : C.algorithm = a) : lastPhase C ∈ a.phases := by
  unfold lastPhase; rw [hC]
  cases a <;> simp [CollectiveSpec.Algorithm.phases] at h ⊢

theorem room_succ (a c j j1 M : Nat) (h : a + (c - j) < M) (hj1 : j1 = j + 1) (hj : j < c) :
    a + 1 + (c - j1) < M := by omega

theorem room_same (a c j j1 M : Nat) (h : a + (c - j) < M) (hj1 : j1 = j + 1) (hj : j < c) :
    a + (c - j1) < M := by omega

theorem dec_step (c j j1 : Nat) (hj : j < c) (h : j1 = j + 1) : c - j1 < c - j := by omega

theorem sum_over (s rest x y M : Nat) (h1 : s ≤ rest) (h2 : s = x + y) (h3 : M < x + y) :
    M < rest := by omega

theorem ring_loop_spec {ordOf : String → U64} {V : DKey → Prop} (hinj : Inj ordOf V) (nm : String)
    (ordinal : U64) (ho : ordOf nm = ordinal) (semantic : Key) (layout : Layout) (S : U64)
    (ps : List Nat) (C : CollectiveSpec.Collective) (hC : C = specOf semantic S.val ps)
    (hS : semantic.traffic.termination = .Bytes S)
    (hA : Agrees layout C) (hsmall : semantic.flow_count.val ≤ 2 ^ 31)
    (hring : (algOf semantic.algorithm).phases ≠ []) (hn2 : 2 ≤ semantic.flow_count.val)
    (hmsg : 0 < CollectiveSpec.message C)
    (hnarrow : C.c ≤ 2 ^ 31)
    (n : U32) (hn : n.val = semantic.flow_count.val) (step : U32) (hstep : step.val = n.val - 1)
    (rank : U32) (hr : rank.val < n.val) (dedup : Bool)
    (hV : ∀ k < C.c,
      V (.stage nm ⟨lastPhase C, k, rank.val, n.val - 1⟩) ∧
      V (.stage nm ⟨lastPhase C, k,
        CollectiveSpec.prev (C.rings.getD k []) n.val rank.val, n.val - 1⟩))
    (j : Usize) (L : List DKey) (I : List (DKey × Nat)) (pkL pkI : PKeys) (bytes : U64)
    (hj : j.val ≤ C.c)
    (hL : keysOf pkL = L.map (toR ordOf)) (hI : keysOf pkI = (I.map Prod.fst).map (toR ordOf))
    (hb : bytes.val = isum I) (hLV : ∀ k ∈ L, V k) (hIV : ∀ k ∈ I.map Prod.fst, V k)
    (roomL : L.length + (C.c - j.val) < Usize.max)
    (roomI : I.length + (C.c - j.val) < Usize.max) :
      ∃ res, scenario.compile.entries.ring_completion_loop ordinal rank dedup semantic.issue_order
          semantic.algorithm semantic.flow_count semantic.sources semantic.sinks semantic.priority
          semantic.traffic semantic.name semantic.after semantic.shape semantic.chunk layout n
          (phaseOf (lastPhase C)) step pkL pkI bytes j = ok res ∧
        (isum (foldI dedup I (ringRecv nm C rank.val j.val)) ≤ U64.max →
          ∃ pkL' pkI' b', res = .Ok (pkL', pkI', b') ∧
            keysOf pkL' = (foldL dedup L (ringSent nm C rank.val j.val)).map
              (toR ordOf) ∧
            keysOf pkI' = ((foldI dedup I (ringRecv nm C rank.val j.val)).map
              Prod.fst).map (toR ordOf) ∧
            b'.val = isum (foldI dedup I (ringRecv nm C rank.val j.val))) ∧
        (U64.max < isum (foldI dedup I (ringRecv nm C rank.val j.val)) →
          res = .Err ()) := by
  have hCn : C.n = semantic.flow_count.val := by rw [hC]; rfl
  have hCa : C.algorithm = algOf semantic.algorithm := by rw [hC]; rfl
  rw [scenario.compile.entries.ring_completion_loop.eq_def]
  obtain ⟨c, hc, cv⟩ := hA.channels
  simp only [hc, bind_ok]
  by_cases hjc : j < c
  · simp only [hjc, ite_true]
    have hj' : j.val < C.c := by rw [← cv]; simpa using hjc
    have nle : n.val ≤ 2 ^ 31 := by rw [hn]; exact hsmall
    have hcn : C.n = n.val := by rw [hn, hCn]
    have r1 := hA.rings j hj'
    have o1 := hA.orders _ hj'
    rw [hcn] at r1 o1
    obtain ⟨q, hq, qv⟩ := previous_spec r1 o1 nle hr
    rw [← hcn] at qv
    simp only [hq, bind_ok, lift]
    have castj : (UScalar.cast .U32 j).val = j.val := by
      rw [UScalar.cast_val_mod_pow_of_inBounds_eq]; simp; omega
    have stepv : step.val = C.n - 1 := by rw [hstep, hcn]
    have hrv : rank.val < C.n := by rw [hcn]; exact hr
    -- The two keys of channel `j`.
    have fk1 := final_key_eq ordOf nm ordinal ho (lastPhase C) (UScalar.cast .U32 j) rank step
    rw [castj, stepv] at fk1
    have fk2 := final_key_eq ordOf nm ordinal ho (lastPhase C) (UScalar.cast .U32 j) q step
    rw [castj, stepv, qv] at fk2
    rw [fk1, fk2]
    simp only [bind_ok]
    obtain ⟨v1, v2⟩ := hV j.val hj'
    rw [← hcn] at v1 v2
    obtain ⟨f1, pkL1, hi1, -, hv1⟩ := insert_toR hinj pkL L hL hLV _ v1 dedup (by omega)
    obtain ⟨f2, pkI1, hi2, hf2, hv2⟩ := insert_toR hinj pkI (I.map Prod.fst) hI hIV _ v2 dedup
      (by simp; omega)
    simp only [hi1, bind_ok, hi2, uncurry_apply_pair]
    have sent_cons := ringSent_cons nm C rank.val j.val hj'
    have recv_cons := ringRecv_cons nm C rank.val j.val hj'
    rw [sent_cons, recv_cons]
    simp only [foldL, foldI]
    obtain ⟨j1, hj1, j1v⟩ := success (Usize.add_spec (x := j) (y := 1#usize) (by
      have := usize_le c; scalar_tac))
    have j1v' : j1.val = j.val + 1 := by simp at j1v; omega
    have L1V : ∀ k ∈ insL dedup L (.stage nm ⟨lastPhase C, j.val, rank.val, C.n - 1⟩), V k := by
      intro k hk; unfold insL at hk; split at hk
      · exact hLV k hk
      · rcases List.mem_append.mp hk with h | h
        · exact hLV k h
        · simp at h; subst h; exact v1
    have L1len : (insL dedup L (.stage nm ⟨lastPhase C, j.val, rank.val, C.n - 1⟩)).length ≤
        L.length + 1 := by unfold insL; split <;> simp
    set m2 : DKey × Nat := (.stage nm ⟨lastPhase C, j.val,
      CollectiveSpec.prev (C.rings.getD j.val []) C.n rank.val, C.n - 1⟩,
      (CollectiveSpec.ringStage C (C.algorithm.phases.length - 1) j.val
        (CollectiveSpec.prev (C.rings.getD j.val []) C.n rank.val) (C.n - 1)).bytes) with hm2
    have rest_sum := foldI_sum_le dedup (ringRecv nm C rank.val (j.val + 1)) (insI dedup I m2)
    by_cases hf : f2 = true
    · have nd : ¬ (dedup = true ∧ m2.1 ∈ I.map Prod.fst) := hf2.mp hf
      rw [insI_fresh _ _ _ nd]
      simp only [hf, ite_true]
      -- The inbound message's bytes.
      have hph : lastPhase C ∈ (algOf semantic.algorithm).phases :=
        lastPhase_mem _ hring C hCa
      obtain ⟨off, bb, hrc, bv⟩ := ring_chunk_spec hS (hC ▸ hA) hsmall (lastPhase C) hph j
        (by rw [← hC]; exact hj') q
        (UScalar.cast .U64 step)
        (by rw [qv, ← hCn]; exact CollectiveProof.prev_lt (hA.orders _ hj') hrv)
        (by rw [cast64, stepv, hCn]; omega)
        (by rw [cast64, stepv, hCn]; exact Nat.sub_lt (by omega) (by omega))
        (fun _ => hC ▸ hmsg)
      have bbv : bb.val = m2.2 := by
        have e := (Prod.mk.inj bv).2
        rw [← hC] at e
        rw [hm2]; simp only
        rw [e, qv]
        have cs : (UScalar.cast .U64 step).val = C.n - 1 := by rw [cast64, stepv]
        rw [cs, ← hCn, ← hCa]
        rfl
      simp only [hrc, bind_ok, uncurry_apply_pair]
      obtain ⟨hle, hgt⟩ := add_spec bytes bb
      by_cases fits : bytes.val + bb.val ≤ U64.max
      · obtain ⟨s1, hs1, s1v⟩ := hle fits
        simp only [hs1, core.result.Result.Insts.CoreOpsTry.branch, bind_ok, hj1]
        have I1V : ∀ k ∈ (I ++ [m2]).map Prod.fst, V k := by
          intro k hk; simp at hk; rcases hk with ⟨b', h⟩ | h
          · exact hIV k (List.mem_map.mpr ⟨_, h, rfl⟩)
          · rw [h]; exact v2
        have keys2 : keysOf pkI1 = ((I ++ [m2]).map Prod.fst).map (toR ordOf) := by
          rw [hv2]; unfold insL; rw [if_neg nd]
          simp only [List.map_append, List.map_cons, List.map_nil]; rfl
        have hj1 : j1.val ≤ C.c := by omega
        have ar : L.length + 1 + (C.c - j1.val) < Usize.max :=
          room_succ _ _ _ _ _ roomL j1v' hj'
        have rL : (insL dedup L (.stage nm ⟨lastPhase C, j.val, rank.val, C.n - 1⟩)).length +
            (C.c - j1.val) < Usize.max :=
          Nat.lt_of_le_of_lt (Nat.add_le_add_right L1len _) ar
        have rI : (I ++ [m2]).length + (C.c - j1.val) < Usize.max := by
          rw [List.length_append, List.length_singleton]
          exact room_succ _ _ _ _ _ roomI j1v' hj'
        have sb : s1.val = isum (I ++ [m2]) := by rw [s1v, hb, bbv]; simp [isum]
        obtain ⟨res, hres, hok, herr⟩ := ring_loop_spec hinj nm ordinal ho semantic layout S ps C hC hS hA
          hsmall hring hn2 hmsg hnarrow n hn step hstep rank hr dedup hV j1
          (insL dedup L (.stage nm ⟨lastPhase C, j.val, rank.val, C.n - 1⟩)) (I ++ [m2]) pkL1 pkI1 s1
          hj1 hv1 keys2 sb L1V I1V rL rI
        rw [j1v'] at hok herr
        exact ⟨res, hres, hok, herr⟩
      · have hs := hgt (by omega)
        simp only [hs, core.result.Result.Insts.CoreOpsTry.branch, bind_ok,
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
          core.convert.FromSame, core.convert.FromSame.from]
        refine ⟨.Err (), by simp, fun h => ?_, fun _ => rfl⟩
        exfalso
        have : isum (I ++ [m2]) = bytes.val + bb.val := by simp [isum, hb, bbv]
        rw [insI_fresh _ _ _ nd] at rest_sum
        unfold isum at this h
        exact absurd h (Nat.not_le.mpr (sum_over _ _ _ _ _ rest_sum this (Nat.lt_of_not_le fits)))
    · have st : dedup = true ∧ m2.1 ∈ I.map Prod.fst := by
        by_contra nd; exact hf (hf2.mpr nd)
      rw [insI_stale _ _ _ st]
      have hf' : f2 = false := by cases f2 <;> simp_all
      simp only [hf', Bool.false_eq_true, ite_false, hj1, bind_ok]
      have keys2 : keysOf pkI1 = (I.map Prod.fst).map (toR ordOf) := by
        have e : insL dedup (I.map Prod.fst) m2.1 = I.map Prod.fst := by unfold insL; exact if_pos st
        rw [hv2]; exact congrArg _ e
      have hj1 : j1.val ≤ C.c := by omega
      have ar : L.length + 1 + (C.c - j1.val) < Usize.max :=
        room_succ _ _ _ _ _ roomL j1v' hj'
      have rL : (insL dedup L (.stage nm ⟨lastPhase C, j.val, rank.val, C.n - 1⟩)).length +
          (C.c - j1.val) < Usize.max :=
        Nat.lt_of_le_of_lt (Nat.add_le_add_right L1len _) ar
      have rI : I.length + (C.c - j1.val) < Usize.max := room_same _ _ _ _ _ roomI j1v' hj'
      obtain ⟨res, hres, hok, herr⟩ := ring_loop_spec hinj nm ordinal ho semantic layout S ps C hC hS hA
        hsmall hring hn2 hmsg hnarrow n hn step hstep rank hr dedup hV j1
        (insL dedup L (.stage nm ⟨lastPhase C, j.val, rank.val, C.n - 1⟩)) I pkL1 pkI1 bytes
        hj1 hv1 keys2 hb L1V hIV rL rI
      rw [j1v'] at hok herr
      exact ⟨res, hres, hok, herr⟩
  · simp only [hjc, ite_false]
    have hjc' : C.c ≤ j.val := by
      have : ¬ j.val < c.val := by simpa using hjc
      rw [← cv]; omega
    rw [ringSent_end nm C rank.val j.val hjc', ringRecv_end nm C rank.val j.val hjc']
    refine ⟨_, rfl, fun _ => ⟨pkL, pkI, bytes, rfl, by simp [foldL, hL], by simp [foldI, hI],
      by simp [foldI, hb]⟩, fun h => ?_⟩
    exfalso; simp only [foldI] at h; rw [← hb] at h; have := u64_le bytes; omega
termination_by C.c - j.val
decreasing_by all_goals exact dec_step _ _ _ hj' j1v'

end CollectiveProof
