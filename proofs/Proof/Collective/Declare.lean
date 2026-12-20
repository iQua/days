import Proof.Collective.Fold
import Proof.Collective.WorkloadSpec

/-! The AICB and collective-set glue (`declare::{workload, operation, members, rows_fit}`): a
typed workload's operation `i` is the stage group `@i` on its rank group's hosts after the names
of the operations it lists, and a set's member `i` takes row `i` of each endpoint list
(`WorkloadSpec`). -/

namespace CollectiveProof

open Aeneas Aeneas.Std Result Protocols RustEndpoints

/-! ## Collective sets -/

/-- **Set rows.** `rows_fit` accepts exactly when each declared endpoint list has one row per
member. -/
theorem rows_fit_spec (count : Usize) (sources sinks : Option (alloc.vec.Vec (alloc.vec.Vec U64))) :
    scenario.compile.declare.rows_fit count sources sinks =
      ok (decide ((∀ rows, sources = some rows → rows.val.length = count.val) ∧
        (∀ rows, sinks = some rows → rows.val.length = count.val))) := by
  unfold scenario.compile.declare.rows_fit
  have ne : ∀ (rows : alloc.vec.Vec (alloc.vec.Vec U64)),
      ((alloc.vec.Vec.len rows != count) = true) ↔ rows.val.length ≠ count.val := by
    intro rows
    simp only [bne_iff_ne, ne_eq, alloc.vec.Vec.len]
    constructor
    · intro h e; exact h (UScalar.eq_of_val_eq (by simpa using e))
    · intro h e; exact h (by simpa using congrArg UScalar.val e)
  cases sources with
  | none =>
    cases sinks with
    | none => simp
    | some rows =>
      by_cases h : rows.val.length = count.val
      · have : ¬ (alloc.vec.Vec.len rows != count) = true := fun e => (ne rows).mp e h
        simp [this, h]
      · have : (alloc.vec.Vec.len rows != count) = true := (ne rows).mpr h
        simp [this, h]
  | some rows =>
    by_cases h : rows.val.length = count.val
    · have : ¬ (alloc.vec.Vec.len rows != count) = true := fun e => (ne rows).mp e h
      simp only [this, Bool.false_eq_true, ite_false]
      cases sinks with
      | none => simp [h]
      | some rows1 =>
        by_cases h1 : rows1.val.length = count.val
        · have : ¬ (alloc.vec.Vec.len rows1 != count) = true := fun e => (ne rows1).mp e h1
          simp [this, h, h1]
        · have : (alloc.vec.Vec.len rows1 != count) = true := (ne rows1).mpr h1
          simp [this, h1]
    · have : (alloc.vec.Vec.len rows != count) = true := (ne rows).mpr h
      simp [this, h]

/-- The set a `[[collective_set]]` declares, as the specification states it. -/
def setOf (count : Usize) (sources sinks : Option (alloc.vec.Vec (alloc.vec.Vec U64))) :
    WorkloadSpec.CollectiveSet :=
  ⟨count.val, sources.map fun rows => rows.val.map (fun r => ulist r.val),
    sinks.map fun rows => rows.val.map (fun r => ulist r.val)⟩

theorem rows_fit_rows (count : Usize) (sources sinks : Option (alloc.vec.Vec (alloc.vec.Vec U64))) :
    scenario.compile.declare.rows_fit count sources sinks = ok true ↔
      (setOf count sources sinks).Rows := by
  rw [rows_fit_spec]
  simp only [ok.injEq, decide_eq_true_eq, WorkloadSpec.CollectiveSet.Rows, setOf]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨fun rows h => ?_, fun rows h => ?_⟩
    · cases sources with
      | none => cases h
      | some r => simp at h; subst h; simp [h1 r rfl]
    · cases sinks with
      | none => cases h
      | some r => simp at h; subst h; simp [h2 r rfl]
  · rintro ⟨h1, h2⟩
    exact ⟨fun rows h => by subst h; simpa using h1 _ rfl,
      fun rows h => by subst h; simpa using h2 _ rfl⟩

/-- An endpoint row of a set, as Rust holds it. -/
abbrev Row := alloc.vec.Vec U64

/-- The rows' contract (`Flatten<option::IntoIter<Vec<Vec<u64>>>>::next`): the state stands for
the rows still to come of a declared list (`some`), or for an absent list (`none`); each call
returns the next row, and `none` once there is none. -/
def RowsOk {T : Type} (RI : scenario.compile.declare.Rows T)
    (R : T → Option (List Row) → Prop) : Prop :=
  (∀ t, R t none → ∃ t', RI.next t = ok (none, t') ∧ R t' none) ∧
  (∀ t, R t (some []) → ∃ t', RI.next t = ok (none, t') ∧ R t' (some [])) ∧
  (∀ t r rs, R t (some (r :: rs)) → ∃ t', RI.next t = ok (some r, t') ∧ R t' (some rs))

/-- Row `i` of a declared list, or none. -/
def rowAt (o : Option (List Row)) (i : Nat) : Option Row := o.bind (·[i]?)

theorem rows_next {T : Type} {RI : scenario.compile.declare.Rows T}
    {R : T → Option (List Row) → Prop} (hR : RowsOk RI R) (o : Option (List Row)) (i : Nat)
    (t : T) (h : R t (o.map (·.drop i))) :
    ∃ t', RI.next t = ok (rowAt o i, t') ∧ R t' (o.map (·.drop (i + 1))) := by
  cases o with
  | none => simpa [rowAt] using hR.1 t h
  | some rows =>
    simp only [Option.map_some] at h ⊢
    by_cases hi : i < rows.length
    · rw [List.drop_eq_getElem_cons hi] at h
      obtain ⟨t', h1, h2⟩ := hR.2.2 t _ _ h
      exact ⟨t', by simpa [rowAt, List.getElem?_eq_getElem hi] using h1, h2⟩
    · rw [List.drop_eq_nil_of_le (by omega)] at h
      obtain ⟨t', h1, h2⟩ := hR.2.1 t h
      have hn : rows[i]? = none := List.getElem?_eq_none_iff.mpr (by omega)
      refine ⟨t', by simpa [rowAt, hn] using h1, ?_⟩
      rwa [List.drop_eq_nil_of_le (by omega)]

/-- The members' contract: the `i`-th call to `member` (`M t i` before it) answers
`res i a b` for its endpoints `a` and `b`. -/
def MembersOk {T E : Type} (MI : scenario.compile.declare.Members T E) (M : T → Nat → Prop)
    (res : Nat → Option Row → Option Row → core.result.Result scenario.compile.CollectiveKey E) :
    Prop :=
  ∀ t i a b, M t i → ∃ t', MI.member t a b = ok (res i a b, t') ∧ M t' (i + 1)

/-- The successful results among the first `k` calls, in order. -/
def oks {α E : Type} (f : Nat → core.result.Result α E) (k : Nat) : List α :=
  (List.range k).filterMap fun i => match f i with
    | .Ok x => some x
    | .Err _ => none

theorem oks_succ_ok {α E : Type} (f : Nat → core.result.Result α E) (k : Nat) (x : α)
    (h : f k = .Ok x) : oks f (k + 1) = oks f k ++ [x] := by
  simp [oks, List.range_succ, List.filterMap_append, h]

/-- The `i`-th member call's answer: `member` with row `i` of each list. -/
def callOf {E : Type}
    (res : Nat → Option Row → Option Row → core.result.Result scenario.compile.CollectiveKey E)
    (src snk : Option (List Row)) (i : Nat) : core.result.Result scenario.compile.CollectiveKey E :=
  res i (rowAt src i) (rowAt snk i)

theorem members_loop_spec {T1 T2 T3 E : Type} (RI1 : scenario.compile.declare.Rows T1)
    (RI2 : scenario.compile.declare.Rows T2) (MI : scenario.compile.declare.Members T3 E)
    {R1 : T1 → Option (List Row) → Prop} {R2 : T2 → Option (List Row) → Prop}
    (hR1 : RowsOk RI1 R1) (hR2 : RowsOk RI2 R2) {M : T3 → Nat → Prop}
    {res : Nat → Option Row → Option Row → core.result.Result scenario.compile.CollectiveKey E}
    (hM : MembersOk MI M res) (count : Usize) (src snk : Option (List Row))
    (base : List scenario.compile.CollectiveKey) (hroom : base.length + count.val < Usize.max) :
    ∀ (index : Usize) (m : T3) (s1 : T1) (s2 : T2)
      (out : alloc.vec.Vec scenario.compile.CollectiveKey),
      index.val ≤ count.val → R1 s1 (src.map (·.drop index.val)) →
      R2 s2 (snk.map (·.drop index.val)) → M m index.val →
      (∀ i < index.val, ∃ k, callOf res src snk i = .Ok k) → out.val = base ++ oks (callOf res src snk) index.val →
      ∃ r s1' s2' m' out', scenario.compile.declare.members_loop RI1 RI2 MI count m out s1 s2
          index = ok (r, s1', s2', m', out') ∧
        ((∀ i < count.val, ∃ k, callOf res src snk i = .Ok k) → r = .Ok () ∧ out'.val = base ++ oks (callOf res src snk) count.val) ∧
        (∀ j < count.val, (∀ i < j, ∃ k, callOf res src snk i = .Ok k) → ∀ e, callOf res src snk j = .Err e →
          r = .Err e ∧ out'.val = base ++ oks (callOf res src snk) j) := by
  intro index m s1 s2 out hi h1 h2 hm hpre hout
  rw [scenario.compile.declare.members_loop.eq_def]
  by_cases hl : index < count
  · have hl' : index.val < count.val := by scalar_tac
    simp only [hl, ite_true]
    obtain ⟨s1', hn1, hs1⟩ := rows_next hR1 src index.val s1 h1
    obtain ⟨s2', hn2, hs2⟩ := rows_next hR2 snk index.val s2 h2
    obtain ⟨m1, hmem, hm1⟩ := hM m index.val (rowAt src index.val) (rowAt snk index.val) hm
    simp only [hn1, hn2, hmem, bind_ok, uncurry_apply_pair]
    have olen : (oks (callOf res src snk) index.val).length ≤ index.val := by
      unfold oks; exact (List.length_filterMap_le _ _).trans (by simp)
    cases hc : res index.val (rowAt src index.val) (rowAt snk index.val) with
    | Ok k =>
      have hck : callOf res src snk index.val = .Ok k := hc
      simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
      obtain ⟨o1, hpush, ov⟩ := success (alloc.vec.Vec.push_spec out k (by
        rw [hout]; simp; omega))
      obtain ⟨i1, hi1, i1v⟩ := success (Usize.add_spec (x := index) (y := 1#usize) (by
        scalar_tac))
      have i1e : i1.val = index.val + 1 := by simpa using i1v
      simp only [hpush, hi1, bind_ok]
      refine members_loop_spec RI1 RI2 MI hR1 hR2 hM count src snk base hroom i1 m1 s1' s2' o1
        (by omega) (by rw [i1e]; exact hs1) (by rw [i1e]; exact hs2) (by rw [i1e]; exact hm1)
        ?_ ?_
      · intro i hi'
        rw [i1e] at hi'
        rcases Nat.lt_succ_iff_lt_or_eq.mp hi' with h | h
        · exact hpre i h
        · subst h; exact ⟨k, hck⟩
      · rw [ov, hout, i1e, oks_succ_ok (callOf res src snk) index.val k hck, List.append_assoc]
    | Err e =>
      have hce : callOf res src snk index.val = .Err e := hc
      simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame.from]
      refine ⟨.Err e, s1', s2', m1, out, by simp, ?_, ?_⟩
      · intro hall
        obtain ⟨k, hk⟩ := hall index.val hl'
        rw [hce] at hk; cases hk
      · intro j hj hprej e' hje
        have : j = index.val := by
          rcases Nat.lt_trichotomy j index.val with h | h | h
          · obtain ⟨k, hk⟩ := hpre j h; rw [hje] at hk; cases hk
          · exact h
          · obtain ⟨k, hk⟩ := hprej index.val h; rw [hce] at hk; cases hk
        subst this
        rw [hce] at hje; cases hje
        exact ⟨rfl, hout⟩
  · have hnl : ¬ index.val < count.val := by scalar_tac
    have hend : index.val = count.val := by omega
    simp only [hl, ite_false]
    refine ⟨_, _, _, _, _, rfl, fun _ => ⟨rfl, by rw [hout, hend]⟩, ?_⟩
    intro j hj _ e hje
    obtain ⟨k, hk⟩ := hpre j (by omega)
    rw [hje] at hk; cases hk
termination_by index => count.val - index.val
decreasing_by simp_wf; omega

/-- **Set members.** For endpoint lists `src` and `snk` (each `none` when the set declares
none), `members` calls `member` for `i = 0 … count − 1` in order with row `i` of each declared
list (`rowAt`, the endpoints of `WorkloadSpec.member`). When every call succeeds it appends
their keys in order; otherwise it returns the first failing call's error, having appended the
keys before it. -/
theorem members_spec {T1 T2 T3 E : Type} (RI1 : scenario.compile.declare.Rows T1)
    (RI2 : scenario.compile.declare.Rows T2) (MI : scenario.compile.declare.Members T3 E)
    {R1 : T1 → Option (List Row) → Prop} {R2 : T2 → Option (List Row) → Prop}
    (hR1 : RowsOk RI1 R1) (hR2 : RowsOk RI2 R2) {M : T3 → Nat → Prop}
    {res : Nat → Option Row → Option Row → core.result.Result scenario.compile.CollectiveKey E}
    (hM : MembersOk MI M res) (count : Usize) (src snk : Option (List Row)) (s1 : T1) (s2 : T2)
    (m : T3) (h1 : R1 s1 src) (h2 : R2 s2 snk) (hm : M m 0)
    (collectives : alloc.vec.Vec scenario.compile.CollectiveKey)
    (hroom : collectives.val.length + count.val < Usize.max) :
    ∃ r s1' s2' m' out, scenario.compile.declare.members RI1 RI2 MI count (s1, s2) m
        collectives = ok (r, s1', s2', m', out) ∧
      ((∀ i < count.val, ∃ k, callOf res src snk i = .Ok k) →
        r = .Ok () ∧ out.val = collectives.val ++ oks (callOf res src snk) count.val) ∧
      (∀ j < count.val, (∀ i < j, ∃ k, callOf res src snk i = .Ok k) → ∀ e, callOf res src snk j = .Err e →
        r = .Err e ∧ out.val = collectives.val ++ oks (callOf res src snk) j) := by
  unfold scenario.compile.declare.members
  simp only [uncurry_apply_pair]
  exact members_loop_spec RI1 RI2 MI hR1 hR2 hM count src snk collectives.val hroom 0#usize m s1
    s2 collectives (by simp) (by cases src <;> simpa using h1) (by cases snk <;> simpa using h2)
    (by simpa using hm) (by simp) (by simp [oks])

/-! ## Typed workloads -/

theorem unknown_loop_spec (after : Slice Usize) (count : Usize) :
    ∀ index : Usize, index.val ≤ after.val.length →
      scenario.compile.declare.unknown_loop after count index =
        ok ((after.val.drop index.val).find? fun j => decide (count.val ≤ j.val)) := by
  intro index hi
  rw [scenario.compile.declare.unknown_loop.eq_def]
  by_cases hl : index < Slice.len after
  · have hl' : index.val < after.val.length := by simpa [Slice.len] using hl
    simp only [hl, ite_true]
    obtain ⟨x, hx, xv⟩ := success (Slice.index_usize_spec after index hl')
    simp only [hx, bind_ok]
    rw [List.drop_eq_getElem_cons hl', List.find?_cons, ← xv]
    by_cases hc : count.val ≤ x.val
    · have : x ≥ count := by scalar_tac
      simp [this, hc]
    · have : ¬ x ≥ count := by scalar_tac
      obtain ⟨i1, hi1, i1v⟩ := success (Usize.add_spec (x := index) (y := 1#usize) (by
        have := after.property; scalar_tac))
      simp only [this, ite_false, hi1, bind_ok, hc, decide_false]
      rw [unknown_loop_spec after count i1 (by simp at i1v; omega)]
      simp at i1v; rw [i1v]
  · have : ¬ index.val < after.val.length := by simpa [Slice.len] using hl
    simp only [hl, ite_false]
    rw [List.drop_eq_nil_of_le (by omega)]; rfl
termination_by index => after.val.length - index.val
decreasing_by simp_wf; simp at i1v; omega

/-- The first `after` index that names no operation (`≥ count`), if any. -/
theorem unknown_spec (after : Slice Usize) (count : Usize) :
    scenario.compile.declare.unknown after count =
      ok (after.val.find? fun j => decide (count.val ≤ j.val)) := by
  unfold scenario.compile.declare.unknown
  rw [unknown_loop_spec after count 0#usize (by simp)]; simp

theorem decl_ring_next_loop_spec (hosts : Slice U64) :
    ∀ (index : Usize) (sinks : alloc.vec.Vec U64), 1 ≤ index.val → index.val ≤ hosts.val.length + 1 →
      sinks.val.length + 1 = index.val →
      ∃ v, scenario.compile.declare.ring_next_loop hosts sinks index = ok v ∧
        v.val = sinks.val ++ hosts.val.drop index.val := by
  intro index sinks h1 hi hs
  rw [scenario.compile.declare.ring_next_loop.eq_def]
  by_cases hl : index < Slice.len hosts
  · have hl' : index.val < hosts.val.length := by simpa [Slice.len] using hl
    simp only [hl, ite_true]
    obtain ⟨x, hx, xv⟩ := success (Slice.index_usize_spec hosts index hl')
    obtain ⟨s1, hp, sv⟩ := success (alloc.vec.Vec.push_spec sinks x (by
      have := hosts.property; scalar_tac))
    obtain ⟨i1, hi1, i1v⟩ := success (Usize.add_spec (x := index) (y := 1#usize) (by
      have := hosts.property; scalar_tac))
    simp only [hx, hp, hi1, bind_ok]
    obtain ⟨v, hv, vv⟩ := decl_ring_next_loop_spec hosts i1 s1 (by simp at i1v; omega)
      (by simp at i1v; omega) (by rw [sv]; simp at i1v; simp; omega)
    refine ⟨v, hv, ?_⟩
    rw [vv, sv, List.drop_eq_getElem_cons hl', ← xv]
    simp at i1v; simp [i1v]
  · have : ¬ index.val < hosts.val.length := by simpa [Slice.len] using hl
    simp only [hl, ite_false]
    exact ⟨sinks, rfl, by rw [List.drop_eq_nil_of_le (by omega)]; simp⟩
termination_by index => hosts.val.length + 1 - index.val
decreasing_by simp_wf; simp at i1v; omega

/-- **Ring-next sinks.** `ring_next` gives each rank's successor: the hosts from rank 1 on, then
rank 0's (`AdmissionSpec.ringNext`). -/
theorem decl_ring_next_spec (hosts : Slice U64) :
    ∃ v, scenario.compile.declare.ring_next hosts = ok v ∧
      v.val = hosts.val.drop 1 ++ hosts.val.take 1 := by
  unfold scenario.compile.declare.ring_next
  obtain ⟨v, hv, vv⟩ := decl_ring_next_loop_spec hosts 1#usize
    (alloc.vec.Vec.with_capacity U64 (Slice.len hosts)) (by simp) (by simp)
    (by simp [alloc.vec.Vec.with_capacity, alloc.vec.Vec.new])
  simp only [hv, bind_ok, core.slice.Slice.is_empty, Slice.length]
  have v0 : v.val = hosts.val.drop 1 := by
    rw [vv]; simp [alloc.vec.Vec.with_capacity, alloc.vec.Vec.new]
  by_cases he : hosts.val.length = 0
  · have : hosts.val = [] := List.eq_nil_of_length_eq_zero he
    simp only [he, decide_true, ite_true]
    exact ⟨v, rfl, by simp [v0, this]⟩
  · simp only [he, decide_false, Bool.false_eq_true, ite_false]
    obtain ⟨x, hx, xv⟩ := success (Slice.index_usize_spec hosts 0#usize (by simp; omega))
    obtain ⟨w, hw, wv⟩ := success (alloc.vec.Vec.push_spec v x (by
      have := hosts.property; rw [v0]; simp; scalar_tac))
    simp only [hx, hw, bind_ok]
    refine ⟨w, rfl, ?_⟩
    have hne : hosts.val ≠ [] := fun e => he (by simp [e])
    obtain ⟨y, ys, hy⟩ := List.exists_cons_of_ne_nil hne
    rw [wv, v0]
    simp only [hy] at xv ⊢
    simp at xv; simp [xv]

/-- The `Declare` boundary's naming contract: `name i` is `@i`, and `boxed` keeps the names. -/
structure NamingOk {T E : Type} (DI : scenario.compile.declare.Declare T E) : Prop where
  named : ∀ d (i : Usize), DI.«name» d i = ok (WorkloadSpec.opName i.val)
  boxed : ∀ d v, ∃ s : Slice String, DI.boxed d v = ok s ∧ s.val = v.val

/-- **Issue streams.** `record_stream` records `(@i, stream)` exactly when the stream is not 0. -/
theorem record_stream_spec {T E : Type} (DI : scenario.compile.declare.Declare T E)
    (hN : NamingOk DI) (d : T) (index : Usize) (stream : U32) :
    scenario.compile.declare.record_stream DI d index stream =
      if stream.val = 0 then ok d else DI.stream d (WorkloadSpec.opName index.val) stream := by
  unfold scenario.compile.declare.record_stream
  by_cases h : stream.val = 0
  · have : stream = 0#u32 := UScalar.eq_of_val_eq (by simpa using h)
    simp [this]
  · have : (stream != 0#u32) = true := by
      simp only [bne_iff_ne, ne_eq]; intro e; apply h; rw [e]; rfl
    simp [this, h, hN.named]

theorem after_names_loop_spec {T E : Type} (DI : scenario.compile.declare.Declare T E)
    (hN : NamingOk DI) (d : T) (after : Slice Usize) :
    ∀ (index : Usize) (names : alloc.vec.Vec String), index.val ≤ after.val.length →
      names.val = (after.val.take index.val).map (fun j => WorkloadSpec.opName j.val) →
      ∃ v, scenario.compile.declare.after_names_loop DI d after names index = ok v ∧
        v.val = after.val.map (fun j => WorkloadSpec.opName j.val) := by
  intro index names hi hn
  rw [scenario.compile.declare.after_names_loop.eq_def]
  by_cases hl : index < Slice.len after
  · have hl' : index.val < after.val.length := by simpa [Slice.len] using hl
    simp only [hl, ite_true]
    obtain ⟨x, hx, xv⟩ := success (Slice.index_usize_spec after index hl')
    obtain ⟨n1, hp, nv⟩ := success (alloc.vec.Vec.push_spec names (WorkloadSpec.opName x.val) (by
      have := after.property; rw [hn]; simp; scalar_tac))
    obtain ⟨i1, hi1, i1v⟩ := success (Usize.add_spec (x := index) (y := 1#usize) (by
      have := after.property; scalar_tac))
    simp only [hx, hN.named, hp, hi1, bind_ok]
    apply after_names_loop_spec DI hN d after i1 n1 (by simp at i1v; omega)
    rw [nv, hn]; simp at i1v; rw [i1v, List.take_succ, List.getElem?_eq_getElem hl', ← xv]
    simp
  · have : ¬ index.val < after.val.length := by simpa [Slice.len] using hl
    simp only [hl, ite_false]
    exact ⟨names, rfl, by rw [hn, List.take_of_length_le (by omega)]⟩
termination_by index => after.val.length - index.val
decreasing_by simp_wf; simp at i1v; omega

/-- **`after` names.** `after_names` gives the names `@j` of the listed operations, in order:
none for an empty list, one name, or several. -/
theorem after_names_spec {T E : Type} (DI : scenario.compile.declare.Declare T E)
    (hN : NamingOk DI) (after : Slice Usize) :
    ∃ a, (∀ d, scenario.compile.declare.after_names DI d after = ok a) ∧
      afterNamesOf a = after.val.map (fun j => WorkloadSpec.opName j.val) ∧
      (a = none ↔ after.val = []) := by
  by_cases he : after.val = []
  · refine ⟨none, fun d => ?_, by simp [afterNamesOf, he], by simp [he]⟩
    unfold scenario.compile.declare.after_names
    simp [core.slice.Slice.is_empty, Slice.length, he]
  · have hne : ¬ (after.val.length = 0) := by simpa using he
    by_cases h1 : after.val.length = 1
    · obtain ⟨x, hx⟩ : ∃ x, after.val = [x] := List.length_eq_one_iff.mp h1
      refine ⟨some (.One (WorkloadSpec.opName x.val)), fun d => ?_, by simp [afterNamesOf, hx],
        by simp [he]⟩
      unfold scenario.compile.declare.after_names
      have hlen : Slice.len after = 1#usize := UScalar.eq_of_val_eq (by simp [Slice.len, h1])
      obtain ⟨y, hy, yv⟩ := success (Slice.index_usize_spec after 0#usize (by simp; omega))
      simp only [hx] at yv
      simp [core.slice.Slice.is_empty, Slice.length, hne, hlen, hy, hN.named, yv]
    · have hl' : (after.val.map (fun j => WorkloadSpec.opName j.val)).length ≤ Usize.max := by
        simp
      refine ⟨some (.Many (Slice.from _ hl')), fun d => ?_, by simp [afterNamesOf], by simp [he]⟩
      unfold scenario.compile.declare.after_names
      have hlen : Slice.len after ≠ 1#usize := fun e => h1 (by
        simpa [Slice.len] using congrArg UScalar.val e)
      obtain ⟨v, hv, vv⟩ := after_names_loop_spec DI hN d after 0#usize
        (alloc.vec.Vec.with_capacity String (Slice.len after)) (by simp)
        (by simp [alloc.vec.Vec.with_capacity, alloc.vec.Vec.new])
      obtain ⟨s, hs, sv⟩ := hN.boxed d v
      have hseq : s = Slice.from _ hl' := (Slice.eq_iff _ _).mpr (by rw [sv, vv, Slice.from_val])
      simp [core.slice.Slice.is_empty, Slice.length, hne, hlen, hv, hs, hseq]

/-- A collective operation is a ring without channels: ring-next sinks. -/
def ringChoice (c : scenario.workload.Collective) : Bool :=
  match c.algorithm with
  | .AllToAll | .SendRecv => false
  | _ => c.channels.isNone

/-- A collective operation's chunk choice: the declared one, but none for a send/recv or a
seeded all-to-all. -/
def chunkChoice (c : scenario.workload.Collective) : Option Bool :=
  match c.algorithm, c.seeded with
  | .SendRecv, _ => none
  | _, some _ => none
  | _, none => some c.uniform_floor

theorem decl_vec_index_any {α : Type} (v : alloc.vec.Vec α) (i : Usize) (h : i.val < v.val.length) :
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice α) v i = ok (v.val[i.val]'h) := by
  simp [alloc.vec.Vec.index, core.slice.index.Usize.index, Slice.index_usize, alloc.vec.Vec.val,
    List.getElem?_eq_getElem (show i.val < v.slice.val.length from h)]

theorem decl_vec_index_usize_any {α : Type} (v : alloc.vec.Vec α) (i : Usize)
    (h : i.val < v.val.length) : v.index_usize i = ok (v.val[i.val]'h) := by
  obtain ⟨x, hx, xv⟩ := success (alloc.vec.Vec.index_usize_spec v i h)
  rw [hx, xv]

/-- **A collective operation's declaration.** `collective` calls the boundary's `collective`
with the name `@i`, the group's hosts, ring-next sinks exactly for a ring without channels,
and the chunk choice `chunkChoice`, and the operation itself. -/
theorem collective_spec {T E : Type} (DI : scenario.compile.declare.Declare T E)
    (hN : NamingOk DI) (index : Usize) (hosts : Slice U64)
    (after : Option scenario.compile.AfterGroups) (c : scenario.workload.Collective) :
    ∃ hv sk, hv.val = hosts.val ∧ (sk = none ↔ ringChoice c = false) ∧
      (∀ v, sk = some v → v.val = hosts.val.drop 1 ++ hosts.val.take 1) ∧
      ∀ d, scenario.compile.declare.collective DI d (index, hosts) after c =
        DI.collective d (WorkloadSpec.opName index.val, hv, sk) after (chunkChoice c) c := by
  obtain ⟨v, hrn, vv⟩ := decl_ring_next_spec hosts
  obtain ⟨hv, hhv, hvv⟩ := success (alloc.slice.Slice.to_vec_spec core.clone.CloneU64 hosts
    (fun _ _ => rfl))
  refine ⟨hv, if ringChoice c then some v else none, by rw [hvv]; rfl, ?_, ?_, fun d => ?_⟩
  · cases ringChoice c <;> simp
  · intro w hw; cases h : ringChoice c <;> simp [h] at hw; subst hw; exact vv
  · unfold scenario.compile.declare.collective
    rcases c with ⟨alg, bytes, tr, ch, uf, sd, io⟩
    cases alg <;> cases ch <;> cases sd <;>
      simp [ringChoice, chunkChoice, hrn, hhv, hN.named, core.option.Option.is_none, uncurry_apply_pair]

/-- The issue-stream step of operation `index`. -/
def recordOf {T E : Type} (DI : scenario.compile.declare.Declare T E) (d : T) (index : Usize)
    (stream : U32) : Result T :=
  if stream.val = 0 then ok d else DI.stream d (WorkloadSpec.opName index.val) stream

def wrapCompute {E : Type} : core.result.Result scenario.compile.ComputeKey E →
    core.result.Result scenario.compile.declare.Declared (scenario.compile.declare.Undeclared E)
  | .Ok k => .Ok (.Compute k)
  | .Err e => .Err (.Declaration e)

def wrapCollective {E : Type} : core.result.Result scenario.compile.CollectiveKey E →
    core.result.Result scenario.compile.declare.Declared (scenario.compile.declare.Undeclared E)
  | .Ok k => .Ok (.Collective k)
  | .Err e => .Err (.Declaration e)

/-- The first `after` index of an operation that names no operation. -/
def unknownOf (w : scenario.workload.Workload) (op : scenario.workload.Operation) : Option Usize :=
  op.after.val.find? fun j => decide (w.operations.val.length ≤ j.val)

/-- **Refusals.** Operation `index` is refused with `Group index` when its rank group does not
exist, and otherwise with `After index j` for its first `after` index `j` that names no
operation. -/
theorem operation_refused {T E : Type} (DI : scenario.compile.declare.Declare T E)
    (w : scenario.workload.Workload) (index : Usize) (hi : index.val < w.operations.val.length)
    (d : T) :
    (w.groups.val.length ≤ (w.operations.val[index.val]'hi).group.val →
      scenario.compile.declare.operation DI w index d = ok (.Err (.Group index), d)) ∧
    (∀ j, (w.operations.val[index.val]'hi).group.val < w.groups.val.length →
      unknownOf w (w.operations.val[index.val]'hi) = some j →
      scenario.compile.declare.operation DI w index d = ok (.Err (.After index j), d)) := by
  constructor
  · intro hg
    unfold scenario.compile.declare.operation
    have : (w.operations.val[index.val]'hi).group ≥ alloc.vec.Vec.len w.groups := by
      simp [alloc.vec.Vec.len]; scalar_tac
    simp [decl_vec_index_any _ _ hi, hg]
  · intro j hg hu
    unfold scenario.compile.declare.operation
    have : ¬ (w.operations.val[index.val]'hi).group ≥ alloc.vec.Vec.len w.groups := by
      simp [alloc.vec.Vec.len]; scalar_tac
    unfold unknownOf at hu
    have hg' : ¬ w.groups.val.length ≤ (w.operations.val[index.val]'hi).group.val := by omega
    simp [decl_vec_index_any _ _ hi, hg', decl_vec_index_usize_any _ _ hg, unknown_spec, alloc.vec.Vec.deref,
      alloc.vec.Vec.len, hu]

/-- **A compute operation.** Operation `index` whose group exists and whose `after` indices all
name operations records its stream (`recordOf`), then calls the boundary's `compute` with the
name `@index`, its group's hosts and the `after` names `@j` of the operations it lists. -/
theorem operation_compute {T E : Type} (DI : scenario.compile.declare.Declare T E)
    (hN : NamingOk DI) (w : scenario.workload.Workload) (index : Usize)
    (hi : index.val < w.operations.val.length)
    (hg : (w.operations.val[index.val]'hi).group.val < w.groups.val.length)
    (hu : unknownOf w (w.operations.val[index.val]'hi) = none) (dur : U64)
    (hk : (w.operations.val[index.val]'hi).kind = .Compute dur) :
    ∃ hv a, hv.val = (w.groups.val[(w.operations.val[index.val]'hi).group.val]'hg).val ∧
      afterNamesOf a = (w.operations.val[index.val]'hi).after.val.map
        (fun j => WorkloadSpec.opName j.val) ∧
      (a = none ↔ (w.operations.val[index.val]'hi).after.val = []) ∧
      ∀ d, scenario.compile.declare.operation DI w index d = (do
        let d1 ← recordOf DI d index (w.operations.val[index.val]'hi).stream
        let (r, d2) ← DI.compute d1 (WorkloadSpec.opName index.val) hv dur a
        ok (wrapCompute r, d2)) := by
  obtain ⟨a, ha, han, hae⟩ := after_names_spec DI hN
    (alloc.vec.Vec.deref (w.operations.val[index.val]'hi).after)
  obtain ⟨hv, hhv, hvv⟩ := success (alloc.slice.Slice.to_vec_spec core.clone.CloneU64
    (alloc.vec.Vec.deref (w.groups.val[(w.operations.val[index.val]'hi).group.val]'hg))
    (fun _ _ => rfl))
  have hvval : hv.val = (w.groups.val[(w.operations.val[index.val]'hi).group.val]'hg).val := by
    have := congrArg Slice.val hvv
    simpa [alloc.vec.Vec.deref, alloc.vec.Vec.val] using this.symm
  refine ⟨hv, a, hvval, by simpa [alloc.vec.Vec.deref] using han,
    by simpa [alloc.vec.Vec.deref] using hae, fun d => ?_⟩
  unfold scenario.compile.declare.operation unknownOf at *
  have hg' : ¬ w.groups.val.length ≤ (w.operations.val[index.val]'hi).group.val := by omega
  simp only [decl_vec_index_any _ _ hi, bind_ok, alloc.vec.Vec.len, decl_vec_index_usize_any _ _ hg,
    unknown_spec, alloc.vec.Vec.deref]
  simp only [alloc.vec.Vec.deref] at hu ha hhv
  simp [hg', decl_vec_index_any _ _ hg, hu, record_stream_spec DI hN, ha, hk, hN.named, hhv, recordOf,
    wrapCompute]
  congr 1; funext d1
  congr 1; funext p
  obtain ⟨r, d2⟩ := p
  cases r <;> rfl

/-- **A collective operation.** Operation `index` whose group exists and whose `after` indices
all name operations records its stream (`recordOf`), then calls the boundary's `collective` with
the name `@index`, its group's hosts, ring-next sinks exactly for a ring without channels, the
`after` names `@j` of the operations it lists, the chunk choice and the operation. -/
theorem operation_collective {T E : Type} (DI : scenario.compile.declare.Declare T E)
    (hN : NamingOk DI) (w : scenario.workload.Workload) (index : Usize)
    (hi : index.val < w.operations.val.length)
    (hg : (w.operations.val[index.val]'hi).group.val < w.groups.val.length)
    (hu : unknownOf w (w.operations.val[index.val]'hi) = none) (c : scenario.workload.Collective)
    (hk : (w.operations.val[index.val]'hi).kind = .Collective c) :
    ∃ hv sk a, hv.val = (w.groups.val[(w.operations.val[index.val]'hi).group.val]'hg).val ∧
      (sk = none ↔ ringChoice c = false) ∧
      (∀ v, sk = some v → v.val = hv.val.drop 1 ++ hv.val.take 1) ∧
      afterNamesOf a = (w.operations.val[index.val]'hi).after.val.map
        (fun j => WorkloadSpec.opName j.val) ∧
      (a = none ↔ (w.operations.val[index.val]'hi).after.val = []) ∧
      ∀ d, scenario.compile.declare.operation DI w index d = (do
        let d1 ← recordOf DI d index (w.operations.val[index.val]'hi).stream
        let (r, d2) ← DI.collective d1 (WorkloadSpec.opName index.val, hv, sk) a (chunkChoice c) c
        ok (wrapCollective r, d2)) := by
  obtain ⟨a, ha, han, hae⟩ := after_names_spec DI hN
    (alloc.vec.Vec.deref (w.operations.val[index.val]'hi).after)
  obtain ⟨hv, sk, hvv, hsk, hskv, hcoll⟩ := collective_spec DI hN index
    (alloc.vec.Vec.deref (w.groups.val[(w.operations.val[index.val]'hi).group.val]'hg)) a c
  have hvval : hv.val = (w.groups.val[(w.operations.val[index.val]'hi).group.val]'hg).val := by
    simpa [alloc.vec.Vec.deref] using hvv
  refine ⟨hv, sk, a, hvval, hsk, fun v hv' => by
      rw [hskv v hv', hvval]; simp [alloc.vec.Vec.deref],
    by simpa [alloc.vec.Vec.deref] using han, by simpa [alloc.vec.Vec.deref] using hae, fun d => ?_⟩
  unfold scenario.compile.declare.operation unknownOf at *
  have hg' : ¬ w.groups.val.length ≤ (w.operations.val[index.val]'hi).group.val := by omega
  simp only [decl_vec_index_any _ _ hi, bind_ok, alloc.vec.Vec.len, decl_vec_index_usize_any _ _ hg,
    unknown_spec, alloc.vec.Vec.deref]
  simp only [alloc.vec.Vec.deref] at hu ha hcoll
  simp [hg', decl_vec_index_any _ _ hg, hu, record_stream_spec DI hN, ha, hk, hcoll, recordOf,
    wrapCollective]
  congr 1; funext d1
  congr 1; funext p
  obtain ⟨r, d2⟩ := p
  cases r <;> rfl

/-- The operations' contract: the `i`-th call to `operation` (`O d i` before it) answers
`res i`; `operation_refused`, `operation_compute` and `operation_collective` state what each
answer is made of. -/
def OpsOk {T E : Type} (DI : scenario.compile.declare.Declare T E) (w : scenario.workload.Workload)
    (O : T → Nat → Prop)
    (res : Nat → core.result.Result scenario.compile.declare.Declared
      (scenario.compile.declare.Undeclared E)) : Prop :=
  ∀ d (i : Usize), i.val < w.operations.val.length → O d i.val →
    ∃ d', scenario.compile.declare.operation DI w i d = ok (res i.val, d') ∧ O d' (i.val + 1)

/-- The collectives among the first `k` answers, in order. -/
def collectivesOf {E : Type} (res : Nat → core.result.Result scenario.compile.declare.Declared
    (scenario.compile.declare.Undeclared E)) (k : Nat) : List scenario.compile.CollectiveKey :=
  (List.range k).filterMap fun i => match res i with
    | .Ok (.Collective key) => some key
    | _ => none

/-- The compute groups among the first `k` answers, in order. -/
def computesOf {E : Type} (res : Nat → core.result.Result scenario.compile.declare.Declared
    (scenario.compile.declare.Undeclared E)) (k : Nat) : List scenario.compile.ComputeKey :=
  (List.range k).filterMap fun i => match res i with
    | .Ok (.Compute key) => some key
    | _ => none

theorem workload_loop_spec {T E : Type} (DI : scenario.compile.declare.Declare T E)
    (w : scenario.workload.Workload) {O : T → Nat → Prop}
    {res : Nat → core.result.Result scenario.compile.declare.Declared
      (scenario.compile.declare.Undeclared E)} (hO : OpsOk DI w O res) :
    ∀ (index : Usize) (d : T) (cols : alloc.vec.Vec scenario.compile.CollectiveKey)
      (comps : alloc.vec.Vec scenario.compile.ComputeKey),
      index.val ≤ w.operations.val.length → O d index.val →
      (∀ i < index.val, ∃ x, res i = .Ok x) → cols.val = collectivesOf res index.val →
      comps.val = computesOf res index.val →
      ∃ r d', scenario.compile.declare.workload_loop DI w d cols comps index = ok (r, d') ∧
        ((∀ i < w.operations.val.length, ∃ x, res i = .Ok x) → ∃ cs ks, r = .Ok (cs, ks) ∧
          cs.val = collectivesOf res w.operations.val.length ∧
          ks.val = computesOf res w.operations.val.length) ∧
        (∀ j < w.operations.val.length, (∀ i < j, ∃ x, res i = .Ok x) → ∀ e, res j = .Err e →
          r = .Err e) := by
  intro index d cols comps hi hd hpre hcols hcomps
  rw [scenario.compile.declare.workload_loop.eq_def]
  by_cases hl : index < alloc.vec.Vec.len w.operations
  · have hl' : index.val < w.operations.val.length := by
      simpa [alloc.vec.Vec.len] using hl
    simp only [hl, ite_true]
    obtain ⟨d1, hop, hd1⟩ := hO d index hl' hd
    simp only [hop, bind_ok, uncurry_apply_pair]
    have clen : (collectivesOf res index.val).length ≤ index.val := by
      unfold collectivesOf; exact (List.length_filterMap_le _ _).trans (by simp)
    have klen : (computesOf res index.val).length ≤ index.val := by
      unfold computesOf; exact (List.length_filterMap_le _ _).trans (by simp)
    have hmax : w.operations.val.length ≤ Usize.max := w.operations.property
    obtain ⟨i1, hi1, i1v⟩ := success (Usize.add_spec (x := index) (y := 1#usize) (by
      scalar_tac))
    have i1e : i1.val = index.val + 1 := by simpa using i1v
    cases hr : res index.val with
    | Ok x =>
      have hpre' : ∀ i < i1.val, ∃ x, res i = .Ok x := by
        intro i hi'
        rcases Nat.lt_succ_iff_lt_or_eq.mp (i1e ▸ hi') with h | h
        · exact hpre i h
        · subst h; exact ⟨x, hr⟩
      simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
      cases x with
      | Compute key =>
        obtain ⟨k1, hpush, kv⟩ := success (alloc.vec.Vec.push_spec comps key (by
          rw [hcomps]; omega))
        simp only [hpush, bind_ok, uncurry_apply_pair, hi1]
        refine workload_loop_spec DI w hO i1 d1 cols k1 (by omega) (by rw [i1e]; exact hd1)
          hpre' ?_ ?_
        · rw [hcols, i1e]; simp [collectivesOf, List.range_succ, List.filterMap_append, hr]
        · rw [kv, hcomps, i1e]; simp [computesOf, List.range_succ, List.filterMap_append, hr]
      | Collective key =>
        obtain ⟨c1, hpush, cv⟩ := success (alloc.vec.Vec.push_spec cols key (by
          rw [hcols]; omega))
        simp only [hpush, bind_ok, uncurry_apply_pair, hi1]
        refine workload_loop_spec DI w hO i1 d1 c1 comps (by omega) (by rw [i1e]; exact hd1)
          hpre' ?_ ?_
        · rw [cv, hcols, i1e]; simp [collectivesOf, List.range_succ, List.filterMap_append, hr]
        · rw [hcomps, i1e]; simp [computesOf, List.range_succ, List.filterMap_append, hr]
    | Err e =>
      simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame.from]
      refine ⟨.Err e, d1, by simp, ?_, ?_⟩
      · intro hall
        obtain ⟨x, hx⟩ := hall index.val hl'
        rw [hr] at hx; cases hx
      · intro j hj hprej e' hje
        have : j = index.val := by
          rcases Nat.lt_trichotomy j index.val with h | h | h
          · obtain ⟨x, hx⟩ := hpre j h; rw [hje] at hx; cases hx
          · exact h
          · obtain ⟨x, hx⟩ := hprej index.val h; rw [hr] at hx; cases hx
        subst this
        rw [hr] at hje; cases hje; rfl
  · have hnl : ¬ index.val < w.operations.val.length := by
      simpa [alloc.vec.Vec.len] using hl
    have hend : index.val = w.operations.val.length := by omega
    simp only [hl, ite_false]
    refine ⟨_, d, rfl, fun _ => ⟨cols, comps, rfl, by rw [hcols, hend], by rw [hcomps, hend]⟩, ?_⟩
    intro j hj _ e hje
    obtain ⟨x, hx⟩ := hpre j (by omega)
    rw [hje] at hx; cases hx
termination_by index => w.operations.val.length - index.val
decreasing_by all_goals (simp_wf; omega)

/-- **A typed workload's stage groups.** `workload` runs `operation` for every operation in
order (`OpsOk`). When every answer is a declaration, it returns the collectives and the compute
groups among them, each in operation order; otherwise it returns the first refusal. -/
theorem workload_spec {T E : Type} (DI : scenario.compile.declare.Declare T E)
    (w : scenario.workload.Workload) {O : T → Nat → Prop}
    {res : Nat → core.result.Result scenario.compile.declare.Declared
      (scenario.compile.declare.Undeclared E)} (hO : OpsOk DI w O res) (d : T) (hd : O d 0) :
    ∃ r d', scenario.compile.declare.workload DI w d = ok (r, d') ∧
      ((∀ i < w.operations.val.length, ∃ x, res i = .Ok x) → ∃ cs ks, r = .Ok (cs, ks) ∧
        cs.val = collectivesOf res w.operations.val.length ∧
        ks.val = computesOf res w.operations.val.length) ∧
      (∀ j < w.operations.val.length, (∀ i < j, ∃ x, res i = .Ok x) → ∀ e, res j = .Err e →
        r = .Err e) := by
  unfold scenario.compile.declare.workload
  exact workload_loop_spec DI w hO 0#usize d _ _ (by simp) (by simpa using hd) (by simp)
    (by simp [alloc.vec.Vec.new, collectivesOf]) (by simp [alloc.vec.Vec.new, computesOf])

/-! ## Against the specification -/

/-- A workload algorithm as the specification names it. -/
def specAlgorithm : scenario.workload.Algorithm → CollectiveSpec.Algorithm
  | .AllGather => .allGather
  | .ReduceScatter => .reduceScatter
  | .AllReduce => .allReduce
  | .AllToAll => .allToAll
  | .SendRecv => .sendRecv

/-- The ring choice is `WorkloadSpec.declaration`'s: a ring algorithm without channels. -/
theorem ringChoice_spec (c : scenario.workload.Collective) :
    ringChoice c = true ↔ (specAlgorithm c.algorithm).ring ∧ c.channels = none := by
  rcases c with ⟨alg, bytes, tr, ch, uf, sd, io⟩
  cases alg <;> cases ch <;>
    simp [ringChoice, specAlgorithm, CollectiveSpec.Algorithm.ring, CollectiveSpec.Algorithm.phases]

/-- The chunk choice is `WorkloadSpec.declaration`'s: none for a send/recv or a seeded table,
otherwise `UniformFloor` or `EqualRemainderLast` as declared. -/
theorem chunkChoice_spec (c : scenario.workload.Collective) :
    (chunkChoice c).map (fun uf => if uf then AdmissionSpec.Declared.uniformFloor
      else AdmissionSpec.Declared.equalRemainderLast) =
      if specAlgorithm c.algorithm = .sendRecv ∨ c.seeded ≠ none then none
      else some (if c.uniform_floor then .uniformFloor else .equalRemainderLast) := by
  rcases c with ⟨alg, bytes, tr, ch, uf, sd, io⟩
  cases alg <;> cases sd <;> simp [chunkChoice, specAlgorithm]

/-- The ring-next sinks are `AdmissionSpec.ringNext` of the hosts. -/
theorem ringNext_spec (hosts : List U64) :
    ulist (hosts.drop 1 ++ hosts.take 1) = AdmissionSpec.ringNext (ulist hosts) := by
  simp [ulist, AdmissionSpec.ringNext, List.map_drop, List.map_take]

end CollectiveProof
