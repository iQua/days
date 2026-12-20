import Proof.Collective.Plan
import Proof.Collective.FlowSpec
import Proof.Collective.Entry

/-! The collective and compute identities and the image's seeded and stream tables
(`identities::expand`, with `collectives` and `computes`): collective `j` of the collectives in
key order is expanded with identity `j`, also when it has no stages, and the next duplicate
ordinal of its key; compute group `j` with identity `j`; only groups with stages enter the
seeded and stream tables (`FlowSpec.seededTable`, `FlowSpec.streamTable`). What each call
appends is the expansion theorems' (`identities::collective` through `stages::expand`, and
`entries::compute`). -/

namespace CollectiveProof

open Aeneas Aeneas.Std Result Protocols RustEndpoints

abbrev Flows := alloc.vec.Vec scenario.compile.FlowInput

/-- The collectives' contract: `count` collectives in key order, collective `i`'s key and
ordinal in the distinct-key table (below `distinct`), and each name's stream other than 0. -/
structure CollectivesOk {C : Type} (CI : scenario.compile.identities.Collectives C) (c : C)
    (n : Nat) (key : Nat → scenario.compile.CollectiveKey) (ord : Nat → U64)
    (sm : String → Option U32) (distinct : Nat) : Prop where
  size : ∃ k : Usize, CI.count c = ok k ∧ k.val = n
  key : ∀ i : Usize, i.val < n → CI.key c i = ok (key i.val)
  ordinal : ∀ i : Usize, i.val < n → CI.ordinal c i = ok (ord i)
  bound : ∀ i < n, (ord i).val < distinct
  stream : ∀ nm, CI.stream c nm = ok (sm nm)

/-- How many of the first `k` collectives have ordinal `o`. -/
def cnt (ord : Nat → U64) (k o : Nat) : Nat := ((List.range k).map (fun i => (ord i).val)).count o

theorem cnt_succ (ord : Nat → U64) (k o : Nat) :
    cnt ord (k + 1) o = cnt ord k o + (if (ord k).val = o then 1 else 0) := by
  unfold cnt
  rw [List.range_succ, List.map_append, List.count_append]
  by_cases h : (ord k).val = o <;> simp [h, List.count_singleton] <;> omega

theorem cnt_le (ord : Nat → U64) (k o : Nat) : cnt ord k o ≤ k := by
  unfold cnt
  exact (List.count_le_length).trans (by simp)

/-- The duplicate ordinal the specification gives collective `j < n` is the count of earlier
collectives with its ordinal. -/
theorem duplicate_eq (ord : Nat → U64) (n j : Nat) (hj : j < n) :
    FlowSpec.duplicate ((List.range n).map (fun i => (ord i).val)) j = cnt ord j (ord j).val := by
  unfold FlowSpec.duplicate cnt
  rw [List.getElem?_map, List.getElem?_range hj]
  simp only [Option.map_some]
  rw [← List.map_take, List.take_range, Nat.min_eq_left (Nat.le_of_lt hj)]

/-- Collective `j`'s stages grew the flow table. -/
def stagedOf (f : Nat → Flows) (j : Nat) : Bool := (f (j + 1)).val.length != (f j).val.length

/-- A key's seeded matrix (`CollectiveKey::seeded`). -/
def seededOf (k : scenario.compile.CollectiveKey) : Option days_executor.seeded_matrix.SeededAllToAll :=
  match k.shape with
  | none => none
  | some shape => shape.seeded

theorem seeded_eq (k : scenario.compile.CollectiveKey) :
    scenario.compile.CollectiveKey.seeded k = ok (seededOf k) := by
  unfold scenario.compile.CollectiveKey.seeded seededOf
  cases k.shape with
  | none => rfl
  | some s => cases h : s.seeded <;> simp [h]

/-- The seeded table's rows: identity and matrix. -/
def seededRows (s : alloc.vec.Vec days_executor.image.SeededCollective) :
    List (Nat × days_executor.seeded_matrix.SeededAllToAll) :=
  s.val.map fun x => (x.collective_id.val, x.matrix)

def opOf : days_executor.image.StageOperation → FlowSpec.Operation
  | .Collective id => .collective id.val
  | .Compute id => .compute id.val

/-- The stream table's rows: operation and stream. -/
def streamRows (s : alloc.vec.Vec days_executor.image.StageStream) : List (FlowSpec.Operation × Nat) :=
  s.val.map fun x => (opOf x.operation, x.stream.val)

/-- Collective `j`'s stream other than 0, by its name. -/
def collStream (key : Nat → scenario.compile.CollectiveKey) (sm : String → Option U32) (j : Nat) :
    Option Nat :=
  (key j).name.bind fun nm => (sm nm).map (·.val)

/-- The collective rows of the stream table, among the first `k`. -/
def collStreams (k : Nat) (staged : Nat → Bool) (stream : Nat → Option Nat) :
    List (FlowSpec.Operation × Nat) :=
  (List.range k).filterMap fun i => if staged i then (stream i).map (.collective i, ·) else none

/-- The loop's calls up to `k`: collective `j` is expanded from `f j` to `f (j + 1)` with its
ordinal, its duplicate ordinal and identity `j`. -/
def CallsUpTo {G : Type} (GI : scenario.compile.entries.Groups G) (groups : G)
    (key : Nat → scenario.compile.CollectiveKey) (ord : Nat → U64) (f : Nat → Flows) (k : Nat) :
    Prop :=
  ∀ j < k, ∃ d i : U64, d.val = cnt ord j (ord j).val ∧ i.val = j ∧
    scenario.compile.identities.collective GI groups (f j) (key j) (ord j, d, i) = ok (.Ok (f (j + 1)))

theorem filterMap_range_congr {β : Type} (k : Nat) (g h : Nat → Option β)
    (e : ∀ i < k, g i = h i) : (List.range k).filterMap g = (List.range k).filterMap h :=
  List.filterMap_congr (fun i hi => e i (List.mem_range.mp hi))

theorem filterMap_range_length {β : Type} (k : Nat) (g : Nat → Option β) :
    ((List.range k).filterMap g).length ≤ k :=
  (List.length_filterMap_le _ _).trans (by simp)

theorem usize_le_u64 (x : Usize) : x.val ≤ U64.max := by
  have h := x.hBounds
  have : U64.max = 2 ^ 64 - 1 := by simp [U64.max, U64.numBits]
  rw [this]
  cases System.Platform.numBits_eq <;> simp_all [Usize.numBits] <;> omega

theorem u64_cast_usize (x : U64) (h : x.val ≤ Usize.max) : (UScalar.cast .Usize x).val = x.val := by
  rw [UScalar.cast_val_mod_pow_of_inBounds_eq]
  cases System.Platform.numBits_eq <;> simp_all [Usize.max, UScalar.max, Usize.numBits] <;> omega

theorem seeded_row_spec (key : scenario.compile.CollectiveKey) (id : U64)
    (seeded : alloc.vec.Vec days_executor.image.SeededCollective)
    (room : seeded.val.length < Usize.max) :
    ∃ s', scenario.compile.identities.seeded_row key id seeded = ok s' ∧
      seededRows s' = seededRows seeded ++ ((seededOf key).map (id.val, ·)).toList := by
  unfold scenario.compile.identities.seeded_row
  rw [seeded_eq]
  simp only [bind_ok]
  cases h : seededOf key with
  | none => exact ⟨seeded, rfl, by simp⟩
  | some m =>
    obtain ⟨s', hs, sv⟩ := success (alloc.vec.Vec.push_spec seeded
      ({ collective_id := id, matrix := m } : days_executor.image.SeededCollective) room)
    exact ⟨s', hs, by simp [seededRows, sv]⟩

theorem stream_spec {C : Type} (CI : scenario.compile.identities.Collectives C) (c : C)
    (sm : String → Option U32) (hs : ∀ nm, CI.stream c nm = ok (sm nm))
    (nm : Option String) (op : days_executor.image.StageOperation)
    (streams : alloc.vec.Vec days_executor.image.StageStream)
    (room : streams.val.length < Usize.max) :
    ∃ s', scenario.compile.identities.stream CI c nm op streams = ok s' ∧
      streamRows s' = streamRows streams ++
        ((nm.bind fun x => (sm x).map (·.val)).map (opOf op, ·)).toList := by
  unfold scenario.compile.identities.stream
  cases nm with
  | none => exact ⟨streams, rfl, by simp⟩
  | some x =>
    simp only [hs, bind_ok]
    cases h : sm x with
    | none => exact ⟨streams, rfl, by simp [h]⟩
    | some s =>
      obtain ⟨s', hp, sv⟩ := success (alloc.vec.Vec.push_spec streams
        ({ operation := op, stream := s } : days_executor.image.StageStream) room)
      exact ⟨s', hp, by simp [streamRows, sv, h]⟩

theorem seededTable_succ {μ : Type} (k : Nat) (st : Nat → Bool) (m : Nat → Option μ) :
    FlowSpec.seededTable (k + 1) st m =
      FlowSpec.seededTable k st m ++ (if st k then (m k).map (k, ·) else none).toList := by
  unfold FlowSpec.seededTable
  rw [List.range_succ, List.filterMap_append]
  congr 1

theorem collStreams_succ (k : Nat) (st : Nat → Bool) (s : Nat → Option Nat) :
    collStreams (k + 1) st s =
      collStreams k st s ++
        (if st k then (s k).map (FlowSpec.Operation.collective k, ·) else none).toList := by
  unfold collStreams
  rw [List.range_succ, List.filterMap_append]
  congr 1

theorem stagedOf_agree {f f' : Nat → Flows} {k : Nat} (h : ∀ j ≤ k, f' j = f j) :
    ∀ j < k, stagedOf f' j = stagedOf f j := by
  intro j hj; unfold stagedOf; rw [h j (by omega), h (j + 1) (by omega)]

theorem seededTable_agree {μ : Type} {k : Nat} {st st' : Nat → Bool} (m : Nat → Option μ)
    (h : ∀ j < k, st' j = st j) : FlowSpec.seededTable k st' m = FlowSpec.seededTable k st m :=
  filterMap_range_congr k _ _ (fun i hi => by simp only [h i hi])

theorem collStreams_agree {k : Nat} {st st' : Nat → Bool} (s : Nat → Option Nat)
    (h : ∀ j < k, st' j = st j) : collStreams k st' s = collStreams k st s :=
  filterMap_range_congr k _ _ (fun i hi => by simp only [h i hi])

theorem usize_to_u64 (x : Usize) : (UScalar.cast .U64 x).val = x.val := by
  rw [UScalar.cast_val_mod_pow_of_inBounds_eq]; have := x.hBounds
  cases System.Platform.numBits_eq <;> simp_all [UScalar.max] <;> omega

theorem collectives_loop_spec {G C : Type} (GI : scenario.compile.entries.Groups G)
    (CI : scenario.compile.identities.Collectives C) (groups : G) (c : C)
    {n : Nat} {key : Nat → scenario.compile.CollectiveKey} {ord : Nat → U64}
    {sm : String → Option U32} {distinct : Nat} (hC : CollectivesOk CI c n key ord sm distinct) :
    ∀ (index : Usize) (flows : Flows) (dups : alloc.vec.Vec U64)
      (seeded : alloc.vec.Vec days_executor.image.SeededCollective)
      (streams : alloc.vec.Vec days_executor.image.StageStream) (f : Nat → Flows)
      (e : scenario.compile.identities.Expanded),
      index.val ≤ n → f index.val = flows → CallsUpTo GI groups key ord f index.val →
      dups.val.length = distinct → (∀ o < distinct, (dups.val[o]!).val = cnt ord index.val o) →
      seededRows seeded = FlowSpec.seededTable index.val (stagedOf f) (fun j => seededOf (key j)) →
      streamRows streams = collStreams index.val (stagedOf f) (collStream key sm) →
      scenario.compile.identities.collectives_loop GI CI groups c flows dups seeded streams index =
        ok (.Ok e) →
      ∃ f' : Nat → Flows, (∀ j ≤ index.val, f' j = f j) ∧ CallsUpTo GI groups key ord f' n ∧
        e.flows = f' n ∧
        seededRows e.seeded = FlowSpec.seededTable n (stagedOf f') (fun j => seededOf (key j)) ∧
        streamRows e.streams = collStreams n (stagedOf f') (collStream key sm) := by
  intro index flows dups seeded streams f e hi hf hcalls hdl hdv hsd hst h
  rw [scenario.compile.identities.collectives_loop.eq_def] at h
  obtain ⟨k, hk, kv⟩ := hC.size
  simp only [hk, bind_ok] at h
  by_cases hl : index < k
  · have hl' : index.val < n := by rw [← kv]; scalar_tac
    simp only [hl, ite_true, hC.key index hl', hC.ordinal index hl', bind_ok, lift] at h
    have hb := hC.bound index.val hl'
    have dmax : distinct ≤ Usize.max := by rw [← hdl]; exact dups.property
    obtain ⟨o, ho⟩ : ∃ o, UScalar.cast .Usize (ord index.val) = o := ⟨_, rfl⟩
    have ov : o.val = (ord index.val).val := ho ▸ u64_cast_usize _ (by omega)
    rw [ho] at h
    have olt : o.val < dups.val.length := by omega
    obtain ⟨dup, hdup, dupv⟩ := success (alloc.vec.Vec.index_usize_spec dups _ olt)
    simp only [alloc.vec.Vec.index_slice_index, hdup, bind_ok] at h
    have dupval : dup.val = cnt ord index.val (ord index.val).val := by
      have h1 := hdv o.val (by omega)
      rw [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem olt, Option.getD_some, ← dupv,
        ov] at h1
      exact h1
    have cle := cnt_le ord index.val (ord index.val).val
    obtain ⟨i2, hi2, i2v⟩ := success (U64.add_spec (x := dup) (y := 1#u64) (by
      have := usize_le_u64 k; have : k.val = n := kv; simp; omega))
    simp only [hi2, bind_ok, alloc.vec.Vec.index_mut_slice_index] at h
    obtain ⟨⟨y, back⟩, hy, -, bv⟩ := success (alloc.vec.Vec.index_mut_usize_spec dups _ olt)
    simp only [hy, bind_ok] at h
    have idv := usize_to_u64 index
    obtain ⟨r, hcall, h⟩ := bind_eq_ok h
    rcases r with val | u
    swap
    · simp [core.result.Result.Insts.CoreOpsTry.branch,
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
          core.convert.FromSame, core.convert.FromSame.from] at h
    · simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at h
      obtain ⟨i1, hi1, i1v⟩ := success (Usize.add_spec (x := index) (y := 1#usize) (by
        have := k.hmax; scalar_tac))
      have i1e : i1.val = index.val + 1 := by simpa using i1v
      let f1 : Nat → Flows := fun j => if j = index.val + 1 then val else f j
      have hagree : ∀ j ≤ index.val, f1 j = f j := by
        intro j hj; simp only [f1]; rw [if_neg (by omega)]
      have hst1 : stagedOf f1 index.val = (val.val.length != flows.val.length) := by
        simp only [stagedOf, f1, if_pos rfl, if_neg (show index.val ≠ index.val + 1 by omega), hf]
      have hcalls1 : CallsUpTo GI groups key ord f1 (index.val + 1) := by
        intro j hj
        by_cases hjl : j < index.val
        · obtain ⟨d, i, dv, iv, hc⟩ := hcalls j hjl
          refine ⟨d, i, dv, iv, ?_⟩
          rw [hagree j (by omega), hagree (j + 1) (by omega)]; exact hc
        · have : j = index.val := by omega
          subst this
          refine ⟨dup, UScalar.cast .U64 index, dupval, idv, ?_⟩
          rw [hagree _ (le_refl _), hf]
          simp only [f1, if_pos rfl]; exact hcall
      have hdl1 : (back i2).val.length = distinct := by rw [bv]; simp [hdl]
      have hdv1 : ∀ o' < distinct, ((back i2).val[o']!).val = cnt ord (index.val + 1) o' := by
        intro o' ho'
        rw [bv, alloc.vec.Vec.set_val_eq, cnt_succ]
        by_cases eo : o.val = o'
        · subst eo
          rw [List.getElem!_eq_getElem?_getD, List.getElem?_set_self olt, Option.getD_some, ov,
            if_pos rfl]
          simp at i2v; rw [i2v, dupval]
        · rw [List.getElem!_eq_getElem?_getD, List.getElem?_set_ne eo,
            ← List.getElem!_eq_getElem?_getD, hdv o' ho', if_neg (by rw [← ov]; exact eo)]
          simp
      have sdlen : seeded.val.length ≤ index.val := by
        have := congrArg List.length hsd
        simp only [seededRows, List.length_map] at this
        rw [this]; exact filterMap_range_length _ _
      have stlen : streams.val.length ≤ index.val := by
        have := congrArg List.length hst
        simp only [streamRows, List.length_map] at this
        rw [this]; exact filterMap_range_length _ _
      have kmax := k.hmax
      by_cases hbn : (alloc.vec.Vec.len val != alloc.vec.Vec.len flows) = true
      · have hbn' : (val.val.length != flows.val.length) = true := by simpa using hbn
        obtain ⟨s2, hs2, sv2⟩ := seeded_row_spec (key index.val) (UScalar.cast .U64 index) seeded
          (by have : k.val = n := kv; scalar_tac)
        obtain ⟨t2, ht2, tv2⟩ := stream_spec CI c sm hC.stream (key index.val).name
          (.Collective (UScalar.cast .U64 index)) streams (by have : k.val = n := kv; scalar_tac)
        simp only [hbn, ite_true, hs2, ht2, bind_ok, uncurry_apply_pair, hi1] at h
        obtain ⟨f', hag', hc', hfl', hsd', hst'⟩ := collectives_loop_spec GI CI groups c hC i1 val
          (back i2) s2 t2 f1 e (by omega) (by rw [i1e]; simp [f1]) (by rw [i1e]; exact hcalls1)
          hdl1 (by rw [i1e]; exact hdv1)
          (by
            rw [sv2, i1e, seededTable_succ, hst1, hbn', if_pos rfl,
              seededTable_agree _ (stagedOf_agree hagree), ← hsd, idv])
          (by
            rw [tv2, i1e, collStreams_succ, hst1, hbn', if_pos rfl,
              collStreams_agree _ (stagedOf_agree hagree), ← hst]
            simp [collStream, opOf, idv])
          h
        exact ⟨f', fun j hj => (hag' j (by omega)).trans (hagree j hj), hc', hfl', hsd', hst'⟩
      · have hbn' : (val.val.length != flows.val.length) = false := by simpa using hbn
        simp only [hbn, Bool.false_eq_true, ite_false, bind_ok, uncurry_apply_pair, hi1] at h
        obtain ⟨f', hag', hc', hfl', hsd', hst'⟩ := collectives_loop_spec GI CI groups c hC i1 val
          (back i2) seeded streams f1 e (by omega) (by rw [i1e]; simp [f1])
          (by rw [i1e]; exact hcalls1) hdl1 (by rw [i1e]; exact hdv1)
          (by
            rw [i1e, seededTable_succ, hst1, hbn',
              seededTable_agree _ (stagedOf_agree hagree), ← hsd]
            simp)
          (by
            rw [i1e, collStreams_succ, hst1, hbn',
              collStreams_agree _ (stagedOf_agree hagree), ← hst]
            simp)
          h
        exact ⟨f', fun j hj => (hag' j (by omega)).trans (hagree j hj), hc', hfl', hsd', hst'⟩
  · have hend : index.val = n := by
      have : ¬ index.val < k.val := by scalar_tac
      omega
    simp only [hl, ite_false] at h
    have he : e = { flows, seeded, streams } := by
      simp only [ok.injEq, core.result.Result.Ok.injEq] at h; exact h.symm
    subst he
    refine ⟨f, fun _ _ => rfl, hend ▸ hcalls, by simp [← hf, hend], ?_, ?_⟩
    · rw [← hend]; exact hsd
    · rw [← hend]; exact hst
termination_by index => n - index.val
decreasing_by all_goals (simp_wf; omega)

/-- The compute loop's calls up to `k`: compute group `j` is expanded from `g j` to `g (j + 1)`
with identity `j`. -/
def ComputeCalls {G : Type} (GI : scenario.compile.entries.Groups G) (groups : G)
    (computes : Slice scenario.compile.ComputeKey) (g : Nat → Flows) (k : Nat) : Prop :=
  ∀ j < k, ∃ ck i, computes.val[j]? = some ck ∧ i.val = j ∧
    scenario.compile.entries.compute GI (g j) groups ck i = ok (.Ok (g (j + 1)))

/-- Compute group `j`'s stream other than 0, by its name. -/
def compStream (computes : Slice scenario.compile.ComputeKey) (sm : String → Option U32)
    (j : Nat) : Option Nat :=
  (computes.val[j]?).bind fun ck => (sm ck.name).map (·.val)

/-- The compute rows of the stream table, among the first `k`. -/
def compStreams (k : Nat) (s : Nat → Option Nat) : List (FlowSpec.Operation × Nat) :=
  (List.range k).filterMap fun j => (s j).map (FlowSpec.Operation.compute j, ·)

theorem compStreams_succ (k : Nat) (s : Nat → Option Nat) :
    compStreams (k + 1) s = compStreams k s ++ ((s k).map (FlowSpec.Operation.compute k, ·)).toList := by
  unfold compStreams
  rw [List.range_succ, List.filterMap_append]
  congr 1

theorem computes_loop_spec {G C : Type} (GI : scenario.compile.entries.Groups G)
    (CI : scenario.compile.identities.Collectives C) (groups : G) (c : C)
    (sm : String → Option U32) (hs : ∀ nm, CI.stream c nm = ok (sm nm))
    (computes : Slice scenario.compile.ComputeKey) (base : List (FlowSpec.Operation × Nat))
    (hroom : base.length + computes.val.length ≤ Usize.max) :
    ∀ (index : Usize) (ex : scenario.compile.identities.Expanded) (g : Nat → Flows)
      (e : scenario.compile.identities.Expanded),
      index.val ≤ computes.val.length → g index.val = ex.flows →
      ComputeCalls GI groups computes g index.val →
      streamRows ex.streams = base ++ compStreams index.val (compStream computes sm) →
      scenario.compile.identities.computes_loop GI CI groups c computes ex index = ok (.Ok e) →
      ∃ g' : Nat → Flows, (∀ j ≤ index.val, g' j = g j) ∧
        ComputeCalls GI groups computes g' computes.val.length ∧
        e.flows = g' computes.val.length ∧ e.seeded = ex.seeded ∧
        streamRows e.streams = base ++ compStreams computes.val.length (compStream computes sm) := by
  intro index ex g e hi hg hcalls hst h
  rw [scenario.compile.identities.computes_loop.eq_def] at h
  by_cases hl : index < Slice.len computes
  · have hl' : index.val < computes.val.length := by simpa [Slice.len] using hl
    simp only [hl, ite_true] at h
    obtain ⟨ck, hck, ckv⟩ := success (Slice.index_usize_spec computes index (by
      simp [Slice.length]; omega))
    simp only [hck, bind_ok, lift] at h
    have idv := usize_to_u64 index
    obtain ⟨r, hcall, h⟩ := bind_eq_ok h
    rcases r with val | u
    swap
    · simp at h
    · simp only [hs, bind_ok] at h
      obtain ⟨i1, hi1, i1v⟩ := success (Usize.add_spec (x := index) (y := 1#usize) (by
        have := computes.property; scalar_tac))
      have i1e : i1.val = index.val + 1 := by simpa using i1v
      let g1 : Nat → Flows := fun j => if j = index.val + 1 then val else g j
      have hagree : ∀ j ≤ index.val, g1 j = g j := by
        intro j hj; simp only [g1]; rw [if_neg (by omega)]
      have hcalls1 : ComputeCalls GI groups computes g1 (index.val + 1) := by
        intro j hj
        by_cases hjl : j < index.val
        · obtain ⟨ck', i, h1, iv, hc⟩ := hcalls j hjl
          refine ⟨ck', i, h1, iv, ?_⟩
          rw [hagree j (by omega), hagree (j + 1) (by omega)]; exact hc
        · have : j = index.val := by omega
          subst this
          refine ⟨ck, UScalar.cast .U64 index, by rw [ckv]; simp [List.getElem?_eq_getElem hl'],
            idv, ?_⟩
          rw [hagree _ (le_refl _), hg]
          simp only [g1, if_pos rfl]; exact hcall
      have stlen : ex.streams.val.length ≤ base.length + index.val := by
        have := congrArg List.length hst
        simp only [streamRows, List.length_map, List.length_append] at this
        rw [this]; have := filterMap_range_length index.val
          (fun j => (compStream computes sm j).map (FlowSpec.Operation.compute j, ·))
        unfold compStreams; omega
      have hcs : compStream computes sm index.val = (sm ck.name).map (·.val) := by
        unfold compStream; rw [ckv]; simp [List.getElem?_eq_getElem hl']
      cases hsm : sm ck.name with
      | none =>
        simp only [hsm, bind_ok, hi1] at h
        obtain ⟨g', hag', hc', hfl', hsd', hst'⟩ := computes_loop_spec GI CI groups c sm hs computes
          base hroom i1 _ g1 e (by omega) (by rw [i1e]; simp [g1]) (by rw [i1e]; exact hcalls1)
          (by rw [i1e, compStreams_succ, hcs, hsm, ← List.append_assoc, ← hst]; simp) h
        exact ⟨g', fun j hj => (hag' j (by omega)).trans (hagree j hj), hc', hfl', hsd', hst'⟩
      | some s =>
        simp only [hsm, bind_ok, lift] at h
        obtain ⟨v, hv, vv⟩ := success (alloc.vec.Vec.push_spec ex.streams
          ({ operation := .Compute (UScalar.cast .U64 index), stream := s } :
            days_executor.image.StageStream) (by omega))
        simp only [hv, bind_ok, hi1] at h
        obtain ⟨g', hag', hc', hfl', hsd', hst'⟩ := computes_loop_spec GI CI groups c sm hs computes
          base hroom i1 _ g1 e (by omega) (by rw [i1e]; simp [g1]) (by rw [i1e]; exact hcalls1)
          (by
            rw [i1e, compStreams_succ, hcs, hsm, ← List.append_assoc, ← hst]
            simp [streamRows, vv, opOf, idv])
          h
        exact ⟨g', fun j hj => (hag' j (by omega)).trans (hagree j hj), hc', hfl', hsd', hst'⟩
  · have hend : index.val = computes.val.length := by
      have : ¬ index.val < computes.val.length := by simpa [Slice.len] using hl
      omega
    simp only [hl, ite_false] at h
    have he : e = ex := by
      simp only [ok.injEq, core.result.Result.Ok.injEq] at h; exact h.symm
    subst he
    exact ⟨g, fun _ _ => rfl, hend ▸ hcalls, by rw [← hend, hg], rfl, by rw [← hend]; exact hst⟩
termination_by index => computes.val.length - index.val
decreasing_by all_goals (simp_wf; omega)

/-- **Identities and the image's tables.** If `expand` returns its stages and tables, then: with
flow tables `f 0 = flows, …, f n`, collective `j` (in key order) was expanded from `f j` to
`f (j + 1)` with its ordinal, the specification's duplicate ordinal and identity `j`, also when
it appended nothing; with `g 0 = f n, …, g m`, compute group `j` was expanded from `g j` to
`g (j + 1)` with identity `j`; the flows are `g m`; the seeded table lists exactly the seeded
collectives with stages and the stream table exactly the groups with stages on a stream other
than 0, collectives first, each ascending by identity (`FlowSpec.seededTable`,
`FlowSpec.streamTable`). The duplicate counter and every cast stay in range. -/
theorem expand_spec {G C : Type} (GI : scenario.compile.entries.Groups G)
    (CI : scenario.compile.identities.Collectives C) (groups : G) (c : C)
    {n : Nat} {key : Nat → scenario.compile.CollectiveKey} {ord : Nat → U64}
    {sm : String → Option U32} {distinct : Nat} (hC : CollectivesOk CI c n key ord sm distinct)
    (computes : Slice scenario.compile.ComputeKey) (flows : Flows) (dist : Usize)
    (hd : dist.val = distinct) (hroom : n + computes.val.length ≤ Usize.max)
    (e : scenario.compile.identities.Expanded)
    (h : scenario.compile.identities.expand GI CI groups c computes (flows, dist) = ok (.Ok e)) :
    ∃ f g : Nat → Flows, f 0 = flows ∧
      (∀ j < n, ∃ d i : U64,
        d.val = FlowSpec.duplicate ((List.range n).map (fun i => (ord i).val)) j ∧ i.val = j ∧
        scenario.compile.identities.collective GI groups (f j) (key j) (ord j, d, i) =
          ok (.Ok (f (j + 1)))) ∧
      g 0 = f n ∧ ComputeCalls GI groups computes g computes.val.length ∧
      e.flows = g computes.val.length ∧
      seededRows e.seeded = FlowSpec.seededTable n (stagedOf f) (fun j => seededOf (key j)) ∧
      streamRows e.streams = FlowSpec.streamTable n (stagedOf f) (collStream key sm)
        computes.val.length (compStream computes sm) := by
  unfold scenario.compile.identities.expand at h
  obtain ⟨v, hv, vv, -⟩ := success (alloc.vec.from_elem_global_spec core.clone.CloneU64 0#u64 dist
    (by rfl))
  simp only [hv, bind_ok, uncurry_apply_pair] at h
  obtain ⟨r, hr, h⟩ := bind_eq_ok h
  rcases r with ex | u
  swap
  · simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame, core.convert.FromSame.from] at h
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at h
  obtain ⟨f, hf0, hcalls, hfl, hsd, hst⟩ := collectives_loop_spec GI CI groups c hC 0#usize flows v
    (alloc.vec.Vec.new _) (alloc.vec.Vec.new _) (fun _ => flows) ex (by simp) rfl
    (fun j hj => by simp at hj) (by rw [vv]; simp [hd])
    (fun o ho => by
      rw [vv]; simp [cnt, List.getElem!_eq_getElem?_getD, List.getElem?_replicate, hd ▸ ho])
    (by simp [seededRows, FlowSpec.seededTable, alloc.vec.Vec.new])
    (by simp [streamRows, collStreams, alloc.vec.Vec.new]) hr
  have clen : (collStreams n (stagedOf f) (collStream key sm)).length ≤ n :=
    filterMap_range_length _ _
  obtain ⟨g, hg0, hc, hgfl, hgsd, hgst⟩ := computes_loop_spec GI CI groups c sm hC.stream computes
    (collStreams n (stagedOf f) (collStream key sm)) (by omega) 0#usize ex (fun _ => ex.flows) e
    (by simp) rfl (fun j hj => by simp at hj) (by rw [hst]; simp [compStreams]) h
  refine ⟨f, g, hf0 0 (le_refl _), fun j hj => ?_, by rw [hg0 0 (le_refl _), hfl], hc, hgfl,
    by rw [hgsd]; exact hsd, by rw [hgst]; rfl⟩
  obtain ⟨d, i, dv, iv, hcall⟩ := hcalls j hj
  exact ⟨d, i, by rw [dv, duplicate_eq ord n j hj], iv, hcall⟩

/-- **One collective's call.** `identities::collective` appends nothing to a one-rank or
zero-byte collective, refuses more than `u32::MAX` ranks, and otherwise is `stages::expand` with
the stamp `(ordinal, duplicate ordinal, identity, rank count)`, the ordinal's layout and the roots'
entries (`RootsOf`, whose waits `roots_entries` proves), mapping a join overflow to `Join`. -/
theorem collective_call_spec {G : Type} (GI : scenario.compile.entries.Groups G) (groups : G)
    (flows : Flows) (key : scenario.compile.CollectiveKey) (o d i S : U64)
    (hS : scenario.compile.stages.total_bytes key = ok S)
    (R : scenario.compile.entries.AfterRanks)
    (hR : scenario.compile.entries.ranks GI groups key.after (alloc.vec.Vec.deref key.sources) = ok R)
    (k' : scenario.compile.CollectiveKey) (layout : scenario.compile.stages.CollectiveLayout)
    (hL : GI.collective groups o = ok (k', layout)) :
    scenario.compile.identities.collective GI groups flows key (o, d, i) =
      if key.flow_count.val ≤ 1 ∨ S.val = 0 then ok (core.result.Result.Ok flows)
      else if U32.max < key.flow_count.val then
        ok (core.result.Result.Err scenario.compile.identities.Unexpanded.GroupSize)
      else Aeneas.Std.bind (scenario.compile.stages.expand
          (scenario.compile.entries.Entries.Insts.DaysScenarioCompileStagesEntriesOverflow GI) flows
          (key, layout, (⟨o, d, i, UScalar.cast .U32 key.flow_count⟩ :
            scenario.compile.stages.Stamp))
          (RootsOf groups key R)) (fun r => match r with
        | core.result.Result.Ok f => ok (core.result.Result.Ok f)
        | core.result.Result.Err _ =>
          ok (core.result.Result.Err scenario.compile.identities.Unexpanded.Join)) := by
  unfold scenario.compile.identities.collective RootsOf
  have m64 : (UScalar.cast .U64 core.num.U32.MAX).val = U32.max := by
    rw [UScalar.cast_val_mod_pow_of_inBounds_eq] <;> simp [core.num.U32.MAX, U32.max_eq] <;> decide
  by_cases h1 : key.flow_count.val ≤ 1
  · have : key.flow_count ≤ 1#u64 := by scalar_tac
    simp [this, h1]
  · have : ¬ key.flow_count ≤ 1#u64 := by scalar_tac
    simp only [this, ite_false, hS, bind_ok, h1, false_or]
    by_cases h0 : S.val = 0
    · have : S = 0#u64 := by scalar_tac
      simp [this]
    · have : ¬ S = 0#u64 := fun e => h0 (by rw [e]; rfl)
      simp only [this, ite_false, h0, hR, bind_ok, lift]
      by_cases hg : U32.max < key.flow_count.val
      · have : key.flow_count > UScalar.cast .U64 core.num.U32.MAX := by scalar_tac
        simp [this, hg]
      · have : ¬ key.flow_count > UScalar.cast .U64 core.num.U32.MAX := by scalar_tac
        simp only [this, ite_false, hg, hL, bind_ok, uncurry_apply_pair]
        rfl

end CollectiveProof
