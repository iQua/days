import Proof.Collective.Stage
import Proof.AllToAll.Walk

/-! The expansion of one collective into its stage flows: every ring stage by phase, channel, rank
and step, every all-to-all pair, and the send/recv. -/

namespace CollectiveProof

open Aeneas Aeneas.Std Result Protocols RustEndpoints CollectiveSpec

/-! ## The spec's ring stages, field by field -/

section Spec

variable (C : Collective) (i k r s : Nat)

/-- The phase of ring phase number `i`. -/
def phaseAt : Phase := C.algorithm.phases.getD i .allGather

theorem ringStage_pos : (ringStage C i k r s).pos = ⟨phaseAt C i, k, r, s⟩ := rfl

theorem ringStage_target : (ringStage C i k r s).target = next (C.rings.getD k []) C.n r := rfl

theorem ringStage_chunk : ((ringStage C i k r s).offset, (ringStage C i k r s).bytes) =
    slice C k (owner (C.rings.getD k []) C.n C.algorithm (phaseAt C i) r s) := rfl

/-- A later step waits for its own previous step and the previous rank's, which forwarded the
same block. -/
theorem ringStage_later (h : 1 < s) : (ringStage C i k r s).waits =
    .previous ⟨phaseAt C i, k, r, s - 1⟩ ⟨phaseAt C i, k, prev (C.rings.getD k []) C.n r, s - 1⟩
      (ringStage C i k r s).bytes := by
  obtain ⟨t, rfl⟩ : ∃ t, s = t + 2 := ⟨s - 2, by omega⟩
  simp only [ringStage, show 1 < t + 2 from h, ↓reduceIte, show t + 2 - 1 = t + 1 by omega]
  rfl

/-- The first step of an all-reduce's all-gather waits for the last reduce-scatter step. -/
theorem ringStage_boundary (hC : C.algorithm = .allReduce) (hn : 2 ≤ C.n) :
    (ringStage C 1 k r 1).waits =
      .previous ⟨.reduceScatter, k, r, C.n - 1⟩
        ⟨.reduceScatter, k, prev (C.rings.getD k []) C.n r, C.n - 1⟩ (ringStage C 1 k r 1).bytes := by
  simp only [ringStage, hC, Algorithm.phases, lt_irrefl, ↓reduceIte, Nat.lt_irrefl,
    show (0 : Nat) < 1 from Nat.one_pos]
  rfl

theorem ringStage_entry : (ringStage C 0 k r 1).waits = .entry := by
  simp [ringStage]

end Spec

end CollectiveProof

namespace CollectiveProof

open Aeneas Aeneas.Std Result Protocols RustEndpoints CollectiveSpec

theorem vec_index_u64 (v : alloc.vec.Vec U64) (i : Usize) (h : i.val < v.length) :
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice U64) v i = ok v.val[i.val]! := by
  simp [alloc.vec.Vec.index, core.slice.index.Usize.index, Slice.index_usize, alloc.vec.Vec.val,
    List.getElem?_eq_getElem (show i.val < v.slice.val.length from h)]

theorem vec_index_usize_u64 (v : alloc.vec.Vec U64) (i : Usize) (h : i.val < v.length) :
    v.index_usize i = ok v.val[i.val]! := by
  obtain ⟨x, hx, xv⟩ := success (alloc.vec.Vec.index_usize_spec v i h)
  rw [hx, xv]
  simp [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem (show i.val < v.val.length from h)]

theorem channels_spec (semantic : Key) :
    ∃ sl, scenario.compile.CollectiveKey.channels semantic = ok sl ∧
      (sl.val = [] ↔ channelsOf semantic = []) := by
  obtain ⟨sl, hsl, hv⟩ := channels_view semantic
  exact ⟨sl, hsl, by rw [← hv]; simp⟩

/-- `stage` builds the flow that encodes a spec stage from its words. -/
theorem stage_spec (semantic : Key) (S : U64) (hS : semantic.traffic.termination = .Bytes S)
    (pairs : List Nat) (stamp : Stamp) (st : Stage) (pos : scenario.compile.CollectiveStagePosition)
    (target off b : U64) (w : Waits) (hpos : PosIs pos st.pos) (hoff : off.val = st.offset)
    (hb : b.val = st.bytes) (htarget : target = semantic.sources.val[st.target]!)
    (hrank : st.pos.rank < semantic.sources.length) :
    ∃ f, scenario.compile.stages.stage semantic stamp pos target (off, b) w = ok f ∧
      Encodes semantic S (specOf semantic S.val pairs) stamp st w f := by
  obtain ⟨sl, hsl, hempty⟩ := channels_spec semantic
  have hr : (UScalar.cast .Usize pos.rank).val = st.pos.rank := by
    rw [U32.cast_Usize_val_eq]; exact hpos.2.2.1
  have hidx := vec_index_usize_u64 semantic.sources (UScalar.cast .Usize pos.rank)
    (by rw [hr]; exact hrank)
  rw [hr] at hidx
  have htot : ∀ a, scenario.compile.stages.total_bytes { semantic with algorithm := a } = ok S :=
    fun a => total_bytes_eq _ S hS
  obtain ⟨l, i, w2⟩ := w
  refine ⟨_, ?_, pos, off, b, hpos, hoff, hb, rfl⟩
  cases ha : semantic.algorithm <;>
    simp [scenario.compile.stages.stage, scenario.compile.stages.Stamp.message,
      scenario.compile.stages.Stamp.key, scenario.compile.StageKey.flow_key, ha, hsl, hempty, hidx, htot, htarget, specOf,
      Collective.pattern, algOf, policyOf, lift] <;>
    by_cases hc : channelsOf semantic = [] <;> simp [hc]

/-- The premises every expansion lemma shares: byte termination, the stamped group size, the
documented limits of `2^31` ranks and channels, one source per rank, a layout that agrees with the
spec and at least one byte per message. -/
structure Ready (semantic : Key) (layout : Layout) (stamp : Stamp) (S : U64) (pairs : List Nat) :
    Prop where
  standard : (algOf semantic.algorithm).standard = true
  bytes : semantic.traffic.termination = .Bytes S
  size : stamp.group_size.val = semantic.flow_count.val
  small : semantic.flow_count.val ≤ 2 ^ 31
  narrow : (specOf semantic S.val pairs).c ≤ 2 ^ 31
  sources : semantic.sources.length = semantic.flow_count.val
  agrees : Agrees layout (specOf semantic S.val pairs)
  message : 1 < semantic.flow_count.val → 0 < message (specOf semantic S.val pairs)

theorem ring_phase_spec (a : days_executor.image.CollectiveAlgorithm) (i : U32)
    (hi : i.val < (algOf a).phases.length) :
    scenario.compile.stages.ring_phase a i = ok (phaseOf ((algOf a).phases.getD i.val .allGather)) := by
  cases a <;> simp [algOf, Algorithm.phases] at hi <;>
    simp [scenario.compile.stages.ring_phase, algOf, Algorithm.phases, phaseOf, hi]
  · by_cases h0 : i = 0#u32
    · subst h0; simp
    · have : i.val = 1 := by
        have : i.val ≠ 0 := by intro h; apply h0; exact UScalar.eq_of_val_eq (by simpa using h)
        omega
      simp [h0, this]

theorem key_spec (stamp : Stamp) (ph : days_executor.image.CollectivePhase) (k : Usize) (r s : U32)
    (hk : k.val < 2 ^ 32) :
    ∃ key, scenario.compile.stages.key stamp ph k r s = ok key ∧
      key = .Collective stamp.collective stamp.duplicate_ordinal
        (.Message { phase := ph, channel := UScalar.cast .U32 k, rank := r, step := s }) ∧
      (UScalar.cast .U32 k).val = k.val := by
  refine ⟨_, by simp [scenario.compile.stages.key, scenario.compile.stages.Stamp.message,
    scenario.compile.stages.Stamp.key, lift], rfl, ?_⟩
  rw [UScalar.cast_val_mod_pow_of_inBounds_eq]; simpa using hk

end CollectiveProof

namespace CollectiveProof

open Aeneas Aeneas.Std Result Protocols RustEndpoints CollectiveSpec

private theorem u32_max : U32.max = 4294967295 := U32.max_eq

theorem push_spec (v : alloc.vec.Vec Flow) (x : Flow) (h : v.val.length < Usize.max) :
    ∃ v1, alloc.vec.Vec.push v x = ok v1 ∧ v1.val = v.val ++ [x] :=
  success (alloc.vec.Vec.push_spec v x h)

section Ring

variable {E : Type} {semantic : Key} {layout : Layout} {stamp : Stamp} {S : U64}
  {pairs : List Nat} {ent : Nat → core.result.Result Waits E}

/-- Steps `step … n − 1` of rank `r` on channel `k` in ring phase `i`. -/
theorem later_loop (hR : Ready semantic layout stamp S pairs)
    (i : Nat) (hi : i < (algOf semantic.algorithm).phases.length)
    (k : Usize) (hk : k.val < (specOf semantic S.val pairs).c) (r : U32)
    (hr : r.val < semantic.flow_count.val)
    (previous : U32)
    (hprev : previous.val = prev ((specOf semantic S.val pairs).rings.getD k.val [])
      semantic.flow_count.val r.val)
    (target : U64)
    (htarget : target = semantic.sources.val[next ((specOf semantic S.val pairs).rings.getD k.val [])
      semantic.flow_count.val r.val]!) :
    ∀ (step : U32) (flows : alloc.vec.Vec Flow), 2 ≤ step.val → step.val ≤ semantic.flow_count.val →
      flows.val.length + (semantic.flow_count.val - step.val) ≤ Usize.max →
      ∃ out, scenario.compile.stages.later_steps_loop flows semantic layout stamp.collective
          stamp.duplicate_ordinal stamp.collective_id stamp.group_size
          (phaseOf (phaseAt (specOf semantic S.val pairs) i)) k r previous target stamp.group_size
          step = ok out ∧
        Runs semantic S (specOf semantic S.val pairs) stamp ent
          ((List.range' step.val (semantic.flow_count.val - step.val)).map
            (ringStage (specOf semantic S.val pairs) i k.val r.val)) flows.val (.Ok out.val) := by
  intro step flows h2 hle hcap
  set C := specOf semantic S.val pairs with hC
  set n := semantic.flow_count.val
  have hsz := hR.size
  by_cases hs : step.val < n
  · have lt : step < stamp.group_size := by
      have : step.val < stamp.group_size.val := by rw [hsz]; exact hs
      scalar_tac
    have hph : phaseAt C i ∈ (algOf semantic.algorithm).phases := by
      simp only [phaseAt, C, specOf]; rw [List.getD_eq_getElem _ _ hi]; exact List.getElem_mem _
    have scast : (UScalar.cast .U64 step).val = step.val := U32.cast_U64_val_eq step
    obtain ⟨off, b, hchunk, hob⟩ := ring_chunk_spec hR.bytes hR.agrees hR.small (phaseAt C i) hph
      k hk r (UScalar.cast .U64 step) hr (by rw [scast]; omega) (by rw [scast]; exact hs) hR.message
    rw [scast] at hob
    obtain ⟨i4, hi4, i4v, _⟩ := success (U32.sub_spec (x := step) (y := 1#u32) (by simp; omega))
    have narrow : C.c ≤ 2 ^ 31 := hR.narrow
    have kbig : k.val < 2 ^ 32 := by omega
    obtain ⟨sk, hsk, skv, kc⟩ := key_spec stamp (phaseOf (phaseAt C i)) k r i4 kbig
    obtain ⟨sk1, hsk1, sk1v, _⟩ := key_spec stamp (phaseOf (phaseAt C i)) k previous i4 kbig
    have hst : ((ringStage C i k.val r.val step.val).offset,
        (ringStage C i k.val r.val step.val).bytes) = (off.val, b.val) :=
      (ringStage_chunk C i k.val r.val step.val).trans hob.symm
    obtain ⟨f, hf, henc⟩ := stage_spec semantic S hR.bytes pairs stamp
      (ringStage C i k.val r.val step.val)
      ⟨phaseOf (phaseAt C i), UScalar.cast .U32 k, r, step⟩ target off b
      (.One sk, .One sk1, b)
      ⟨rfl, kc, rfl, rfl⟩ (by simp at hst; exact hst.1.symm) (by simp at hst; exact hst.2.symm)
      htarget (by rw [hR.sources]; exact hr)
    obtain ⟨flows1, hpush, pv⟩ := push_spec flows f (by omega)
    obtain ⟨step1, hstep1, s1v⟩ := success (U32.add_spec (x := step) (y := 1#u32) (by
      simp; rw [u32_max]; have := hR.small; omega))
    obtain ⟨out, hout, hrun⟩ := later_loop hR i hi k hk r hr previous hprev target htarget step1
      flows1 (by simp at s1v; omega) (by simp at s1v; omega) (by rw [pv]; simp at s1v ⊢; omega)
    refine ⟨out, ?_, ?_⟩
    · rw [scenario.compile.stages.later_steps_loop.eq_def]
      have eta : scenario.compile.stages.Stamp.mk stamp.collective stamp.duplicate_ordinal
          stamp.collective_id stamp.group_size = stamp := rfl
      simp only [lt, ↓reduceIte, lift, bind_ok, hchunk, hi4, hsk, hsk1, eta]
      simp [hf, hpush, hstep1]
      exact hout
    · rw [show n - step.val = (n - (step.val + 1)) + 1 by omega, List.range'_succ, List.map_cons]
      simp at s1v
      rw [s1v] at hrun
      refine .push _ _ _ _ f _ ?_ henc (by rw [← pv]; exact hrun)
      rw [WaitsAre, ringStage_later C i k.val r.val step.val (by omega)]
      refine ⟨sk, sk1, rfl, rfl, ⟨_, skv, rfl, kc, rfl, ?_⟩, ⟨_, sk1v, rfl, kc, hprev, ?_⟩, ?_⟩
      · simp at i4v; omega
      · simp at i4v; omega
      · simp at hst; exact hst.2.symm
  · have heq : step.val = n := by omega
    have nlt : ¬ step < stamp.group_size := by
      have : ¬ step.val < stamp.group_size.val := by rw [hsz]; omega
      scalar_tac
    refine ⟨flows, ?_, ?_⟩
    · rw [scenario.compile.stages.later_steps_loop.eq_def]; simp [nlt]
    · rw [heq, Nat.sub_self]; exact .nil _
termination_by step => semantic.flow_count.val - step.val
decreasing_by all_goals (simp at s1v; omega)

theorem later_spec (hR : Ready semantic layout stamp S pairs)
    (i : Nat) (hi : i < (algOf semantic.algorithm).phases.length)
    (k : Usize) (hk : k.val < (specOf semantic S.val pairs).c) (r : U32)
    (hr : r.val < semantic.flow_count.val) (previous : U32)
    (hprev : previous.val = prev ((specOf semantic S.val pairs).rings.getD k.val [])
      semantic.flow_count.val r.val)
    (target : U64)
    (htarget : target = semantic.sources.val[next ((specOf semantic S.val pairs).rings.getD k.val [])
      semantic.flow_count.val r.val]!)
    (flows : alloc.vec.Vec Flow) (h2 : 2 ≤ semantic.flow_count.val)
    (hcap : flows.val.length + (semantic.flow_count.val - 2) ≤ Usize.max) :
    ∃ out, scenario.compile.stages.later_steps flows (semantic, layout, stamp)
        (phaseOf (phaseAt (specOf semantic S.val pairs) i), k, r) (previous, target) = ok out ∧
      Runs semantic S (specOf semantic S.val pairs) stamp ent
        ((List.range' 2 (semantic.flow_count.val - 2)).map
          (ringStage (specOf semantic S.val pairs) i k.val r.val)) flows.val (.Ok out.val) := by
  obtain ⟨out, hout, hrun⟩ := later_loop (ent := ent) hR i hi k hk r hr previous hprev target htarget
    2#u32 flows (by simp) (by simp; omega) (by simpa using hcap)
  exact ⟨out, by simpa [scenario.compile.stages.later_steps] using hout, by simpa using hrun⟩

/-- All steps of rank `r` on channel `k` in ring phase `i`. -/
theorem ring_steps_spec {T1 : Type} (EntriesInst : scenario.compile.stages.Entries T1 E)
    (entries : T1) (hE : ∀ r : U32, r.val < semantic.flow_count.val → EntriesInst.entry entries r = ok (ent r.val))
    (hR : Ready semantic layout stamp S pairs) (h2 : 2 ≤ semantic.flow_count.val)
    (i : U32) (hi : i.val < (algOf semantic.algorithm).phases.length)
    (k : Usize) (hk : k.val < (specOf semantic S.val pairs).c) (r : U32)
    (hr : r.val < semantic.flow_count.val) (flows : alloc.vec.Vec Flow)
    (hcap : flows.val.length + (semantic.flow_count.val - 1) ≤ Usize.max) :
    ∃ res, scenario.compile.stages.ring_steps EntriesInst flows (semantic, layout, stamp) entries
        (i, k, r) = ok res ∧
      Runs semantic S (specOf semantic S.val pairs) stamp ent
        ((List.range' 1 (semantic.flow_count.val - 1)).map
          (ringStage (specOf semantic S.val pairs) i.val k.val r.val)) flows.val (vals res) := by
  set C := specOf semantic S.val pairs with hC
  set n := semantic.flow_count.val
  have hsz := hR.size
  have narrow : C.c ≤ 2 ^ 31 := hR.narrow
  have kbig : k.val < 2 ^ 32 := by omega
  have ho := hR.agrees.orders k.val hk
  have hc := hR.agrees.rings k hk
  have hn : stamp.group_size.val ≤ 2 ^ 31 := by rw [hsz]; exact hR.small
  rw [show n = stamp.group_size.val from hsz.symm] at hr
  obtain ⟨prv, hprv, prvv⟩ := previous_spec (n := stamp.group_size) (by rw [hsz]; exact hc)
    (by rw [hsz]; exact ho) hn hr
  obtain ⟨nxt, hnxt, nxtv⟩ := next_spec (n := stamp.group_size) (by rw [hsz]; exact hc)
    (by rw [hsz]; exact ho) hn hr
  rw [hsz] at hr prvv nxtv
  have nlt : nxt.val < n := by rw [nxtv]; exact next_lt ho hr
  have ncast : (UScalar.cast .Usize nxt).val = nxt.val := U32.cast_Usize_val_eq nxt
  have hidx := vec_index_usize_u64 semantic.sources (UScalar.cast .Usize nxt)
    (by rw [ncast, hR.sources]; exact nlt)
  rw [ncast, nxtv] at hidx
  obtain ⟨tgt, htgt⟩ : ∃ t, t = semantic.sources.val[next (C.rings.getD k.val []) n r.val]! :=
    ⟨_, rfl⟩
  rw [← htgt] at hidx
  have one : (1#u32 : U32) < stamp.group_size := by
    have : 1 < stamp.group_size.val := by rw [hsz]; omega
    scalar_tac
  have hph : phaseAt C i.val ∈ (algOf semantic.algorithm).phases := by
    simp only [phaseAt, C, specOf]; rw [List.getD_eq_getElem _ _ hi]; exact List.getElem_mem _
  obtain ⟨off, b, hchunk, hob⟩ := ring_chunk_spec hR.bytes hR.agrees hR.small (phaseAt C i.val) hph
    k hk r 1#u64 hr (by simp) (by simp; omega) hR.message
  have hob' : (off.val, b.val) =
      slice C k.val (owner (C.rings.getD k.val []) C.n C.algorithm (phaseAt C i.val) r.val 1) := hob
  have hst : ((ringStage C i.val k.val r.val 1).offset, (ringStage C i.val k.val r.val 1).bytes) =
      (off.val, b.val) := (ringStage_chunk C i.val k.val r.val 1).trans hob'.symm
  have hrange : List.range' 1 (n - 1) = 1 :: List.range' 2 (n - 2) := by
    rw [show n - 1 = (n - 2) + 1 by omega, List.range'_succ]
  rw [hrange, List.map_cons]
  have hphase : scenario.compile.stages.ring_phase semantic.algorithm i =
      ok (phaseOf (phaseAt C i.val)) := ring_phase_spec semantic.algorithm i hi
  have one' : 1 < stamp.group_size.val := by rw [hsz]; omega
  have eta : scenario.compile.stages.Stamp.mk stamp.collective stamp.duplicate_ordinal
      stamp.collective_id stamp.group_size = stamp := rfl
  obtain ⟨kc, hkc⟩ : ∃ kc : U32, UScalar.cast .U32 k = kc := ⟨_, rfl⟩
  have kcv : kc.val = k.val := by
    rw [← hkc, UScalar.cast_val_mod_pow_of_inBounds_eq]; simpa using kbig
  by_cases hi0 : i > 0#u32
  · -- An all-reduce's all-gather: step one waits for the last reduce-scatter step.
    have hall : semantic.algorithm = .RingAllReduce := by
      have : 0 < i.val := by scalar_tac
      cases ha : semantic.algorithm <;> simp [ha, algOf, Algorithm.phases] at hi ⊢ <;> omega
    have i1 : i.val = 1 := by
      have : 0 < i.val := by scalar_tac
      simp [hall, algOf, Algorithm.phases] at hi; omega
    have hCa : C.algorithm = .allReduce := by simp [C, specOf, hall, algOf]
    obtain ⟨i2, hi2, i2v, _⟩ := success (U32.sub_spec (x := i) (y := 1#u32) (by simp; omega))
    have h20 : i2 = 0#u32 := by apply UScalar.eq_of_val_eq; simp at i2v ⊢; omega
    obtain ⟨i3, hi3, i3v, _⟩ := success (U32.sub_spec (x := stamp.group_size) (y := 1#u32)
      (by simp; omega))
    have hfirst : scenario.compile.stages.ring_phase semantic.algorithm 0#u32 =
        ok (phaseOf (phaseAt C 0)) :=
      ring_phase_spec semantic.algorithm 0#u32 (by simp [hall, algOf, Algorithm.phases])
    have hi0' : 0 < i.val := by scalar_tac
    obtain ⟨sk, hsk, skv, kc1⟩ := key_spec stamp (phaseOf (phaseAt C 0)) k r i3 kbig
    obtain ⟨sk1, hsk1, sk1v, kc2⟩ := key_spec stamp (phaseOf (phaseAt C 0)) k prv i3 kbig
    obtain ⟨f, hf, henc⟩ := stage_spec semantic S hR.bytes pairs stamp
      (ringStage C i.val k.val r.val 1) ⟨phaseOf (phaseAt C i.val), kc, r, 1#u32⟩ tgt off b
      (.One sk, .One sk1, b) ⟨rfl, kcv, rfl, by simp; rfl⟩ (by simp at hst; exact hst.1.symm)
      (by simp at hst; exact hst.2.symm) htgt (by rw [hR.sources]; exact hr)
    obtain ⟨flows1, hpush, pv⟩ := push_spec flows f (by omega)
    obtain ⟨out, hout, hrun⟩ := later_spec (ent := ent) hR i.val hi k hk r hr prv prvv tgt htgt
      flows1 h2 (by rw [pv]; simp; omega)
    have hout' : scenario.compile.stages.later_steps flows1 (semantic, layout, stamp)
        (phaseOf (phaseAt C i.val), k, r) (prv, tgt) = ok out := hout
    refine ⟨.Ok out, ?_, ?_⟩
    · simp [scenario.compile.stages.ring_steps, hphase, hprv, hnxt, lift, hidx, one',
        hchunk, hi0', hi2, h20, hfirst, hi3, hsk, hsk1, hkc, hf, hpush, hout']
    · refine .push _ _ _ _ f _ ?_ henc (by rw [← pv]; exact hrun)
      have hb := ringStage_boundary C k.val r.val hCa (by simp [C, specOf]; omega)
      have hrs : phaseAt C 0 = .reduceScatter := by simp [phaseAt, hCa, Algorithm.phases]
      have hst1 := hst
      rw [i1] at hst1
      rw [WaitsAre, i1, hb]
      have i3n : i3.val = C.n - 1 := by simp at i3v; simp [C, specOf]; omega
      refine ⟨sk, sk1, rfl, rfl, ⟨_, skv, by rw [hrs], kc1, rfl, i3n⟩,
        ⟨_, sk1v, by rw [hrs], kc2, prvv, i3n⟩, ?_⟩
      simp at hst1; exact hst1.2.symm
  · -- The first phase: step one is a root and waits for the rank's entry.
    have hi0' : i.val = 0 := by
      have : ¬ (0 < i.val) := fun h => hi0 (by scalar_tac)
      omega
    have hi0n : ¬ (0 < i.val) := by omega
    have hentry := hE r hr
    cases hw : ent r.val with
    | Err e =>
      refine ⟨.Err e, ?_, ?_⟩
      · simp [scenario.compile.stages.ring_steps, hphase, hprv, hnxt, lift, hidx, one',
          hchunk, hi0n, hentry, hw, core.result.Result.Insts.CoreOpsTry.branch,
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
          core.convert.FromSame.from]
      · refine .refuse _ _ _ e ?_ hw
        rw [hi0']; exact ringStage_entry C k.val r.val
    | Ok w =>
      obtain ⟨f, hf, henc⟩ := stage_spec semantic S hR.bytes pairs stamp
        (ringStage C i.val k.val r.val 1) ⟨phaseOf (phaseAt C i.val), kc, r, 1#u32⟩ tgt off b
        w ⟨rfl, kcv, rfl, by simp; rfl⟩ (by simp at hst; exact hst.1.symm)
        (by simp at hst; exact hst.2.symm) htgt (by rw [hR.sources]; exact hr)
      obtain ⟨flows1, hpush, pv⟩ := push_spec flows f (by omega)
      obtain ⟨out, hout, hrun⟩ := later_spec (ent := ent) hR i.val hi k hk r hr prv prvv tgt htgt
        flows1 h2 (by rw [pv]; simp; omega)
      have hout' : scenario.compile.stages.later_steps flows1 (semantic, layout, stamp)
          (phaseOf (phaseAt C i.val), k, r) (prv, tgt) = ok out := hout
      refine ⟨.Ok out, ?_, ?_⟩
      · simp [scenario.compile.stages.ring_steps, hphase, hprv, hnxt, lift, hidx, one',
          hchunk, hi0n, hentry, hw, hkc, core.result.Result.Insts.CoreOpsTry.branch, hf, hpush,
          hout']
      · refine .push _ _ _ _ f _ ?_ henc (by rw [← pv]; exact hrun)
        rw [WaitsAre, show i.val = 0 from hi0', ringStage_entry]
        exact hw

/-- Rank `r`'s steps on channel `k` in ring phase `i`. -/
def rankStages (C : Collective) (i k r : Nat) : List Stage :=
  (List.range' 1 (C.n - 1)).map (ringStage C i k r)

private theorem rankStages_length (C : Collective) (i k r : Nat) :
    (rankStages C i k r).length = C.n - 1 := by simp [rankStages]

private theorem flat_length (C : Collective) (i k a m : Nat) :
    ((List.range' a m).flatMap (rankStages C i k)).length = m * (C.n - 1) := by
  induction m generalizing a with
  | zero => simp
  | succ m ih => rw [List.range'_succ, List.flatMap_cons, List.length_append, ih, rankStages_length,
      Nat.succ_mul]; omega

private theorem branch_err {α : Type} (e : E) :
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual α
      (core.convert.FromSame E) (core.result.Result.Err e) = ok (.Err e) := by
  simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
    core.convert.FromSame.from]

/-- Every rank's steps from `rank` on, on channel `k` in ring phase `i`. -/
theorem ranks_loop {T1 : Type} (EntriesInst : scenario.compile.stages.Entries T1 E)
    (entries : T1) (hE : ∀ r : U32, r.val < semantic.flow_count.val → EntriesInst.entry entries r = ok (ent r.val))
    (hR : Ready semantic layout stamp S pairs) (h2 : 2 ≤ semantic.flow_count.val)
    (i : U32) (hi : i.val < (algOf semantic.algorithm).phases.length)
    (k : Usize) (hk : k.val < (specOf semantic S.val pairs).c) :
    ∀ (rank : U32) (flows : alloc.vec.Vec Flow), rank.val ≤ semantic.flow_count.val →
      flows.val.length + (semantic.flow_count.val - rank.val) * (semantic.flow_count.val - 1) ≤
        Usize.max →
      ∃ res, scenario.compile.stages.ring_ranks_loop EntriesInst flows semantic layout stamp entries
          i k rank = ok res ∧
        Runs semantic S (specOf semantic S.val pairs) stamp ent
          ((List.range' rank.val (semantic.flow_count.val - rank.val)).flatMap
            (rankStages (specOf semantic S.val pairs) i.val k.val)) flows.val (vals res) := by
  intro rank flows hle hcap
  have hsz := hR.size
  by_cases hlt : rank.val < semantic.flow_count.val
  · have lt : rank < stamp.group_size := by
      have : rank.val < stamp.group_size.val := by rw [hsz]; exact hlt
      scalar_tac
    have room : flows.val.length + (semantic.flow_count.val - 1) ≤ Usize.max := by
      have : (semantic.flow_count.val - rank.val) * (semantic.flow_count.val - 1) ≥
          1 * (semantic.flow_count.val - 1) := Nat.mul_le_mul_right _ (by omega)
      omega
    obtain ⟨res1, h1, run1⟩ := ring_steps_spec EntriesInst entries hE hR h2 i hi k hk rank hlt flows
      room
    have split : List.range' rank.val (semantic.flow_count.val - rank.val) =
        rank.val :: List.range' (rank.val + 1) (semantic.flow_count.val - (rank.val + 1)) := by
      rw [show semantic.flow_count.val - rank.val =
        (semantic.flow_count.val - (rank.val + 1)) + 1 by omega, List.range'_succ]
    rw [split, List.flatMap_cons]
    cases res1 with
    | Err e =>
      refine ⟨.Err e, ?_, Runs.append_err run1⟩
      rw [scenario.compile.stages.ring_ranks_loop.eq_def]
      simp [lt, h1, core.result.Result.Insts.CoreOpsTry.branch, branch_err]
    | Ok v =>
      obtain ⟨rank1, hrank1, r1v⟩ := success (U32.add_spec (x := rank) (y := 1#u32) (by
        simp; rw [U32.max_eq]; have := hR.small; omega))
      have vlen := Runs.length run1
      simp [rankStages] at vlen
      obtain ⟨res2, h2', run2⟩ := ranks_loop EntriesInst entries hE hR h2 i hi k hk rank1 v
        (by simp at r1v; omega)
        (by
          simp at r1v; rw [r1v, vlen]
          have : (semantic.flow_count.val - rank.val) * (semantic.flow_count.val - 1) =
              (semantic.flow_count.val - (rank.val + 1)) * (semantic.flow_count.val - 1) +
                (semantic.flow_count.val - 1) := by
            rw [show semantic.flow_count.val - rank.val =
              (semantic.flow_count.val - (rank.val + 1)) + 1 by omega, Nat.succ_mul]
          omega)
      refine ⟨res2, ?_, ?_⟩
      · rw [scenario.compile.stages.ring_ranks_loop.eq_def]
        simp [lt, h1, core.result.Result.Insts.CoreOpsTry.branch, hrank1, h2']
      · simp at r1v
        rw [r1v] at run2
        exact Runs.append_ok run1 run2
  · have heq : rank.val = semantic.flow_count.val := by omega
    have nlt : ¬ rank < stamp.group_size := by
      have : ¬ rank.val < stamp.group_size.val := by rw [hsz]; omega
      scalar_tac
    refine ⟨.Ok flows, ?_, ?_⟩
    · rw [scenario.compile.stages.ring_ranks_loop.eq_def]; simp [nlt]
    · rw [heq, Nat.sub_self]; exact .nil _
termination_by rank => semantic.flow_count.val - rank.val
decreasing_by simp at r1v; omega

/-- Channel `k`'s stages in ring phase `i`. -/
def channelStages (C : Collective) (i k : Nat) : List Stage :=
  (List.range C.n).flatMap (rankStages C i k)

private theorem channelStages_length (C : Collective) (i k : Nat) :
    (channelStages C i k).length = C.n * (C.n - 1) := by
  simp only [channelStages, List.range_eq_range']; exact flat_length C i k 0 C.n

theorem ranks_spec {T1 : Type} (EntriesInst : scenario.compile.stages.Entries T1 E)
    (entries : T1) (hE : ∀ r : U32, r.val < semantic.flow_count.val → EntriesInst.entry entries r = ok (ent r.val))
    (hR : Ready semantic layout stamp S pairs) (h2 : 2 ≤ semantic.flow_count.val)
    (i : U32) (hi : i.val < (algOf semantic.algorithm).phases.length)
    (k : Usize) (hk : k.val < (specOf semantic S.val pairs).c) (flows : alloc.vec.Vec Flow)
    (hcap : flows.val.length + semantic.flow_count.val * (semantic.flow_count.val - 1) ≤
      Usize.max) :
    ∃ res, scenario.compile.stages.ring_ranks EntriesInst flows (semantic, layout, stamp) entries
        (i, k) = ok res ∧
      Runs semantic S (specOf semantic S.val pairs) stamp ent
        (channelStages (specOf semantic S.val pairs) i.val k.val) flows.val (vals res) := by
  obtain ⟨res, h, run⟩ := ranks_loop EntriesInst entries hE hR h2 i hi k hk 0#u32 flows (by simp)
    (by simpa using hcap)
  refine ⟨res, by simpa [scenario.compile.stages.ring_ranks] using h, ?_⟩
  rw [channelStages, List.range_eq_range']
  exact run

/-- Every channel's stages from `k` on, in ring phase `i`. -/
theorem channels_loop {T1 : Type} (EntriesInst : scenario.compile.stages.Entries T1 E)
    (entries : T1) (hE : ∀ r : U32, r.val < semantic.flow_count.val → EntriesInst.entry entries r = ok (ent r.val))
    (hR : Ready semantic layout stamp S pairs) (h2 : 2 ≤ semantic.flow_count.val)
    (i : U32) (hi : i.val < (algOf semantic.algorithm).phases.length) :
    ∀ (k : Usize) (flows : alloc.vec.Vec Flow), k.val ≤ (specOf semantic S.val pairs).c →
      flows.val.length + ((specOf semantic S.val pairs).c - k.val) *
        (semantic.flow_count.val * (semantic.flow_count.val - 1)) ≤ Usize.max →
      ∃ res, scenario.compile.stages.ring_channels_loop EntriesInst flows semantic layout stamp
          entries i k = ok res ∧
        Runs semantic S (specOf semantic S.val pairs) stamp ent
          ((List.range' k.val ((specOf semantic S.val pairs).c - k.val)).flatMap
            (channelStages (specOf semantic S.val pairs) i.val)) flows.val (vals res) := by
  intro k flows hle hcap
  obtain ⟨c, hcount, cv⟩ := hR.agrees.channels
  have narrow := hR.narrow
  by_cases hlt : k.val < (specOf semantic S.val pairs).c
  · have hltc : k.val < c.val := by rw [cv]; exact hlt
    have lt : k < c := by scalar_tac
    have room : flows.val.length + semantic.flow_count.val * (semantic.flow_count.val - 1) ≤
        Usize.max := by
      have : ((specOf semantic S.val pairs).c - k.val) * (semantic.flow_count.val * (semantic.flow_count.val - 1)) ≥
          1 * (semantic.flow_count.val * (semantic.flow_count.val - 1)) :=
        Nat.mul_le_mul_right _ (by omega)
      omega
    obtain ⟨res1, h1, run1⟩ := ranks_spec EntriesInst entries hE hR h2 i hi k hlt flows room
    have split : List.range' k.val ((specOf semantic S.val pairs).c - k.val) =
        k.val :: List.range' (k.val + 1) ((specOf semantic S.val pairs).c - (k.val + 1)) := by
      rw [show (specOf semantic S.val pairs).c - k.val = ((specOf semantic S.val pairs).c - (k.val + 1)) + 1 by omega, List.range'_succ]
    rw [split, List.flatMap_cons]
    cases res1 with
    | Err e =>
      refine ⟨.Err e, ?_, Runs.append_err run1⟩
      rw [scenario.compile.stages.ring_channels_loop.eq_def]
      simp [hcount, lt, hltc, h1, core.result.Result.Insts.CoreOpsTry.branch, branch_err]
    | Ok v =>
      have kb : k.val < 2 ^ 31 := by omega
      obtain ⟨k1, hk1, k1v⟩ := success (Usize.add_spec (x := k) (y := 1#usize) (by
        simp; scalar_tac))
      have vlen := Runs.length run1
      have hnn : (specOf semantic S.val pairs).n = semantic.flow_count.val := rfl
      rw [channelStages_length, hnn] at vlen
      simp at k1v
      obtain ⟨res2, h2', run2⟩ := channels_loop EntriesInst entries hE hR h2 i hi k1 v
        (by rw [k1v]; omega)
        (by
          show v.val.length + ((specOf semantic S.val pairs).c - k1.val) *
            (semantic.flow_count.val * (semantic.flow_count.val - 1)) ≤ Usize.max
          rw [k1v, vlen]
          have : ((specOf semantic S.val pairs).c - k.val) * (semantic.flow_count.val * (semantic.flow_count.val - 1)) =
              ((specOf semantic S.val pairs).c - (k.val + 1)) * (semantic.flow_count.val * (semantic.flow_count.val - 1)) +
                semantic.flow_count.val * (semantic.flow_count.val - 1) := by
            rw [show (specOf semantic S.val pairs).c - k.val = ((specOf semantic S.val pairs).c - (k.val + 1)) + 1 by omega, Nat.succ_mul]
          omega)
      refine ⟨res2, ?_, ?_⟩
      · rw [scenario.compile.stages.ring_channels_loop.eq_def]
        simp [hcount, lt, hltc, h1, core.result.Result.Insts.CoreOpsTry.branch, hk1, h2']
      · rw [k1v] at run2
        exact Runs.append_ok run1 run2
  · have heq : k.val = (specOf semantic S.val pairs).c := by omega
    have nltc : ¬ k.val < c.val := by rw [cv]; omega
    have nlt : ¬ k < c := by scalar_tac
    refine ⟨.Ok flows, ?_, ?_⟩
    · rw [scenario.compile.stages.ring_channels_loop.eq_def]; simp [hcount, nlt, nltc]
    · rw [heq, Nat.sub_self]; exact .nil _
termination_by k => (specOf semantic S.val pairs).c - k.val
decreasing_by all_goals (simp_wf; simp at k1v; omega)

/-- Ring phase `i`'s stages. -/
def phaseStages (C : Collective) (i : Nat) : List Stage :=
  (List.range C.c).flatMap (channelStages C i)

private theorem phaseStages_length (C : Collective) (i : Nat) :
    (phaseStages C i).length = C.c * (C.n * (C.n - 1)) := by
  simp only [phaseStages]
  generalize C.c = m
  induction m with
  | zero => simp
  | succ m ih => rw [List.range_succ, List.flatMap_append, List.length_append, ih]
                 simp [channelStages_length, Nat.succ_mul]

theorem channels_spec' {T1 : Type} (EntriesInst : scenario.compile.stages.Entries T1 E)
    (entries : T1) (hE : ∀ r : U32, r.val < semantic.flow_count.val → EntriesInst.entry entries r = ok (ent r.val))
    (hR : Ready semantic layout stamp S pairs) (h2 : 2 ≤ semantic.flow_count.val)
    (i : U32) (hi : i.val < (algOf semantic.algorithm).phases.length) (flows : alloc.vec.Vec Flow)
    (hcap : flows.val.length + (phaseStages (specOf semantic S.val pairs) i.val).length ≤
      Usize.max) :
    ∃ res, scenario.compile.stages.ring_channels EntriesInst flows (semantic, layout, stamp) entries
        i = ok res ∧
      Runs semantic S (specOf semantic S.val pairs) stamp ent
        (phaseStages (specOf semantic S.val pairs) i.val) flows.val (vals res) := by
  rw [phaseStages_length] at hcap
  obtain ⟨res, h, run⟩ := channels_loop EntriesInst entries hE hR h2 i hi 0#usize flows (by simp)
    (by simp; exact hcap)
  refine ⟨res, by simpa [scenario.compile.stages.ring_channels] using h, ?_⟩
  rw [phaseStages, List.range_eq_range']
  simpa using run

/-- Every ring phase's stages from `i` on. -/
theorem phases_loop {T1 : Type} (EntriesInst : scenario.compile.stages.Entries T1 E)
    (entries : T1) (hE : ∀ r : U32, r.val < semantic.flow_count.val → EntriesInst.entry entries r = ok (ent r.val))
    (hR : Ready semantic layout stamp S pairs) (h2 : 2 ≤ semantic.flow_count.val)
    (hring : (algOf semantic.algorithm).phases ≠ []) :
    ∀ (i : U32) (flows : alloc.vec.Vec Flow), i.val ≤ (algOf semantic.algorithm).phases.length →
      flows.val.length + ((algOf semantic.algorithm).phases.length - i.val) *
        (phaseStages (specOf semantic S.val pairs) 0).length ≤ Usize.max →
      ∃ res, scenario.compile.stages.ring_loop EntriesInst flows semantic layout stamp entries i =
          ok res ∧
        Runs semantic S (specOf semantic S.val pairs) stamp ent
          ((List.range' i.val ((algOf semantic.algorithm).phases.length - i.val)).flatMap
            (phaseStages (specOf semantic S.val pairs))) flows.val (vals res) := by
  intro i flows hle hcap
  have same : ∀ j, (phaseStages (specOf semantic S.val pairs) j).length =
      (phaseStages (specOf semantic S.val pairs) 0).length := by
    intro j; rw [phaseStages_length, phaseStages_length]
  have pc : ∃ q, scenario.compile.stages.phase_count semantic.algorithm = ok q ∧
      q.val = (algOf semantic.algorithm).phases.length := by
    cases ha : semantic.algorithm <;> simp [ha, algOf, Algorithm.phases] at hring <;>
      simp [scenario.compile.stages.phase_count, algOf, Algorithm.phases]
  obtain ⟨q, hq, qv⟩ := pc
  by_cases hlt : i.val < (algOf semantic.algorithm).phases.length
  · have hltq : i.val < q.val := by rw [qv]; exact hlt
    have room : flows.val.length + (phaseStages (specOf semantic S.val pairs) i.val).length ≤
        Usize.max := by
      rw [same]
      have : ((algOf semantic.algorithm).phases.length - i.val) *
          (phaseStages (specOf semantic S.val pairs) 0).length ≥
          1 * (phaseStages (specOf semantic S.val pairs) 0).length :=
        Nat.mul_le_mul_right _ (by omega)
      omega
    obtain ⟨res1, h1, run1⟩ := channels_spec' EntriesInst entries hE hR h2 i hlt flows room
    have split : List.range' i.val ((algOf semantic.algorithm).phases.length - i.val) =
        i.val :: List.range' (i.val + 1) ((algOf semantic.algorithm).phases.length - (i.val + 1)) := by
      rw [show (algOf semantic.algorithm).phases.length - i.val =
        ((algOf semantic.algorithm).phases.length - (i.val + 1)) + 1 by omega, List.range'_succ]
    rw [split, List.flatMap_cons]
    cases res1 with
    | Err e =>
      refine ⟨.Err e, ?_, Runs.append_err run1⟩
      rw [scenario.compile.stages.ring_loop.eq_def]
      simp [hq, hltq, h1, core.result.Result.Insts.CoreOpsTry.branch, branch_err]
    | Ok v =>
      have ib : (algOf semantic.algorithm).phases.length ≤ 2 := by
        cases semantic.algorithm <;> simp [algOf, Algorithm.phases]
      obtain ⟨i1, hi1, i1v⟩ := success (U32.add_spec (x := i) (y := 1#u32) (by
        simp; rw [U32.max_eq]; omega))
      simp at i1v
      have vlen := Runs.length run1
      obtain ⟨res2, h2', run2⟩ := phases_loop EntriesInst entries hE hR h2 hring i1 v (by omega)
        (by
          rw [i1v, vlen, same]
          have : ((algOf semantic.algorithm).phases.length - i.val) *
              (phaseStages (specOf semantic S.val pairs) 0).length =
              ((algOf semantic.algorithm).phases.length - (i.val + 1)) *
                (phaseStages (specOf semantic S.val pairs) 0).length +
                (phaseStages (specOf semantic S.val pairs) 0).length := by
            rw [show (algOf semantic.algorithm).phases.length - i.val =
              ((algOf semantic.algorithm).phases.length - (i.val + 1)) + 1 by omega, Nat.succ_mul]
          omega)
      refine ⟨res2, ?_, ?_⟩
      · rw [scenario.compile.stages.ring_loop.eq_def]
        simp [hq, hltq, h1, core.result.Result.Insts.CoreOpsTry.branch, hi1, h2']
      · rw [i1v] at run2
        exact Runs.append_ok run1 run2
  · have heq : i.val = (algOf semantic.algorithm).phases.length := by omega
    have nlt : ¬ i.val < q.val := by rw [qv]; omega
    refine ⟨.Ok flows, ?_, ?_⟩
    · rw [scenario.compile.stages.ring_loop.eq_def]; simp [hq, nlt]
    · rw [heq, Nat.sub_self]; exact .nil _
termination_by i => (algOf semantic.algorithm).phases.length - i.val
decreasing_by all_goals (simp_wf; (try simp at i1v); omega)

/-- A ring's stages, as the spec lists them. -/
theorem ring_spec {T1 : Type} (EntriesInst : scenario.compile.stages.Entries T1 E)
    (entries : T1) (hE : ∀ r : U32, r.val < semantic.flow_count.val → EntriesInst.entry entries r = ok (ent r.val))
    (hR : Ready semantic layout stamp S pairs) (h2 : 2 ≤ semantic.flow_count.val)
    (hring : (algOf semantic.algorithm).phases ≠ []) (flows : alloc.vec.Vec Flow)
    (hcap : flows.val.length + (ringStages (specOf semantic S.val pairs)).length ≤ Usize.max) :
    ∃ res, scenario.compile.stages.ring EntriesInst flows (semantic, layout, stamp) entries =
        ok res ∧
      Runs semantic S (specOf semantic S.val pairs) stamp ent
        (ringStages (specOf semantic S.val pairs)) flows.val (vals res) := by
  have hl : (ringStages (specOf semantic S.val pairs)).length =
      (algOf semantic.algorithm).phases.length * (phaseStages (specOf semantic S.val pairs) 0).length := by
    rw [ringStages_length, phaseStages_length]; rfl
  obtain ⟨res, h, run⟩ := phases_loop EntriesInst entries hE hR h2 hring 0#u32 flows (by simp)
    (by simpa [hl] using hcap)
  refine ⟨res, by simpa [scenario.compile.stages.ring] using h, ?_⟩
  have : ringStages (specOf semantic S.val pairs) =
      (List.range' 0 (algOf semantic.algorithm).phases.length).flatMap
        (phaseStages (specOf semantic S.val pairs)) := by
    rw [ringStages, ← List.range_eq_range']; rfl
  rw [this]; simpa using run

theorem clone_keys (x : scenario.compile.PredecessorKeys) :
    scenario.compile.PredecessorKeys.Insts.CoreCloneClone.clone x = ok x := by
  cases x with
  | None => rfl
  | One k => simp [scenario.compile.PredecessorKeys.Insts.CoreCloneClone.clone,
      scenario.compile.StageKey.Insts.CoreCloneClone.clone]
  | Many v =>
    obtain ⟨v', hv, vv⟩ := success (Slice.clone_spec (clone := scenario.compile.StageKey.Insts.CoreCloneClone.clone)
      (s := v.slice) (fun x _ => rfl))
    simp [scenario.compile.PredecessorKeys.Insts.CoreCloneClone.clone, alloc.vec.CloneVec.clone, hv,
      ← vv]

/-- An all-to-all pair's spec stage. -/
def pairStage (q : Nat × Nat × Nat × Nat) : Stage :=
  ⟨⟨.allToAll, 0, q.1, q.2.1⟩, q.2.2.1, 0, q.2.2.2, .entry⟩

/-- Feeding the walker's pairs to the stage consumer appends their flows. -/
theorem run_pairs (hR : Ready semantic layout stamp S pairs) (rank : Nat)
    (hrank : rank < semantic.flow_count.val) (w : Waits) (hw : ent rank = .Ok w) :
    ∀ (xs : List (U32 × U32 × U32 × U64)) (flows : alloc.vec.Vec Flow),
      (∀ x ∈ xs, x.1.val = rank ∧ x.2.2.1.val < semantic.flow_count.val) →
      flows.val.length + xs.length ≤ Usize.max →
      ∃ out, AllToAllProof.run (scenario.compile.stages.Pairs.Insts.DaysScenarioCompileAll_to_allStages E)
          ⟨flows, semantic, stamp, w⟩ xs = ok (.Ok (), ⟨out, semantic, stamp, w⟩) ∧
        Runs semantic S (specOf semantic S.val pairs) stamp ent ((AllToAllProof.proj xs).map pairStage)
          flows.val (.Ok out.val)
  | [], flows, _, _ => ⟨flows, rfl, .nil _⟩
  | (a, b, c, d) :: rest, flows, hx, hcap => by
    have hrest := run_pairs hR rank hrank w hw rest
    obtain ⟨w1, w2, w3⟩ := w
    obtain ⟨ha, hc⟩ := hx _ List.mem_cons_self
    simp only at ha hc
    have ccast : (UScalar.cast .Usize c).val = c.val := U32.cast_Usize_val_eq c
    have hidx := vec_index_usize_u64 semantic.sources (UScalar.cast .Usize c)
      (by rw [ccast, hR.sources]; exact hc)
    rw [ccast] at hidx
    obtain ⟨tgt, htgt⟩ : ∃ t, t = semantic.sources.val[c.val]! := ⟨_, rfl⟩
    rw [← htgt] at hidx
    obtain ⟨f, hf, henc⟩ := stage_spec semantic S hR.bytes pairs stamp
      (pairStage (a.val, b.val, c.val, d.val)) ⟨.AllToAll, 0#u32, a, b⟩ tgt 0#u64 d
      (w1, w2, w3) ⟨rfl, rfl, rfl, rfl⟩ rfl rfl htgt
      (by rw [hR.sources]; simp only [pairStage]; omega)
    simp only [List.length_cons] at hcap
    obtain ⟨flows1, hpush, pv⟩ := push_spec flows f (by omega)
    obtain ⟨out, hout, hrun⟩ := hrest flows1
      (fun x hx' => hx x (List.mem_cons_of_mem _ hx')) (by rw [pv]; simp; omega)
    refine ⟨out, ?_, ?_⟩
    · simp only [AllToAllProof.run]
      simp [scenario.compile.stages.Pairs.Insts.DaysScenarioCompileAll_to_allStages,
        scenario.compile.stages.Pairs.Insts.DaysScenarioCompileAll_to_allStages.send, lift, hidx,
        clone_keys, hf, hpush, hout]
    · simp only [AllToAllProof.proj, List.map_cons]
      refine .push _ _ _ _ f _ ?_ henc (by rw [← pv]; exact hrun)
      simp [WaitsAre, pairStage, ha, hw]

/-- An all-to-all reads each rank's entry, then appends that rank's pairs: the result of ranks
`rs` from `flows`, stopping at the first rank whose entry refuses. -/
inductive PairRuns (semantic : Key) (S : U64) (pairs : List Nat) (stamp : Stamp)
    (ent : Nat → core.result.Result Waits E) :
    List Nat → List Flow → core.result.Result (List Flow) E → Prop
  | nil (flows : List Flow) : PairRuns semantic S pairs stamp ent [] flows (.Ok flows)
  | rank (r : Nat) (rest : List Nat) (flows mid : List Flow) (w : Waits)
      (res : core.result.Result (List Flow) E) :
      ent r = .Ok w →
      Runs semantic S (specOf semantic S.val pairs) stamp ent
        ((SeededSpec.sends pairs semantic.flow_count.val r).map pairStage) flows (.Ok mid) →
      PairRuns semantic S pairs stamp ent rest mid res →
      PairRuns semantic S pairs stamp ent (r :: rest) flows res
  | refuse (r : Nat) (rest : List Nat) (flows : List Flow) (e : E) :
      ent r = .Err e → PairRuns semantic S pairs stamp ent (r :: rest) flows (.Err e)

/-- Rank `rank`'s all-to-all stages, after its entry. -/
theorem pairs_spec {T1 : Type} (EntriesInst : scenario.compile.stages.Entries T1 E)
    (entries : T1) (hE : ∀ r : U32, r.val < semantic.flow_count.val → EntriesInst.entry entries r = ok (ent r.val))
    (hR : Ready semantic layout stamp S pairs)
    (hP : layout.pair_bytes.val.map (·.val) = pairs)
    (hlen : layout.pair_bytes.length = semantic.flow_count.val * semantic.flow_count.val)
    (rank : U32) (hr : rank.val < semantic.flow_count.val) (flows : alloc.vec.Vec Flow)
    (hcap : flows.val.length + (SeededSpec.sends pairs semantic.flow_count.val rank.val).length ≤
      Usize.max) :
    ∃ res, scenario.compile.stages.pairs EntriesInst flows (semantic, layout, stamp) entries rank =
        ok res ∧
      (∀ e, res = .Err e → ent rank.val = .Err e) ∧
      (∀ v, res = .Ok v → ∃ w, ent rank.val = .Ok w ∧
        Runs semantic S (specOf semantic S.val pairs) stamp ent
          ((SeededSpec.sends pairs semantic.flow_count.val rank.val).map pairStage) flows.val
          (.Ok v.val)) := by
  have hsz := hR.size
  have hn : stamp.group_size.val ≤ 2 ^ 31 := by rw [hsz]; exact hR.small
  have hentry := hE rank hr
  cases hw : ent rank.val with
  | Err e =>
    refine ⟨.Err e, ?_, fun e' h => by cases h; rfl, fun v h => by cases h⟩
    simp [scenario.compile.stages.pairs, hentry, hw, core.result.Result.Insts.CoreOpsTry.branch,
      branch_err]
  | Ok w =>
    have hl : (alloc.vec.Vec.deref layout.pair_bytes).length =
        stamp.group_size.val * stamp.group_size.val := by
      rw [hsz, ← hlen]; simp [alloc.vec.Vec.deref, Slice.length]
    obtain ⟨xs, hxs, hsends⟩ := AllToAllProof.sends_refines
      (scenario.compile.stages.Pairs.Insts.DaysScenarioCompileAll_to_allStages E)
      (alloc.vec.Vec.deref layout.pair_bytes) stamp.group_size rank hl (by rw [hsz]; exact hr) hn
    have hvals : AllToAllProof.vals (alloc.vec.Vec.deref layout.pair_bytes) = pairs := by
      rw [← hP]; simp [AllToAllProof.vals, alloc.vec.Vec.deref]
    rw [hvals, hsz] at hxs
    have hmem : ∀ x ∈ xs, x.1.val = rank.val ∧ x.2.2.1.val < semantic.flow_count.val := by
      intro x hx
      have : (x.1.val, x.2.1.val, x.2.2.1.val, x.2.2.2.val) ∈
          SeededSpec.sends pairs semantic.flow_count.val rank.val := by
        rw [← hxs]; exact List.mem_map_of_mem hx
      rw [AllToAllProof.mem_sends] at this
      obtain ⟨h1, _, _, h4, _⟩ := this
      refine ⟨h1, ?_⟩
      rw [h4]; exact Nat.mod_lt _ (by omega)
    have xlen : xs.length = (SeededSpec.sends pairs semantic.flow_count.val rank.val).length := by
      rw [← hxs, AllToAllProof.proj, List.length_map]
    obtain ⟨out, hout, hrun⟩ := run_pairs (E := E) (ent := ent) hR rank.val hr w hw xs flows hmem
      (by rw [xlen]; exact hcap)
    refine ⟨.Ok out, ?_, (fun e h => by cases h), fun v h => ⟨w, rfl, ?_⟩⟩
    · simp [scenario.compile.stages.pairs, hentry, hw, core.result.Result.Insts.CoreOpsTry.branch,
        hsends, hout, AllToAllProof.flag]
    · cases h; rw [← hxs]; exact hrun

/-- Ranks `rs`' pair stages, in order. -/
def pairsOf (pairs : List Nat) (n : Nat) (rs : List Nat) : List Stage :=
  rs.flatMap fun r => (SeededSpec.sends pairs n r).map pairStage

/-- Every rank's pairs from `rank` on. -/
theorem all_pairs_loop_spec {T1 : Type} (EntriesInst : scenario.compile.stages.Entries T1 E)
    (entries : T1) (hE : ∀ r : U32, r.val < semantic.flow_count.val → EntriesInst.entry entries r = ok (ent r.val))
    (hR : Ready semantic layout stamp S pairs)
    (hP : layout.pair_bytes.val.map (·.val) = pairs)
    (hlen : layout.pair_bytes.length = semantic.flow_count.val * semantic.flow_count.val) :
    ∀ (rank : U32) (flows : alloc.vec.Vec Flow), rank.val ≤ semantic.flow_count.val →
      flows.val.length + (pairsOf pairs semantic.flow_count.val
        (List.range' rank.val (semantic.flow_count.val - rank.val))).length ≤ Usize.max →
      ∃ res, scenario.compile.stages.all_pairs_loop EntriesInst flows semantic layout stamp entries
          rank = ok res ∧
        PairRuns semantic S pairs stamp ent
          (List.range' rank.val (semantic.flow_count.val - rank.val)) flows.val (vals res) := by
  intro rank flows hle hcap
  have hsz := hR.size
  by_cases hlt : rank.val < semantic.flow_count.val
  · have lt : rank < stamp.group_size := by
      have : rank.val < stamp.group_size.val := by rw [hsz]; exact hlt
      scalar_tac
    have split : List.range' rank.val (semantic.flow_count.val - rank.val) =
        rank.val :: List.range' (rank.val + 1) (semantic.flow_count.val - (rank.val + 1)) := by
      rw [show semantic.flow_count.val - rank.val =
        (semantic.flow_count.val - (rank.val + 1)) + 1 by omega, List.range'_succ]
    rw [split] at hcap ⊢
    simp only [pairsOf, List.flatMap_cons, List.length_append, List.length_map] at hcap
    obtain ⟨res1, h1, herr, hok⟩ := pairs_spec EntriesInst entries hE hR hP hlen rank hlt flows
      (by omega)
    cases res1 with
    | Err e =>
      refine ⟨.Err e, ?_, .refuse _ _ _ e (herr e rfl)⟩
      rw [scenario.compile.stages.all_pairs_loop.eq_def]
      simp [lt, h1, core.result.Result.Insts.CoreOpsTry.branch, branch_err]
    | Ok v =>
      obtain ⟨w, hw, run1⟩ := hok v rfl
      obtain ⟨rank1, hrank1, r1v⟩ := success (U32.add_spec (x := rank) (y := 1#u32) (by
        simp; rw [U32.max_eq]; have := hR.small; omega))
      simp at r1v
      have vlen := Runs.length run1
      simp at vlen
      obtain ⟨res2, h2', run2⟩ := all_pairs_loop_spec EntriesInst entries hE hR hP hlen rank1 v
        (by omega) (by rw [r1v, vlen]; simp only [pairsOf] at hcap ⊢; omega)
      refine ⟨res2, ?_, ?_⟩
      · rw [scenario.compile.stages.all_pairs_loop.eq_def]
        simp [lt, h1, core.result.Result.Insts.CoreOpsTry.branch, hrank1, h2']
      · rw [r1v] at run2
        exact .rank _ _ _ _ w _ hw run1 run2
  · have heq : rank.val = semantic.flow_count.val := by omega
    have nlt : ¬ rank < stamp.group_size := by
      have : ¬ rank.val < stamp.group_size.val := by rw [hsz]; omega
      scalar_tac
    refine ⟨.Ok flows, ?_, ?_⟩
    · rw [scenario.compile.stages.all_pairs_loop.eq_def]; simp [nlt]
    · rw [heq, Nat.sub_self]; exact .nil _
termination_by rank => semantic.flow_count.val - rank.val
decreasing_by all_goals (simp_wf; (try simp at r1v); omega)

/-- A successful run of every rank's pairs appends exactly their stages. -/
theorem PairRuns.ok {rs : List Nat} {xs ys : List Flow}
    (h : PairRuns semantic S pairs stamp ent rs xs (.Ok ys)) :
    Runs semantic S (specOf semantic S.val pairs) stamp ent
      (pairsOf pairs semantic.flow_count.val rs) xs (.Ok ys) := by
  generalize hr : (core.result.Result.Ok ys : core.result.Result (List Flow) E) = r at h
  induction h with
  | nil flows => cases hr; exact .nil _
  | rank r rest flows mid w res hw run _ ih =>
    simp only [pairsOf, List.flatMap_cons]
    exact Runs.append_ok run (ih hr)
  | refuse => cases hr

/-- What `expand` must append to `flows`: nothing for one rank or zero bytes, each rank's entry
and pairs for an all-to-all, and the spec's stages otherwise, stopping at the first refused
entry. -/
def Expands (semantic : Key) (S : U64) (pairs : List Nat) (stamp : Stamp)
    (ent : Nat → core.result.Result Waits E) (flows : List Flow)
    (res : core.result.Result (List Flow) E) : Prop :=
  if semantic.flow_count.val ≤ 1 ∨ S.val = 0 then res = .Ok flows
  else match semantic.algorithm with
    | .AllToAll =>
      PairRuns semantic S pairs stamp ent (List.range semantic.flow_count.val) flows res
    | _ => Runs semantic S (specOf semantic S.val pairs) stamp ent
      (stages (specOf semantic S.val pairs)) flows res

theorem pairStages_eq (C : Collective) :
    pairStages C = pairsOf C.pairs C.n (List.range C.n) := by
  simp only [pairStages, pairsOf]
  rfl

/-- **The expansion of one collective.** For every key the layout agrees with, `expand` appends
exactly the spec's stages: each ring stage by phase, channel, rank and step with its chunk and
predecessors, each all-to-all pair after its rank's entry, or the send/recv, and stops at the first
refused entry. -/
theorem expand_refines {T1 : Type} (EntriesInst : scenario.compile.stages.Entries T1 E)
    (entries : T1) (hE : ∀ r : U32, r.val < semantic.flow_count.val → EntriesInst.entry entries r = ok (ent r.val))
    (hR : Ready semantic layout stamp S pairs)
    (hP : semantic.algorithm = .AllToAll → layout.pair_bytes.val.map (·.val) = pairs ∧
      layout.pair_bytes.length = semantic.flow_count.val * semantic.flow_count.val)
    (hpair : semantic.algorithm = .SendRecv → semantic.flow_count.val = 2)
    (flows : alloc.vec.Vec Flow)
    (hcap : flows.val.length + (stages (specOf semantic S.val pairs)).length ≤ Usize.max) :
    ∃ res, scenario.compile.stages.expand EntriesInst flows (semantic, layout, stamp) entries =
        ok res ∧ Expands semantic S pairs stamp ent flows.val (vals res) := by
  have hS := total_bytes_eq semantic S hR.bytes
  by_cases small : semantic.flow_count.val ≤ 1 ∨ S.val = 0
  · refine ⟨.Ok flows, ?_, by simp [Expands, small, vals]⟩
    rcases small with h | h
    · have : ¬ 1 < semantic.flow_count.val := by omega
      simp [scenario.compile.stages.expand, this]
    · have z : S = 0#u64 := by apply UScalar.eq_of_val_eq; simpa using h
      by_cases h1 : semantic.flow_count.val ≤ 1
      · have : ¬ 1 < semantic.flow_count.val := by omega
        simp [scenario.compile.stages.expand, this]
      · have : 1 < semantic.flow_count.val := by omega
        simp [scenario.compile.stages.expand, this, hS, z]
  · have h2 : 2 ≤ semantic.flow_count.val := by omega
    have n1 : 1 < semantic.flow_count.val := by omega
    have n1' : ¬ semantic.flow_count.val ≤ 1 := by omega
    have s0 : ¬ S = 0#u64 := by intro h; apply small; right; rw [h]; rfl
    have nst : ¬ ((specOf semantic S.val pairs).n ≤ 1 ∨ (specOf semantic S.val pairs).total = 0) := by
      simpa [specOf] using small
    simp only [Expands, small, ↓reduceIte]
    cases ha : semantic.algorithm with
    | TreeAllReduce | RecursiveAllReduce | RecursiveReduceScatter | RecursiveAllGather | HierarchicalAllReduce | Broadcast | NvlsAllReduce => have := hR.standard; simp [ha, algOf, Algorithm.standard] at this
    | AllToAll =>
      obtain ⟨hPv, hlen⟩ := hP ha
      have hst : stages (specOf semantic S.val pairs) =
          pairsOf pairs semantic.flow_count.val (List.range semantic.flow_count.val) := by
        rw [stages, if_neg nst]; simp only [specOf, ha, algOf]; rw [pairStages_eq]
      obtain ⟨res, h, run⟩ := all_pairs_loop_spec EntriesInst entries hE hR hPv hlen 0#u32 flows
        (by simp) (by rw [hst] at hcap; simpa [List.range_eq_range'] using hcap)
      refine ⟨res, ?_, ?_⟩
      · simpa [scenario.compile.stages.expand, n1, n1', hS, s0, ha,
          scenario.compile.stages.all_pairs] using h
      · simpa [List.range_eq_range'] using run
    | SendRecv =>
      have hn2 := hpair ha
      have hst : stages (specOf semantic S.val pairs) = [⟨⟨.sendRecv, 0, 0, 1⟩, 1, 0, S.val, .entry⟩] := by
        rw [stages, if_neg nst]; simp [specOf, ha, algOf]
      rw [hst] at hcap ⊢
      have hidx := vec_index_usize_u64 semantic.sources 1#usize (by rw [hR.sources]; simp; omega)
      obtain ⟨tgt, htgt⟩ : ∃ t, t = semantic.sources.val[1]! := ⟨_, rfl⟩
      simp only [show (1#usize : Usize).val = 1 from rfl] at hidx
      rw [← htgt] at hidx
      have hentry := hE 0#u32 (by simp; omega)
      cases hw : ent 0 with
      | Err e =>
        refine ⟨.Err e, ?_, .refuse _ _ _ e rfl (by simpa using hw)⟩
        simp only [show (0#u32 : U32).val = 0 from rfl] at hentry
        simp [scenario.compile.stages.expand, n1, n1', hS, s0, ha, hentry, hw,
          core.result.Result.Insts.CoreOpsTry.branch, branch_err]
      | Ok w =>
        obtain ⟨f, hf, henc⟩ := stage_spec semantic S hR.bytes pairs stamp
          ⟨⟨.sendRecv, 0, 0, 1⟩, 1, 0, S.val, .entry⟩ ⟨.SendRecv, 0#u32, 0#u32, 1#u32⟩ tgt 0#u64 S w
          ⟨rfl, rfl, rfl, rfl⟩ rfl rfl htgt (by rw [hR.sources]; simp; omega)
        simp at hcap
        obtain ⟨flows1, hpush, pv⟩ := push_spec flows f (by omega)
        refine ⟨.Ok flows1, ?_, ?_⟩
        · simp only [show (0#u32 : U32).val = 0 from rfl] at hentry
          simp [scenario.compile.stages.expand, n1, n1', hS, s0, ha, hentry, hw,
            core.result.Result.Insts.CoreOpsTry.branch, hidx, hf, hpush]
        · refine .push _ _ _ w f _ (by simpa [WaitsAre] using hw) henc ?_
          rw [vals, pv]; exact .nil _
    | RingAllReduce | AllGather | ReduceScatter =>
      have hring : (algOf semantic.algorithm).phases ≠ [] := by simp [ha, algOf, Algorithm.phases]
      have hst : stages (specOf semantic S.val pairs) = ringStages (specOf semantic S.val pairs) := by
        rw [stages, if_neg nst]; simp [specOf, ha, algOf]
      rw [hst] at hcap ⊢
      obtain ⟨res, h, run⟩ := ring_spec EntriesInst entries hE hR h2 hring flows hcap
      refine ⟨res, ?_, by simpa using run⟩
      simpa [scenario.compile.stages.expand, n1, n1', hS, s0, ha] using h

end Ring

end CollectiveProof
