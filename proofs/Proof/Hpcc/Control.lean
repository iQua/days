import Proof.Hpcc.Int

/-!
# HPCC controller initialization, validity, and `on_ack` refinement

Refines `hpcc::initial_control_state`, `hpcc::valid_control_state`, and
`hpcc::on_ack` against `HpccSpec`, and proves preservation of `HpccSpec.validState`.
-/

namespace HpccProof

open Aeneas Aeneas.Std Result RustTime

/-! ### `initial_control_state` and `valid_control_state` -/

theorem initial_control_state_refines (c : hpcc.HpccConfig)
    (hvalid : HpccSpec.validConfig (cfgOf c) = true) :
    ∃ st, hpcc.initial_control_state c = ok st ∧
      stateOf st [] = HpccSpec.initialState (cfgOf c) := by
  have hwmax_fit : HpccSpec.windowMax (cfgOf c) ≤ HpccSpec.maxU64 := by
    simp only [HpccSpec.validConfig, Bool.and_eq_true, decide_eq_true_eq] at hvalid; omega
  obtain ⟨wmax, hwmax, hwmaxv⟩ := window_max_refines c hwmax_fit
  obtain ⟨rate, hrate, hratev⟩ := rate_from_window_refines c wmax hvalid
  let st : hpcc.HpccControlState := {
    window_bytes := wmax,
    reference_window_bytes := wmax,
    current_rate_bps := rate,
    last_update_seq := 0#u64,
    smoothed_u_q32 := 4294967296#u64,
    inc_stage := 0#u32
  }
  refine ⟨st, ?_, ?_⟩
  · simp only [hpcc.initial_control_state, hwmax, hrate, q32_one_eq, bind_ok, st]
  · simp only [stateOf, HpccSpec.initialState, hwmaxv, hratev, List.map_nil, st]
    rfl

theorem valid_control_state_refines (c : hpcc.HpccConfig) (hops : Usize)
    (st : hpcc.HpccControlState) (history : Slice hpcc.HpccHistoryEntry)
    (hvalid : HpccSpec.validConfig (cfgOf c) = true) :
    hpcc.valid_control_state c hops st history =
      ok (HpccSpec.validState (cfgOf c) hops.val (stateOf st history.val)) := by
  have hwmax_fit : HpccSpec.windowMax (cfgOf c) ≤ HpccSpec.maxU64 := by
    simp only [HpccSpec.validConfig, Bool.and_eq_true, decide_eq_true_eq] at hvalid; omega
  obtain ⟨wmin, hwmin, hwminv⟩ := window_min_refines c hvalid
  obtain ⟨wmax, hwmax, hwmaxv⟩ := window_max_refines c hwmax_fit
  obtain ⟨rate, hrate, hratev⟩ := rate_from_window_refines c st.window_bytes hvalid
  have hu_fit := u64_val_le st.smoothed_u_q32
  have hseq_fit := u64_val_le st.last_update_seq
  have hisempty : core.slice.Slice.is_empty history = ok history.val.isEmpty := by
    simp [core.slice.Slice.is_empty]
    cases history.val <;> rfl
  unfold hpcc.valid_control_state HpccSpec.validState
  simp only [hwmin, hwmax, hrate, hisempty, bind_ok, stateOf,
    ge_iff_le, UScalar.le_equiv, hwminv, hwmaxv, hu_fit, hseq_fit, decide_true, Bool.and_true,
    List.isEmpty_map, List.length_map]
  have hrate_eq : (st.current_rate_bps = rate) ↔ (st.current_rate_bps.val = HpccSpec.rateFromWindow (cfgOf c) st.window_bytes.val) := by
    rw [← hratev]; exact UScalar.eq_equiv _ _
  have hlen_eq : (Slice.len history = hops) ↔ (history.val.length = hops.val) := by
    rw [← slice_len_val history]; exact UScalar.eq_equiv _ _
  have hmaxst : (cfgOf c).maxStage = c.max_stage.val := rfl
  rw [hmaxst]
  by_cases h1 : HpccSpec.windowMin (cfgOf c) ≤ st.window_bytes.val
  · by_cases h2 : st.window_bytes.val ≤ HpccSpec.windowMax (cfgOf c)
    · by_cases h3 : HpccSpec.windowMin (cfgOf c) ≤ st.reference_window_bytes.val
      · by_cases h4 : st.reference_window_bytes.val ≤ HpccSpec.windowMax (cfgOf c)
        · by_cases h5 : st.current_rate_bps = rate
          · by_cases h6 : st.inc_stage.val ≤ c.max_stage.val
            · cases hem : history.val.isEmpty
              · simp [h1, h2, h3, h4, h5, h6, hratev, hlen_eq]
                by_cases hl : history.val.length = hops.val <;> simp [hl]
              · simp [h1, h2, h3, h4, h5, h6, hratev]
            · simp [h1, h2, h3, h4, h5, h6]
          · simp [h1, h2, h3, h4, h5, hrate_eq.not.mp h5]
        · simp [h1, h2, h3, h4]
      · simp [h1, h2, h3]
    · simp [h1, h2]
  · simp [h1]

/-! ### `on_ack` helper loops -/

private theorem on_ack_loop0_spec (incoming : Slice hpcc.HpccLinkSample) :
    ∀ (n : Nat) (history : alloc.vec.Vec hpcc.HpccHistoryEntry) (i : Usize),
      i.val + n = incoming.val.length →
      history.val.length = i.val →
      ∃ out, hpcc.on_ack_loop0 history incoming i = ok out ∧
        out.val = history.val ++ (incoming.val.drop i.val).map (fun s => ⟨s.link_id, s.hop⟩) := by
  intro n
  induction n with
  | zero =>
    intro history i hi _
    have hge : ¬(i < Slice.len incoming) := by
      intro hlt; have := (UScalar.lt_equiv _ _).mp hlt; rw [slice_len_val] at this; omega
    refine ⟨history, ?_, ?_⟩
    · unfold hpcc.on_ack_loop0; simp [hge]
    · simp [List.drop_eq_nil_of_le (show incoming.val.length ≤ i.val by omega)]
  | succ n ih =>
    intro history i hi hlen
    have hlt_in : i.val < incoming.val.length := by omega
    have hidx := slice_index_usize_eq incoming i hlt_in
    have hlen_max : incoming.val.length ≤ Usize.max := by
      have := incoming.property; omega
    obtain ⟨h1, hpush, h1v⟩ := Protocols.success (alloc.vec.Vec.push_spec history
      ⟨incoming.val[i.val].link_id, incoming.val[i.val].hop⟩ (by omega))
    obtain ⟨i2, hi2, hi2v⟩ := usize_add i 1#usize (by
      rw [show (1#usize).val = 1 from rfl]; omega)
    rw [show (1#usize).val = 1 from rfl] at hi2v
    obtain ⟨out, hout, houtv⟩ := ih h1 i2 (by omega) (by rw [h1v]; simp [hlen, hi2v])
    refine ⟨out, ?_, ?_⟩
    · unfold hpcc.on_ack_loop0
      have hlt : i < Slice.len incoming := (UScalar.lt_equiv i (Slice.len incoming)).mpr (by rw [slice_len_val]; exact hlt_in)
      simp only [hlt, ↓reduceIte, hidx, hpush, hi2, bind_ok, hout]
    · rw [houtv, h1v, hi2v, List.append_assoc, List.drop_eq_getElem_cons hlt_in, List.map_cons]
      rfl

private theorem on_ack_loop1_spec (incoming : Slice hpcc.HpccLinkSample) :
    ∀ (n : Nat) (seeded : alloc.vec.Vec hpcc.HpccHistoryEntry) (i : Usize),
      i.val + n = incoming.val.length →
      seeded.val.length = i.val →
      ∃ out, hpcc.on_ack_loop1 incoming seeded i = ok out ∧
        out.val = seeded.val ++ (incoming.val.drop i.val).map (fun s => ⟨s.link_id, s.hop⟩) := by
  intro n
  induction n with
  | zero =>
    intro seeded i hi _
    have hge : ¬(i < Slice.len incoming) := by
      intro hlt; have := (UScalar.lt_equiv i (Slice.len incoming)).mp hlt; rw [slice_len_val] at this; omega
    refine ⟨seeded, ?_, ?_⟩
    · unfold hpcc.on_ack_loop1; simp [hge]
    · simp [List.drop_eq_nil_of_le (show incoming.val.length ≤ i.val by omega)]
  | succ n ih =>
    intro seeded i hi hlen
    have hlt_in : i.val < incoming.val.length := by omega
    have hidx := slice_index_usize_eq incoming i hlt_in
    have hlen_max : incoming.val.length ≤ Usize.max := by
      have := incoming.property; omega
    obtain ⟨s1, hpush, s1v⟩ := Protocols.success (alloc.vec.Vec.push_spec seeded
      ⟨incoming.val[i.val].link_id, incoming.val[i.val].hop⟩ (by omega))
    obtain ⟨i2, hi2, hi2v⟩ := usize_add i 1#usize (by
      rw [show (1#usize).val = 1 from rfl]; omega)
    rw [show (1#usize).val = 1 from rfl] at hi2v
    obtain ⟨out, hout, houtv⟩ := ih s1 i2 (by omega) (by rw [s1v]; simp [hlen, hi2v])
    refine ⟨out, ?_, ?_⟩
    · unfold hpcc.on_ack_loop1
      have hlt : i < Slice.len incoming := (UScalar.lt_equiv i (Slice.len incoming)).mpr (by rw [slice_len_val]; exact hlt_in)
      simp only [hlt, ↓reduceIte, hidx, hpush, hi2, bind_ok, hout]
    · rw [houtv, s1v, hi2v, List.append_assoc, List.drop_eq_getElem_cons hlt_in, List.map_cons]
      rfl

private theorem linkUtilQ32_some_ts_lt {T : Nat} {prev curr : HpccSpec.IntHop} {rate u : Nat}
    (h : HpccSpec.linkUtilQ32 T prev curr rate = some u) :
    prev.tsNs < curr.tsNs := by
  unfold HpccSpec.linkUtilQ32 at h
  by_cases hbad : curr.tsNs ≤ prev.tsNs ∨ curr.txBytes < prev.txBytes
  · simp [hbad] at h
  · omega

private theorem on_ack_loop2_spec
    (config : hpcc.HpccConfig) (st : hpcc.HpccControlState)
    (history : alloc.vec.Vec hpcc.HpccHistoryEntry) (ack_seq snd_nxt : U64)
    (incoming : Slice hpcc.HpccLinkSample)
    (hvalid : HpccSpec.validConfig (cfgOf config) = true)
    (hlen : history.val.length = incoming.val.length) :
    ∀ (n : Nat) (next_history : alloc.vec.Vec hpcc.HpccHistoryEntry)
      (has_peak : Bool) (peak_u peak_dt : U64) (i : Usize)
      (acc : List HpccSpec.HistoryEntry),
      i.val + n = incoming.val.length →
      next_history.val.length = i.val →
      acc.reverse = next_history.val.map histEntryOf →
      ∃ ost h',
        hpcc.on_ack_loop2 config st history ack_seq snd_nxt incoming
          next_history has_peak peak_u peak_dt i = ok (ost, h') ∧
        (let peak0 : Option (Nat × Nat) :=
           if has_peak then some (peak_u.val, peak_dt.val) else none
         match HpccSpec.measureWalk config.base_rtt_ns.val
             ((history.val.drop i.val).map histEntryOf)
             ((incoming.val.drop i.val).map sampleOf) peak0 acc with
         | none => ost = none
         | some measured =>
           ∃ s', ost = some s' ∧
             stateOf s' h'.val =
               match measured.peak with
               | none => { stateOf st history.val with history := measured.nextHistory }
               | some (uMax, dt) =>
                 let uNext := HpccSpec.ewmaQ32 config.base_rtt_ns.val st.smoothed_u_q32.val uMax dt
                 let cw := HpccSpec.computeWind (cfgOf config) st.reference_window_bytes.val st.inc_stage.val uNext
                 let wNew := cw.1
                 let stageProposed := cw.2
                 let rNew := HpccSpec.rateFromWindow (cfgOf config) wNew
                 let fullUpdate := ack_seq.val > st.last_update_seq.val
                 { windowBytes := wNew
                   referenceWindowBytes := if fullUpdate then wNew else st.reference_window_bytes.val
                   currentRateBps := rNew
                   lastUpdateSeq := if fullUpdate then max st.last_update_seq.val snd_nxt.val else st.last_update_seq.val
                   smoothedUQ32 := uNext
                   incStage := if fullUpdate then stageProposed else st.inc_stage.val
                   history := measured.nextHistory }) := by
  have hrtt : 0 < config.base_rtt_ns.val := by
    simp only [HpccSpec.validConfig, Bool.and_eq_true, decide_eq_true_eq] at hvalid
    exact hvalid.1.1.1.1.1.1.1.1.1.1.1.1.1
  intro n
  induction n with
  | zero =>
    intro next_history has_peak peak_u peak_dt i acc hi _ hacc
    have hge : ¬(i < Slice.len incoming) := by
      intro hlt; have := (UScalar.lt_equiv i (Slice.len incoming)).mp hlt; rw [slice_len_val] at this; omega
    have hd1 : history.val.drop i.val = [] := List.drop_eq_nil_of_le (by omega)
    have hd2 : incoming.val.drop i.val = [] := List.drop_eq_nil_of_le (by omega)
    cases has_peak with
    | false =>
      refine ⟨some st, next_history, ?_, ?_⟩
      · unfold hpcc.on_ack_loop2; simp [hge]
      · simp only [hd1, hd2, List.map_nil, HpccSpec.measureWalk, Bool.false_eq_true, ↓reduceIte]
        refine ⟨st, rfl, ?_⟩
        simp only [stateOf, hacc]
    | true =>
      obtain ⟨u_next, hu, huv⟩ := ewma_q32_refines config.base_rtt_ns st.smoothed_u_q32 peak_u peak_dt hrtt
      obtain ⟨w_new, stage_p, hcw, hcwv⟩ :=
        compute_wind_refines config st.reference_window_bytes st.inc_stage u_next hvalid
      obtain ⟨r_new, hr, hrv⟩ := rate_from_window_refines config w_new hvalid
      have hw_eq : w_new.val = (HpccSpec.computeWind (cfgOf config) st.reference_window_bytes.val st.inc_stage.val u_next.val).1 := by
        rw [← hcwv]
      have hst_eq : stage_p.val = (HpccSpec.computeWind (cfgOf config) st.reference_window_bytes.val st.inc_stage.val u_next.val).2 := by
        rw [← hcwv]
      by_cases hfull : ack_seq > st.last_update_seq
      · have hfullv : ack_seq.val > st.last_update_seq.val := (UScalar.lt_equiv _ _).mp hfull
        let next_seq : U64 := if snd_nxt > st.last_update_seq then snd_nxt else st.last_update_seq
        have hseq_val : next_seq.val = max st.last_update_seq.val snd_nxt.val := by
          simp only [next_seq]
          by_cases hgt : snd_nxt > st.last_update_seq
          · have := (UScalar.lt_equiv _ _).mp hgt; simp [hgt]; omega
          · have : snd_nxt.val ≤ st.last_update_seq.val := by
              have := (UScalar.lt_equiv st.last_update_seq snd_nxt).not.mp hgt; omega
            simp [hgt]; omega
        let out_st : hpcc.HpccControlState := {
          window_bytes := w_new,
          reference_window_bytes := w_new,
          current_rate_bps := r_new,
          last_update_seq := next_seq,
          smoothed_u_q32 := u_next,
          inc_stage := stage_p
        }
        refine ⟨some out_st, next_history, ?_, ?_⟩
        · unfold hpcc.on_ack_loop2
          simp only [hge, ↓reduceIte, hu, hcw, bind_ok]
          by_cases hgt : snd_nxt > st.last_update_seq
          · have hns : next_seq = snd_nxt := by simp [next_seq, hgt]
            simp [hr, hfull, hgt, out_st, hns]
          · have hns : next_seq = st.last_update_seq := by simp [next_seq, hgt]
            simp [hr, hfull, hgt, out_st, hns]
        · simp only [hd1, hd2, List.map_nil, HpccSpec.measureWalk, ↓reduceIte]
          refine ⟨out_st, rfl, ?_⟩
          simp only [out_st, stateOf, hfullv, ↓reduceIte, hacc, hseq_val, hrv, hw_eq, hst_eq, huv]
      · have hfullv : ¬(ack_seq.val > st.last_update_seq.val) := (UScalar.lt_equiv _ _).not.mp hfull
        let out_st : hpcc.HpccControlState := {
          st with
          window_bytes := w_new,
          reference_window_bytes := st.reference_window_bytes,
          current_rate_bps := r_new,
          last_update_seq := st.last_update_seq,
          smoothed_u_q32 := u_next
        }
        refine ⟨some out_st, next_history, ?_, ?_⟩
        · unfold hpcc.on_ack_loop2
          simp only [hge, ↓reduceIte, hu, hcw, bind_ok]
          simp [hr, hfull, out_st]
        · simp only [hd1, hd2, List.map_nil, HpccSpec.measureWalk, ↓reduceIte]
          refine ⟨out_st, rfl, ?_⟩
          simp only [out_st, stateOf, hfullv, ↓reduceIte, hacc, hrv, hw_eq, huv]
  | succ n ih =>
    intro next_history has_peak peak_u peak_dt i acc hi hnhlen hacc
    have hlt_in : i.val < incoming.val.length := by omega
    have hlt_h : i.val < history.val.length := by omega
    have hidx_h := vec_index_usize_eq history i hlt_h
    have hidx_in := slice_index_usize_eq incoming i hlt_in
    have hdrop_h : history.val.drop i.val = history.val[i.val] :: history.val.drop (i.val + 1) :=
      List.drop_eq_getElem_cons hlt_h
    have hdrop_in : incoming.val.drop i.val = incoming.val[i.val] :: incoming.val.drop (i.val + 1) :=
      List.drop_eq_getElem_cons hlt_in
    have hlen_max : incoming.val.length ≤ Usize.max := by
      have := incoming.property; omega
    obtain ⟨i2, hi2, hi2v⟩ := usize_add i 1#usize (by
      rw [show (1#usize).val = 1 from rfl]; omega)
    rw [show (1#usize).val = 1 from rfl] at hi2v
    have hne_eval :
        core.cmp.PartialEq.ne.trait_default event.LinkId.Insts.CoreCmpPartialEqLinkId
          history.val[i.val].link_id incoming.val[i.val].link_id =
        ok (decide (history.val[i.val].link_id ≠ incoming.val[i.val].link_id)) := by
      simp [core.cmp.PartialEq.ne.trait_default, core.cmp.PartialEq.ne.default,
        event.LinkId.Insts.CoreCmpPartialEqLinkId.eq, UScalar.eq_equiv]
    by_cases hlid : history.val[i.val].link_id ≠ incoming.val[i.val].link_id
    · have hlidv : history.val[i.val].link_id.val ≠ incoming.val[i.val].link_id.val :=
        fun h => hlid ((UScalar.eq_equiv _ _).mpr h)
      have hdec_ne : decide (history.val[i.val].link_id ≠ incoming.val[i.val].link_id) = true :=
        decide_eq_true hlid
      let e_new : hpcc.HpccHistoryEntry := ⟨incoming.val[i.val].link_id, incoming.val[i.val].hop⟩
      obtain ⟨nh1, hpush, hnh1v⟩ := Protocols.success (alloc.vec.Vec.push_spec next_history e_new (by omega))
      have hacc1 : (⟨(sampleOf incoming.val[i.val]).linkId, (sampleOf incoming.val[i.val]).hop⟩ :: acc).reverse =
          nh1.val.map histEntryOf := by
        rw [List.reverse_cons, hacc, hnh1v, List.map_append, List.map_singleton]; rfl
      obtain ⟨ost, h', hres, hspec⟩ := ih nh1 has_peak peak_u peak_dt i2
        (⟨(sampleOf incoming.val[i.val]).linkId, (sampleOf incoming.val[i.val]).hop⟩ :: acc)
        (by omega) (by rw [hnh1v]; simp [hnhlen, hi2v]) hacc1
      refine ⟨ost, h', ?_, ?_⟩
      · unfold hpcc.on_ack_loop2
        have hlt : i < Slice.len incoming := (UScalar.lt_equiv i (Slice.len incoming)).mpr (by rw [slice_len_val]; exact hlt_in)
        dsimp only [e_new] at hpush
        simp only [hlt, ↓reduceIte, hidx_h, hidx_in, hne_eval, hdec_ne,
          hpush, hi2, bind_ok, hres]
      · rw [hdrop_h, hdrop_in, List.map_cons, List.map_cons]
        simp only [HpccSpec.measureWalk, histEntryOf, sampleOf, hlidv, ne_eq, not_false_eq_true, ↓reduceIte]
        rw [← hi2v]
        exact hspec
    · have hlid_eq : history.val[i.val].link_id = incoming.val[i.val].link_id := Classical.not_not.mp hlid
      have hlidv : history.val[i.val].link_id.val = incoming.val[i.val].link_id.val :=
        congrArg UScalar.val hlid_eq
      have hdec_ne : decide (history.val[i.val].link_id ≠ incoming.val[i.val].link_id) = false :=
        decide_eq_false hlid
      by_cases hts : incoming.val[i.val].hop.ts_ns = history.val[i.val].hop.ts_ns
      · have htsv : incoming.val[i.val].hop.ts_ns.val = history.val[i.val].hop.ts_ns.val :=
          congrArg UScalar.val hts
        obtain ⟨nh1, hpush, hnh1v⟩ := Protocols.success
          (alloc.vec.Vec.push_spec next_history history.val[i.val] (by omega))
        have hacc1 : (histEntryOf history.val[i.val] :: acc).reverse = nh1.val.map histEntryOf := by
          rw [List.reverse_cons, hacc, hnh1v, List.map_append, List.map_singleton]
        obtain ⟨ost, h', hres, hspec⟩ := ih nh1 has_peak peak_u peak_dt i2
          (histEntryOf history.val[i.val] :: acc)
          (by omega) (by rw [hnh1v]; simp [hnhlen, hi2v]) hacc1
        refine ⟨ost, h', ?_, ?_⟩
        · unfold hpcc.on_ack_loop2
          have hlt : i < Slice.len incoming := (UScalar.lt_equiv i (Slice.len incoming)).mpr (by rw [slice_len_val]; exact hlt_in)
          simp only [hlt, ↓reduceIte, hidx_h, hidx_in, hne_eval, hdec_ne,
            Bool.false_eq_true, hts, hpush, hi2, bind_ok, hres]
        · dsimp only
          rw [hdrop_h, hdrop_in, List.map_cons, List.map_cons, HpccSpec.measureWalk.eq_def]
          dsimp only
          have hne_f : ¬((histEntryOf history.val[i.val]).linkId ≠ (sampleOf incoming.val[i.val]).linkId) :=
            fun h => h hlidv
          have hts_eq : (sampleOf incoming.val[i.val]).hop.tsNs = (histEntryOf history.val[i.val]).hop.tsNs :=
            htsv
          rw [ite_eq_right_iff.mpr (fun h => absurd h hne_f),
              ite_eq_left_iff.mpr (fun h => absurd hts_eq h), ← hi2v]
          exact hspec
      · have htsv : incoming.val[i.val].hop.ts_ns.val ≠ history.val[i.val].hop.ts_ns.val :=
          fun h => hts ((UScalar.eq_equiv _ _).mpr h)
        obtain ⟨ou, hou, houv⟩ := link_util_q32_refines config.base_rtt_ns
          history.val[i.val].hop incoming.val[i.val].hop incoming.val[i.val].rate_bps
        cases ou with
        | none =>
          simp only [Option.map_none] at houv
          refine ⟨none, history, ?_, ?_⟩
          · unfold hpcc.on_ack_loop2
            have hlt : i < Slice.len incoming := (UScalar.lt_equiv i (Slice.len incoming)).mpr (by rw [slice_len_val]; exact hlt_in)
            simp only [hlt, ↓reduceIte, hidx_h, hidx_in, hne_eval, hdec_ne,
              Bool.false_eq_true, hts, hou, bind_ok]
          · dsimp only
            rw [hdrop_h, hdrop_in, List.map_cons, List.map_cons, HpccSpec.measureWalk.eq_def]
            dsimp only
            have hne_f : ¬((histEntryOf history.val[i.val]).linkId ≠ (sampleOf incoming.val[i.val]).linkId) :=
              fun h => h hlidv
            have hts_ne : ¬((sampleOf incoming.val[i.val]).hop.tsNs = (histEntryOf history.val[i.val]).hop.tsNs) :=
              htsv
            rw [ite_eq_right_iff.mpr (fun h => absurd h hne_f),
                ite_eq_right_iff.mpr (fun h => absurd h hts_ne)]
            have hlu : HpccSpec.linkUtilQ32 config.base_rtt_ns.val (histEntryOf history.val[i.val]).hop
                (sampleOf incoming.val[i.val]).hop (sampleOf incoming.val[i.val]).rateBps = none := houv.symm
            simp only [hlu, Bind.bind, Option.bind_none]
        | some u =>
          simp only [Option.map_some] at houv
          have hts_lt : history.val[i.val].hop.ts_ns.val < incoming.val[i.val].hop.ts_ns.val :=
            linkUtilQ32_some_ts_lt houv.symm
          obtain ⟨dt, hdt, hdtv⟩ := u64_sub incoming.val[i.val].hop.ts_ns history.val[i.val].hop.ts_ns (by omega)
          let e_new : hpcc.HpccHistoryEntry := ⟨incoming.val[i.val].link_id, incoming.val[i.val].hop⟩
          obtain ⟨nh1, hpush, hnh1v⟩ := Protocols.success (alloc.vec.Vec.push_spec next_history e_new (by omega))
          have hacc1 : (⟨(sampleOf incoming.val[i.val]).linkId, (sampleOf incoming.val[i.val]).hop⟩ :: acc).reverse =
              nh1.val.map histEntryOf := by
            rw [List.reverse_cons, hacc, hnh1v, List.map_append, List.map_singleton]; rfl
          let next_hp : Bool := true
          let next_u : U64 := if has_peak then if u > peak_u then u else peak_u else u
          let next_dt : U64 := if has_peak then if u > peak_u then dt else peak_dt else dt
          have htriple_ok :
              (if has_peak then if u > peak_u then ok (true, u, dt) else ok (has_peak, peak_u, peak_dt)
               else ok (true, u, dt)) = ok (next_hp, next_u, next_dt) := by
            cases has_peak with
            | false => simp [next_hp, next_u, next_dt]
            | true =>
              simp only [next_hp, next_u, next_dt, ↓reduceIte]
              by_cases hgt : u > peak_u <;> simp [hgt]
          have hpeak_eq :
              (if next_hp then some (next_u.val, next_dt.val) else none) =
                match (if has_peak then some (peak_u.val, peak_dt.val) else none) with
                | none => some (u.val, dt.val)
                | some (uBest, dtBest) =>
                  if u.val > uBest then some (u.val, dt.val) else some (uBest, dtBest) := by
            cases has_peak with
            | false => simp [next_hp, next_u, next_dt]
            | true =>
              simp only [next_hp, next_u, next_dt, ↓reduceIte]
              by_cases hgt : u > peak_u
              · have hgtv := (UScalar.lt_equiv _ _).mp hgt
                simp [hgt, hgtv]
              · have hgtv : ¬(u.val > peak_u.val) := (UScalar.lt_equiv _ _).not.mp hgt
                simp [hgt, hgtv]
          obtain ⟨ost, h', hres, hspec⟩ := ih nh1 next_hp next_u next_dt i2
            (⟨(sampleOf incoming.val[i.val]).linkId, (sampleOf incoming.val[i.val]).hop⟩ :: acc)
            (by omega) (by rw [hnh1v]; simp [hnhlen, hi2v]) hacc1
          refine ⟨ost, h', ?_, ?_⟩
          · unfold hpcc.on_ack_loop2
            have hlt : i < Slice.len incoming := (UScalar.lt_equiv i (Slice.len incoming)).mpr (by rw [slice_len_val]; exact hlt_in)
            dsimp only [e_new] at hpush
            simp only [hlt, ↓reduceIte, hidx_h, hidx_in, hne_eval, hdec_ne,
              Bool.false_eq_true, hts, hou, hdt, htriple_ok, bind_ok]
            simp [hpush, hi2, hres]
          · dsimp only
            rw [hdrop_h, hdrop_in, List.map_cons, List.map_cons, HpccSpec.measureWalk.eq_def]
            dsimp only
            have hne_f : ¬((histEntryOf history.val[i.val]).linkId ≠ (sampleOf incoming.val[i.val]).linkId) :=
              fun h => h hlidv
            have hts_ne : ¬((sampleOf incoming.val[i.val]).hop.tsNs = (histEntryOf history.val[i.val]).hop.tsNs) :=
              htsv
            rw [ite_eq_right_iff.mpr (fun h => absurd h hne_f),
                ite_eq_right_iff.mpr (fun h => absurd h hts_ne)]
            have hlu : HpccSpec.linkUtilQ32 config.base_rtt_ns.val (histEntryOf history.val[i.val]).hop
                (sampleOf incoming.val[i.val]).hop (sampleOf incoming.val[i.val]).rateBps = some u.val := houv.symm
            simp only [hlu, Bind.bind, Option.bind_some]
            have hdt_spec : (sampleOf incoming.val[i.val]).hop.tsNs - (histEntryOf history.val[i.val]).hop.tsNs = dt.val :=
              hdtv.symm
            rw [hdt_spec]
            dsimp only at hspec
            rw [hpeak_eq, hi2v] at hspec
            exact hspec

/-! ### Full `on_ack` refinement theorem -/

theorem on_ack_refines
    (config : hpcc.HpccConfig) (st : hpcc.HpccControlState)
    (history : alloc.vec.Vec hpcc.HpccHistoryEntry) (ack_seq snd_nxt : U64)
    (incoming : Slice hpcc.HpccLinkSample)
    (hvalid : HpccSpec.validConfig (cfgOf config) = true) :
    ∃ ost history',
      hpcc.on_ack config st history ack_seq snd_nxt incoming = ok (ost, history') ∧
      ost.map (fun s' => stateOf s' history'.val) =
        HpccSpec.onAck (cfgOf config) (stateOf st history.val)
          ack_seq.val snd_nxt.val (incoming.val.map sampleOf) := by
  have hem_in : core.slice.Slice.is_empty incoming = ok incoming.val.isEmpty := by
    simp [core.slice.Slice.is_empty]; cases incoming.val <;> rfl
  have hem_hist : alloc.vec.Vec.is_empty history = ok history.val.isEmpty := by
    simp [alloc.vec.Vec.is_empty]; cases history.val <;> rfl
  unfold hpcc.on_ack HpccSpec.onAck
  simp only [hem_in, bind_ok, List.isEmpty_map]
  cases hin : incoming.val.isEmpty with
  | true =>
    exact ⟨none, history, rfl, rfl⟩
  | false =>
    simp only [hem_hist, bind_ok, stateOf, List.isEmpty_map, Bool.false_eq_true, ↓reduceIte]
    cases hhi : history.val.isEmpty with
    | true =>
      have hlen0 : history.val.length = 0 := List.isEmpty_iff_length_eq_zero.mp hhi
      have hnil : history.val = [] := List.eq_nil_of_length_eq_zero hlen0
      obtain ⟨h1, hh1, hh1v⟩ := on_ack_loop0_spec incoming incoming.val.length history 0#usize
        (by simp) (by simp [hlen0])
      simp only [show (0#usize).val = 0 from rfl, hnil, List.nil_append, List.drop_zero] at hh1v
      have hmap_seed : h1.val.map histEntryOf =
          (incoming.val.map sampleOf).map fun x => ⟨x.linkId, x.hop⟩ := by
        rw [hh1v, List.map_map, List.map_map]; rfl
      by_cases hfull : ack_seq > st.last_update_seq
      · have hfullv : ack_seq.val > st.last_update_seq.val := (UScalar.lt_equiv _ _).mp hfull
        by_cases hgt : snd_nxt > st.last_update_seq
        · have hgtv : snd_nxt.val > st.last_update_seq.val := (UScalar.lt_equiv _ _).mp hgt
          refine ⟨some { st with last_update_seq := snd_nxt }, h1, ?_, ?_⟩
          · simp only [↓reduceIte, hh1, bind_ok, hfull, hgt]
          · simp only [Option.map_some, hfullv, ↓reduceIte, hmap_seed,
              show max st.last_update_seq.val snd_nxt.val = snd_nxt.val by omega]
        · have hlev : snd_nxt.val ≤ st.last_update_seq.val := by
            have := (UScalar.lt_equiv st.last_update_seq snd_nxt).not.mp hgt; omega
          refine ⟨some st, h1, ?_, ?_⟩
          · simp only [↓reduceIte, hh1, bind_ok, hfull, hgt]
          · simp only [Option.map_some, hfullv, ↓reduceIte, hmap_seed,
              show max st.last_update_seq.val snd_nxt.val = st.last_update_seq.val by omega]
      · have hfullv : ¬(ack_seq.val > st.last_update_seq.val) := (UScalar.lt_equiv _ _).not.mp hfull
        refine ⟨some st, h1, ?_, ?_⟩
        · simp only [↓reduceIte, hh1, bind_ok, hfull]
        · simp only [Option.map_some, hfullv, ↓reduceIte, hmap_seed]
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      by_cases heq_len : alloc.vec.Vec.len history = Slice.len incoming
      · have hne_b : (alloc.vec.Vec.len history != Slice.len incoming) = false := by simp [heq_len]
        have hlen : history.val.length = incoming.val.length := by
          have := congrArg UScalar.val heq_len
          simpa [vec_len_val, slice_len_val] using this
        have hderef : (alloc.vec.Vec.deref history).val = history.val := by
          simp [alloc.vec.Vec.deref]
        have hstale := is_stale_vector_refines (alloc.vec.Vec.deref history) incoming (by rw [hderef]; exact hlen)
        rw [hderef] at hstale
        simp only [hne_b, Bool.false_eq_true, ↓reduceIte, hstale, bind_ok, List.length_map, hlen,
          ne_eq, not_true_eq_false]
        clear hstale
        by_cases hst_bool : HpccSpec.isStaleVector (history.val.map histEntryOf) (incoming.val.map sampleOf) = true
        · simp only [hst_bool, ↓reduceIte]
          exact ⟨some st, history, rfl, rfl⟩
        · have hst_false : HpccSpec.isStaleVector (history.val.map histEntryOf) (incoming.val.map sampleOf) = false :=
            Bool.eq_false_iff.mpr hst_bool
          simp only [hst_false, Bool.false_eq_true, ↓reduceIte]
          obtain ⟨ost, h', hres, hspec⟩ := on_ack_loop2_spec config st history ack_seq snd_nxt incoming
            hvalid hlen incoming.val.length
            (alloc.vec.Vec.with_capacity hpcc.HpccHistoryEntry (Slice.len incoming))
            false 0#u64 0#u64 0#usize [] (by simp) (by simp [vec_with_capacity_val]) rfl
          simp only [show (0#usize).val = 0 from rfl, List.drop_zero, Bool.false_eq_true, ↓reduceIte] at hspec
          refine ⟨ost, h', hres, ?_⟩
          cases hm : HpccSpec.measureWalk config.base_rtt_ns.val
              (history.val.map histEntryOf) (incoming.val.map sampleOf) none [] with
          | none =>
            simp only [hm] at hspec
            simp only [hspec, Option.map_none, show (cfgOf config).baseRttNs = config.base_rtt_ns.val from rfl, hm]
          | some measured =>
            simp only [hm] at hspec
            obtain ⟨s', rfl, hs'⟩ := hspec
            simp only [Option.map_some, show (cfgOf config).baseRttNs = config.base_rtt_ns.val from rfl, hm]
            change some (stateOf s' h'.val) = _
            rw [hs']
            cases measured.peak <;> rfl
      · have hne_b : (alloc.vec.Vec.len history != Slice.len incoming) = true := by simp [heq_len]
        have hne_nat : history.val.length ≠ incoming.val.length := fun h =>
          heq_len ((UScalar.eq_equiv _ _).mpr (by rw [vec_len_val, slice_len_val]; exact h))
        obtain ⟨s1, hs1, hs1v⟩ := on_ack_loop1_spec incoming incoming.val.length
          (alloc.vec.Vec.with_capacity hpcc.HpccHistoryEntry (Slice.len incoming)) 0#usize
          (by simp) (by simp [vec_with_capacity_val])
        simp only [show (0#usize).val = 0 from rfl, vec_with_capacity_val, List.nil_append, List.drop_zero] at hs1v
        have hmap_seed : s1.val.map histEntryOf =
            (incoming.val.map sampleOf).map fun x => ⟨x.linkId, x.hop⟩ := by
          rw [hs1v, List.map_map, List.map_map]; rfl
        refine ⟨some st, s1, ?_, ?_⟩
        · simp only [hne_b, ↓reduceIte, hs1, bind_ok]
        · simp only [Option.map_some, List.length_map, hne_nat, ne_eq,
            not_false_eq_true, ↓reduceIte, hmap_seed]

/-! ### Preservation of `HpccSpec.validState` across `HpccSpec.onAck` -/

private theorem measureWalk_spec_bounds (T : Nat) :
    ∀ (ps : List HpccSpec.HistoryEntry) (ss : List HpccSpec.LinkSample)
      (peak : Option (Nat × Nat)) (acc : List HpccSpec.HistoryEntry)
      (res : HpccSpec.MeasureResult),
      (∀ p, peak = some p → p.1 ≤ HpccSpec.maxU64) →
      HpccSpec.measureWalk T ps ss peak acc = some res →
      res.nextHistory.length = acc.length + ps.length ∧
      (∀ p, res.peak = some p → p.1 ≤ HpccSpec.maxU64) := by
  intro ps
  induction ps with
  | nil =>
    intro ss peak acc res hpk hm
    cases ss with
    | nil =>
      simp only [HpccSpec.measureWalk, Option.some.injEq] at hm
      subst hm
      exact ⟨by simp, hpk⟩
    | cons _ _ => simp [HpccSpec.measureWalk] at hm
  | cons p ps ih =>
    intro ss peak acc res hpk hm
    cases ss with
    | nil => simp [HpccSpec.measureWalk] at hm
    | cons s ss =>
      rw [HpccSpec.measureWalk] at hm
      by_cases h1 : p.linkId ≠ s.linkId
      · rw [ite_eq_left_iff.mpr (fun h => absurd h1 h)] at hm
        obtain ⟨hlen, hpk'⟩ := ih ss peak (⟨s.linkId, s.hop⟩ :: acc) res hpk hm
        exact ⟨by simp only [List.length_cons] at hlen ⊢; omega, hpk'⟩
      · rw [ite_eq_right_iff.mpr (fun h => absurd h h1)] at hm
        by_cases h2 : s.hop.tsNs = p.hop.tsNs
        · rw [ite_eq_left_iff.mpr (fun h => absurd h2 h)] at hm
          obtain ⟨hlen, hpk'⟩ := ih ss peak (p :: acc) res hpk hm
          exact ⟨by simp only [List.length_cons] at hlen ⊢; omega, hpk'⟩
        · rw [ite_eq_right_iff.mpr (fun h => absurd h h2)] at hm
          cases hu : HpccSpec.linkUtilQ32 T p.hop s.hop s.rateBps with
          | none => simp [hu] at hm
          | some u =>
            simp only [hu, Bind.bind, Option.bind_some] at hm
            have hu_le : u ≤ HpccSpec.maxU64 := by
              unfold HpccSpec.linkUtilQ32 at hu
              split at hu
              · cases hu
              · cases hq : HpccSpec.mulDivFloorQ32 (min s.hop.qlenBytes p.hop.qlenBytes) s.rateBps T <;>
                  simp only [hq, Bind.bind, Option.bind_none, Option.bind_some] at hu
                · cases hu
                · cases htx : HpccSpec.mulDivFloorQ32 (s.hop.txBytes - p.hop.txBytes) s.rateBps (s.hop.tsNs - p.hop.tsNs) <;>
                    simp only [htx, Option.bind_none, Option.bind_some] at hu
                  · cases hu
                  · split at hu
                    · cases hu; assumption
                    · cases hu
            have hpk1 : ∀ q,
                (match peak with
                 | none => some (u, s.hop.tsNs - p.hop.tsNs)
                 | some (uBest, dtBest) =>
                   if u > uBest then some (u, s.hop.tsNs - p.hop.tsNs) else some (uBest, dtBest)) =
                  some q → q.1 ≤ HpccSpec.maxU64 := by
              intro q hq
              cases peak with
              | none => cases hq; exact hu_le
              | some pair =>
                dsimp only at hq
                split at hq
                · cases hq; exact hu_le
                · cases hq; exact hpk pair rfl
            obtain ⟨hlen, hpk'⟩ := ih ss _ (⟨s.linkId, s.hop⟩ :: acc) res hpk1 hm
            exact ⟨by simp only [List.length_cons] at hlen ⊢; omega, hpk'⟩

private theorem validState_mk (c : HpccSpec.Config) (hops w wc r seq u st : Nat)
    (hist : List HpccSpec.HistoryEntry)
    (h1 : HpccSpec.windowMin c ≤ w) (h2 : w ≤ HpccSpec.windowMax c)
    (h3 : HpccSpec.windowMin c ≤ wc) (h4 : wc ≤ HpccSpec.windowMax c)
    (h5 : r = HpccSpec.rateFromWindow c w) (h6 : u ≤ HpccSpec.maxU64)
    (h7 : st ≤ c.maxStage) (h8 : seq ≤ HpccSpec.maxU64)
    (h9 : hist.isEmpty = true ∨ hist.length = hops) :
    HpccSpec.validState c hops ⟨w, wc, r, seq, u, st, hist⟩ = true := by
  unfold HpccSpec.validState
  simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq]
  exact ⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩

theorem onAck_preserves_valid {c : HpccSpec.Config} {hops : Nat} {s s' : HpccSpec.State}
    {ackSeq sndNxt : Nat} {incoming : List HpccSpec.LinkSample}
    (hcfg : HpccSpec.validConfig c = true)
    (hvalid : HpccSpec.validState c hops s = true)
    (hhops : incoming.length = hops)
    (hsnd : sndNxt ≤ HpccSpec.maxU64)
    (hstep : HpccSpec.onAck c s ackSeq sndNxt incoming = some s') :
    HpccSpec.validState c hops s' = true := by
  have hrtt : 0 < c.baseRttNs := by
    simp only [HpccSpec.validConfig, Bool.and_eq_true, decide_eq_true_eq] at hcfg
    exact hcfg.1.1.1.1.1.1.1.1.1.1.1.1.1
  have hvs := hvalid
  simp only [HpccSpec.validState, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq,
    beq_iff_eq] at hvs
  rcases hvs with ⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩
  unfold HpccSpec.onAck at hstep
  by_cases hin : incoming.isEmpty = true
  · rw [ite_eq_left_iff.mpr (fun h => absurd hin h)] at hstep; cases hstep
  · rw [ite_eq_right_iff.mpr (fun h => absurd h hin)] at hstep
    by_cases hhi : s.history.isEmpty = true
    · rw [ite_eq_left_iff.mpr (fun h => absurd hhi h)] at hstep
      cases hstep
      apply validState_mk c hops _ _ _ _ _ _ _ h1 h2 h3 h4 h5 h6 h7 _
        (Or.inr (by simp [hhops]))
      by_cases hfull : ackSeq > s.lastUpdateSeq
      · simp only [hfull, ↓reduceIte]; exact Nat.max_le.mpr ⟨h8, hsnd⟩
      · simp only [hfull, ↓reduceIte]; exact h8
    · rw [ite_eq_right_iff.mpr (fun h => absurd h hhi)] at hstep
      by_cases hlen : s.history.length ≠ incoming.length
      · rw [ite_eq_left_iff.mpr (fun h => absurd hlen h)] at hstep
        cases hstep
        exact validState_mk c hops _ _ _ _ _ _ _ h1 h2 h3 h4 h5 h6 h7 h8
          (Or.inr (by simp [hhops]))
      · rw [ite_eq_right_iff.mpr (fun h => absurd h hlen)] at hstep
        by_cases hst : HpccSpec.isStaleVector s.history incoming = true
        · rw [ite_eq_left_iff.mpr (fun h => absurd hst h)] at hstep
          cases hstep; exact hvalid
        · rw [ite_eq_right_iff.mpr (fun h => absurd h hst)] at hstep
          have hsh_len : s.history.length = hops := by
            have : s.history.length = incoming.length := Classical.not_not.mp hlen
            omega
          cases hm : HpccSpec.measureWalk c.baseRttNs s.history incoming none [] with
          | none => simp only [hm] at hstep; cases hstep
          | some res =>
            simp only [hm] at hstep
            obtain ⟨hres_len, hres_pk⟩ := measureWalk_spec_bounds c.baseRttNs s.history incoming
              none [] res (fun _ h => by cases h) hm
            simp only [List.length_nil, Nat.zero_add, hsh_len] at hres_len
            cases hp : res.peak with
            | none =>
              simp only [hp, Option.some.injEq] at hstep
              subst hstep
              exact validState_mk c hops _ _ _ _ _ _ _ h1 h2 h3 h4 h5 h6 h7 h8 (Or.inr hres_len)
            | some pair =>
              rcases pair with ⟨uMax, dt⟩
              simp only [hp, Option.some.injEq] at hstep
              subst hstep
              have hu_le : uMax ≤ HpccSpec.maxU64 := hres_pk (uMax, dt) hp
              have hewma_fit := HpccSpec.ewmaQ32_fits_u64 c.baseRttNs s.smoothedUQ32 uMax dt
                hrtt h6 hu_le
              have hcw := HpccSpec.computeWind_bounds hcfg s.referenceWindowBytes s.incStage
                (HpccSpec.ewmaQ32 c.baseRttNs s.smoothedUQ32 uMax dt)
              by_cases hfull : ackSeq > s.lastUpdateSeq
              · simp only [hfull, ↓reduceIte]
                exact validState_mk c hops _ _ _ _ _ _ _ hcw.1 hcw.2.1 hcw.1 hcw.2.1 rfl
                  hewma_fit hcw.2.2 (Nat.max_le.mpr ⟨h8, hsnd⟩) (Or.inr hres_len)
              · simp only [hfull, ↓reduceIte]
                exact validState_mk c hops _ _ _ _ _ _ _ hcw.1 hcw.2.1 h3 h4 rfl
                  hewma_fit h7 h8 (Or.inr hres_len)

end HpccProof
