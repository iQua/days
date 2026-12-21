import Proof.Hpcc.Arith

/-!
# HPCC INT telemetry stamping, sample reconstruction, staleness, and sorted tables

Refines `hpcc::stamp_dequeue`, `hpcc::reconstruct_samples`, `hpcc::is_stale_vector`,
`hpcc::live_int_insert`, `hpcc::live_int_remove`, and `hpcc::history_index`.
-/

namespace HpccProof

open Aeneas Aeneas.Std Result RustTime

/-! ### Helper lemmas for `Vec`, `Slice`, and `Clone` -/

def StrictlySortedBy {α : Type} (key : α → Nat) (xs : List α) : Prop :=
  ∀ i j (hi : i < xs.length) (hj : j < xs.length), i < j → key xs[i] < key xs[j]

theorem slice_index_usize_eq {α : Type} (s : Slice α) (i : Usize) (hi : i.val < s.val.length) :
    Slice.index_usize s i = ok s.val[i.val] := by
  obtain ⟨x, hx, hxv⟩ := Protocols.success (Slice.index_usize_spec s i hi)
  rw [hx, hxv]

theorem vec_index_usize_eq {α : Type} (v : alloc.vec.Vec α) (i : Usize) (hi : i.val < v.val.length) :
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice α) v i = ok v.val[i.val] := by
  change Slice.index_usize v.slice i = ok v.val[i.val]
  exact slice_index_usize_eq v.slice i hi

theorem clone_vec_int_hop (v : alloc.vec.Vec hpcc.HpccIntHop) :
    alloc.vec.CloneVec.clone hpcc.HpccIntHop.Insts.CoreCloneClone v = ok v := by
  obtain ⟨s', hs', heq⟩ := Protocols.success (Slice.clone_spec
    (s := v.slice) (clone := hpcc.HpccIntHop.Insts.CoreCloneClone.clone) (fun _ _ => rfl))
  simp [alloc.vec.CloneVec.clone, hs', ← heq]

theorem clone_packet_int (p : hpcc.HpccPacketInt) :
    hpcc.HpccPacketInt.Insts.CoreCloneClone.clone p = ok p := by
  simp [hpcc.HpccPacketInt.Insts.CoreCloneClone.clone,
    event.PayloadId.Insts.CoreCloneClone.clone, clone_vec_int_hop]

theorem vec_with_capacity_val {α : Type} (n : Usize) :
    (alloc.vec.Vec.with_capacity α n).val = [] := rfl

theorem vec_len_val {α : Type} (v : alloc.vec.Vec α) : (alloc.vec.Vec.len v).val = v.val.length := by
  rfl

theorem slice_len_val {α : Type} (s : Slice α) : (Slice.len s).val = s.val.length := by
  rfl

/-! ### `stamp_dequeue` refinement -/

theorem stamp_dequeue_refines
    (stamps is_hpcc_data : Bool) (waiting now_ns tx_before wire_bytes : U64)
    (hops : alloc.vec.Vec hpcc.HpccIntHop)
    (hroom : stamps = true → is_hpcc_data = true → hops.val.length < Usize.max) :
    ∃ o hops', hpcc.stamp_dequeue stamps is_hpcc_data waiting now_ns tx_before wire_bytes hops =
        ok (o, hops') ∧
      (match o with
       | none =>
         HpccSpec.stampDequeue stamps is_hpcc_data waiting.val now_ns.val tx_before.val
           wire_bytes.val (hops.val.map hopOf) = none ∧ hops' = hops
       | some next_tx =>
         HpccSpec.stampDequeue stamps is_hpcc_data waiting.val now_ns.val tx_before.val
           wire_bytes.val (hops.val.map hopOf) =
             some (next_tx.val, hops'.val.map hopOf)) := by
  have hadd := U64.checked_add_bv_spec tx_before wire_bytes
  unfold hpcc.stamp_dequeue HpccSpec.stampDequeue
  simp only [lift, bind_ok]
  cases e : U64.checked_add tx_before wire_bytes <;> rw [e] at hadd
  · simp only at hadd
    have hgt : tx_before.val + wire_bytes.val > HpccSpec.maxU64 := by
      rw [U64.max_eq] at hadd; simp only [HpccSpec.maxU64]; omega
    refine ⟨none, hops, rfl, ?_, rfl⟩
    simp [hgt]
  · rename_i next_tx
    obtain ⟨hle, hv, _⟩ := hadd
    have hle' : ¬(tx_before.val + wire_bytes.val > HpccSpec.maxU64) := by
      rw [U64.max_eq] at hle; simp only [HpccSpec.maxU64]; omega
    cases stamps <;> cases is_hpcc_data
    · exact ⟨some next_tx, hops, rfl, by simp [hle', hv]⟩
    · exact ⟨some next_tx, hops, rfl, by simp [hle', hv]⟩
    · exact ⟨some next_tx, hops, rfl, by simp [hle', hv]⟩
    · obtain ⟨hops1, hpush, hval1⟩ := Protocols.success
        (alloc.vec.Vec.push_spec hops ⟨waiting, now_ns, tx_before⟩ (hroom rfl rfl))
      refine ⟨some next_tx, hops1, by simp [hpush], ?_⟩
      simp only [hle', ↓reduceIte, Bool.and_self, hv, hval1, List.map_append, List.map_singleton]
      rfl

/-! ### `reconstruct_samples` refinement -/

private theorem reconstruct_samples_loop_spec
    (links : Slice (event.LinkId × U64)) (hops : Slice hpcc.HpccIntHop)
    (hlen : links.val.length = hops.val.length) :
    ∀ (n : Nat) (out : alloc.vec.Vec hpcc.HpccLinkSample) (i : Usize),
      i.val + n = hops.val.length →
      out.val.length = i.val →
      ∃ res, hpcc.reconstruct_samples_loop links hops out i = ok res ∧
        (let tail := (links.val.drop i.val).zip (hops.val.drop i.val)
         if tail.all (fun ((_, r), _) => decide (0 < r.val)) then
           ∃ v, res = some v ∧
             v.val = out.val ++ tail.map (fun ((lid, r), h) => ⟨lid, r, h⟩)
         else res = none) := by
  intro n
  induction n with
  | zero =>
    intro out i hi _
    have hge : ¬(i < Slice.len hops) := by
      intro hlt; have := (UScalar.lt_equiv _ _).mp hlt; rw [slice_len_val] at this; omega
    refine ⟨some out, ?_, ?_⟩
    · unfold hpcc.reconstruct_samples_loop; simp [hge]
    · have hd2 : hops.val.drop i.val = [] := List.drop_eq_nil_of_le (by omega)
      simp [hd2]
  | succ n ih =>
    intro out i hi houtlen
    have hlt_nat : i.val < hops.val.length := by omega
    have hlt_links : i.val < links.val.length := by omega
    have hidx_l := slice_index_usize_eq links i hlt_links
    have hidx_h := slice_index_usize_eq hops i hlt_nat
    have hdrop_l : links.val.drop i.val = links.val[i.val] :: links.val.drop (i.val + 1) :=
      List.drop_eq_getElem_cons hlt_links
    have hdrop_h : hops.val.drop i.val = hops.val[i.val] :: hops.val.drop (i.val + 1) :=
      List.drop_eq_getElem_cons hlt_nat
    rcases hp : links.val[i.val] with ⟨lid, rate_bps⟩
    rw [hp] at hidx_l hdrop_l
    by_cases hr0 : rate_bps = 0#u64
    · have hr0v : rate_bps.val = 0 := by rw [hr0]; rfl
      refine ⟨none, ?_, ?_⟩
      · unfold hpcc.reconstruct_samples_loop
        have hlt : i < Slice.len hops := (UScalar.lt_equiv i (Slice.len hops)).mpr (by rw [slice_len_val]; exact hlt_nat)
        simp only [hlt, ↓reduceIte, hidx_l, bind_ok]
        simp [hr0]
      · dsimp only
        rw [hdrop_l, hdrop_h, List.zip_cons_cons, List.all_cons]
        simp [hr0v]
    · have hrpos : 0 < rate_bps.val := by
        have : rate_bps.val ≠ 0 := fun h => hr0 ((UScalar.eq_equiv _ _).mpr h); omega
      have hlen_max : hops.val.length ≤ Usize.max := by
        have := hops.property; omega
      obtain ⟨out1, hpush, hout1v⟩ := Protocols.success (alloc.vec.Vec.push_spec out
        ⟨lid, rate_bps, hops.val[i.val]⟩ (by omega))
      obtain ⟨i2, hi2, hi2v⟩ := usize_add i 1#usize (by
        rw [show (1#usize).val = 1 from rfl]; omega)
      rw [show (1#usize).val = 1 from rfl] at hi2v
      obtain ⟨res, hres, hspec⟩ := ih out1 i2 (by omega) (by rw [hout1v]; simp [houtlen, hi2v])
      refine ⟨res, ?_, ?_⟩
      · unfold hpcc.reconstruct_samples_loop
        have hlt : i < Slice.len hops := (UScalar.lt_equiv i (Slice.len hops)).mpr (by rw [slice_len_val]; exact hlt_nat)
        simp only [hlt, ↓reduceIte, hidx_l, bind_ok]
        simp [hr0, hidx_h, hpush, hi2, hres]
      · dsimp only
        rw [hdrop_l, hdrop_h, List.zip_cons_cons, List.all_cons]
        simp only [hrpos, decide_true, Bool.true_and, ← hi2v]
        dsimp only at hspec
        split at hspec
        · rename_i hall
          obtain ⟨v, hv, hvv⟩ := hspec
          simp only [hall, ↓reduceIte]
          refine ⟨v, hv, ?_⟩
          rw [hvv, hout1v, List.map_cons, List.append_assoc]
          rfl
        · rename_i hall
          simp only [hall]
          exact hspec

theorem reconstruct_samples_refines
    (links : Slice (event.LinkId × U64)) (hops : Slice hpcc.HpccIntHop) :
    ∃ o, hpcc.reconstruct_samples links hops = ok o ∧
      o.map (fun v => v.val.map sampleOf) =
        HpccSpec.reconstructSamples
          (links.val.map fun p => (p.1.val, p.2.val))
          (hops.val.map hopOf) := by
  unfold hpcc.reconstruct_samples HpccSpec.reconstructSamples
  by_cases heq_len : Slice.len links = Slice.len hops
  · have hne_b : (Slice.len links != Slice.len hops) = false := by simp [heq_len]
    have hlen : links.val.length = hops.val.length := by
      have := congrArg UScalar.val heq_len
      simpa [slice_len_val] using this
    obtain ⟨res, hres, hspec⟩ := reconstruct_samples_loop_spec links hops hlen
      hops.val.length (alloc.vec.Vec.with_capacity hpcc.HpccLinkSample (Slice.len hops)) 0#usize
      (by simp) (by simp [vec_with_capacity_val])
    simp only [show (0#usize).val = 0 from rfl, List.drop_zero, vec_with_capacity_val, List.nil_append] at hspec
    have hzip_map :
        (links.val.map fun p => (p.1.val, p.2.val)).zip (hops.val.map hopOf) =
          (links.val.zip hops.val).map fun (p, h) => ((p.1.val, p.2.val), hopOf h) := by
      rw [List.zip_map]
      rfl
    have hall_eq :
        ((links.val.map fun p => (p.1.val, p.2.val)).zip (hops.val.map hopOf)).all
            (fun ((_, r), _) => decide (0 < r ∧ r ≤ HpccSpec.maxU64)) =
          (links.val.zip hops.val).all (fun ((_, r), _) => decide (0 < r.val)) := by
      rw [hzip_map, List.all_map]
      congr 1; funext x
      have hmax : x.1.2.val ≤ HpccSpec.maxU64 := u64_val_le x.1.2
      simp [hmax]
    refine ⟨res, by simp only [hne_b, Bool.false_eq_true, ↓reduceIte, hres], ?_⟩
    simp only [List.length_map, hlen, ne_eq, not_true_eq_false, ↓reduceIte, hall_eq]
    split at hspec
    · rename_i hall
      obtain ⟨v, rfl, hv⟩ := hspec
      simp only [hall, ↓reduceIte, Option.map_some, hv, hzip_map, List.map_map]
      rfl
    · rename_i hall
      simp [hspec, hall]
  · have hne_b : (Slice.len links != Slice.len hops) = true := by simp [heq_len]
    have hne_nat : links.val.length ≠ hops.val.length := fun h =>
      heq_len ((UScalar.eq_equiv _ _).mpr (by rw [slice_len_val, slice_len_val]; exact h))
    refine ⟨none, by simp [hne_b], ?_⟩
    simp [hne_nat]

/-! ### `is_stale_vector` refinement -/

private theorem is_stale_vector_loop_spec
    (history : Slice hpcc.HpccHistoryEntry) (incoming : Slice hpcc.HpccLinkSample)
    (hlen : history.val.length = incoming.val.length) :
    ∀ (n : Nat) (i : Usize),
      i.val + n = history.val.length →
      hpcc.is_stale_vector_loop history incoming i =
        ok (HpccSpec.isStaleVector
          ((history.val.drop i.val).map histEntryOf)
          ((incoming.val.drop i.val).map sampleOf)) := by
  intro n
  induction n with
  | zero =>
    intro i hi
    have hge : ¬(i < Slice.len history) := by
      intro hlt; have := (UScalar.lt_equiv _ _).mp hlt; rw [slice_len_val] at this; omega
    have hd : history.val.drop i.val = [] := List.drop_eq_nil_of_le (by omega)
    unfold hpcc.is_stale_vector_loop
    simp [hge, hd, HpccSpec.isStaleVector]
  | succ n ih =>
    intro i hi
    have hlt_h : i.val < history.val.length := by omega
    have hlt_in : i.val < incoming.val.length := by omega
    have hidx_h := slice_index_usize_eq history i hlt_h
    have hidx_in := slice_index_usize_eq incoming i hlt_in
    have hdrop_h : history.val.drop i.val = history.val[i.val] :: history.val.drop (i.val + 1) :=
      List.drop_eq_getElem_cons hlt_h
    have hdrop_in : incoming.val.drop i.val = incoming.val[i.val] :: incoming.val.drop (i.val + 1) :=
      List.drop_eq_getElem_cons hlt_in
    have hlen_max : history.val.length ≤ Usize.max := by
      have := history.property; omega
    obtain ⟨i2, hi2, hi2v⟩ := usize_add i 1#usize (by
      rw [show (1#usize).val = 1 from rfl]; omega)
    rw [show (1#usize).val = 1 from rfl] at hi2v
    have hih := ih i2 (by omega)
    rw [hi2v] at hih
    unfold hpcc.is_stale_vector_loop
    have hlt : i < Slice.len history := (UScalar.lt_equiv i (Slice.len history)).mpr (by rw [slice_len_val]; exact hlt_h)
    simp only [hlt, ↓reduceIte, hidx_h, hidx_in, event.LinkId.Insts.CoreCmpPartialEqLinkId.eq, bind_ok]
    clear hlt
    rw [hdrop_h, hdrop_in]
    simp only [List.map_cons, HpccSpec.isStaleVector, List.zip_cons_cons, List.any_cons,
      histEntryOf, sampleOf, hopOf]
    by_cases hlid : history.val[i.val].link_id = incoming.val[i.val].link_id
    · have hlidv : history.val[i.val].link_id.val = incoming.val[i.val].link_id.val :=
        congrArg UScalar.val hlid
      have hdec : decide (history.val[i.val].link_id = incoming.val[i.val].link_id) = true :=
        decide_eq_true hlid
      simp only [hdec, ↓reduceIte, hlidv, beq_self_eq_true, Bool.true_and]
      by_cases hts : incoming.val[i.val].hop.ts_ns < history.val[i.val].hop.ts_ns
      · have htsv := (UScalar.lt_equiv _ _).mp hts
        simp [hts, htsv]
      · have htsv : ¬(incoming.val[i.val].hop.ts_ns.val < history.val[i.val].hop.ts_ns.val) :=
          (UScalar.lt_equiv _ _).not.mp hts
        by_cases htx : incoming.val[i.val].hop.tx_bytes < history.val[i.val].hop.tx_bytes
        · have htxv := (UScalar.lt_equiv _ _).mp htx
          simp [hts, htx, htsv, htxv]
        · have htxv : ¬(incoming.val[i.val].hop.tx_bytes.val < history.val[i.val].hop.tx_bytes.val) :=
            (UScalar.lt_equiv _ _).not.mp htx
          simp only [hts, htx, htsv, htxv, decide_false, Bool.false_or, ↓reduceIte, hi2, bind_ok]
          exact hih
    · have hlidv : history.val[i.val].link_id.val ≠ incoming.val[i.val].link_id.val :=
        fun h => hlid ((UScalar.eq_equiv _ _).mpr h)
      have hdec : decide (history.val[i.val].link_id = incoming.val[i.val].link_id) = false :=
        decide_eq_false hlid
      have hbeq_nat : (history.val[i.val].link_id.val == incoming.val[i.val].link_id.val) = false := by
        simp [hlidv]
      simp only [hdec, Bool.false_eq_true, ↓reduceIte, hbeq_nat, Bool.false_and, Bool.false_or, hi2, bind_ok]
      exact hih

theorem is_stale_vector_refines
    (history : Slice hpcc.HpccHistoryEntry) (incoming : Slice hpcc.HpccLinkSample)
    (hlen : history.val.length = incoming.val.length) :
    hpcc.is_stale_vector history incoming =
      ok (HpccSpec.isStaleVector (history.val.map histEntryOf) (incoming.val.map sampleOf)) := by
  have heq : Slice.len history = Slice.len incoming :=
    (UScalar.eq_equiv _ _).mpr (by rw [slice_len_val, slice_len_val]; exact hlen)
  have hne : (Slice.len history != Slice.len incoming) = false := by simp [heq]
  unfold hpcc.is_stale_vector
  simp only [hne, Bool.false_eq_true, ↓reduceIte]
  have h := is_stale_vector_loop_spec history incoming hlen history.val.length 0#usize (by simp)
  simpa using h

/-! ### `live_int_insert`, `live_int_remove`, and `history_index` -/

private theorem live_int_copy_prefix0
    (table : alloc.vec.Vec hpcc.HpccPacketInt) (pos : Usize)
    (hpos : pos.val ≤ table.val.length) :
    ∀ (n : Nat) (next : alloc.vec.Vec hpcc.HpccPacketInt) (i : Usize),
      i.val + n = pos.val →
      next.val.length = i.val →
      pos.val ≤ Usize.max →
      ∃ next', hpcc.live_int_insert_loop0_loop0 table pos next i = ok (next', pos) ∧
        next'.val = next.val ++ (table.val.take pos.val).drop i.val := by
  intro n
  induction n with
  | zero =>
    intro next i hi _ _
    have hieq : i = pos := (UScalar.eq_equiv _ _).mpr (by omega)
    refine ⟨next, ?_, ?_⟩
    · unfold hpcc.live_int_insert_loop0_loop0; simp [hieq]
    · have : (table.val.take pos.val).drop i.val = [] :=
        List.drop_eq_nil_of_le (by simp; omega)
      simp [this]
  | succ n ih =>
    intro next i hi hnext hmax
    have hlt_pos : i.val < pos.val := by omega
    have hlt_tab : i.val < table.val.length := by omega
    have hlt : i < pos := (UScalar.lt_equiv _ _).mpr hlt_pos
    have hidx := vec_index_usize_eq table i hlt_tab
    obtain ⟨next1, hpush, hnext1v⟩ := Protocols.success
      (alloc.vec.Vec.push_spec next table.val[i.val] (by omega))
    obtain ⟨i1, hi1, hi1v⟩ := usize_add i 1#usize (by
      rw [show (1#usize).val = 1 from rfl]; omega)
    rw [show (1#usize).val = 1 from rfl] at hi1v
    obtain ⟨next', hres, hnext'v⟩ := ih next1 i1 (by omega)
      (by rw [hnext1v]; simp [hnext, hi1v]) hmax
    refine ⟨next', ?_, ?_⟩
    · unfold hpcc.live_int_insert_loop0_loop0
      simp only [hlt, ↓reduceIte, hidx, clone_packet_int, hpush, hi1, bind_ok, hres]
    · rw [hnext'v, hnext1v, hi1v, List.append_assoc]
      congr 1
      have hlen_t : i.val < (table.val.take pos.val).length := by simp; omega
      rw [List.drop_eq_getElem_cons hlen_t]
      simp [List.getElem_take]

private theorem live_int_copy_prefix2
    (table : alloc.vec.Vec hpcc.HpccPacketInt) (pos : Usize)
    (hpos : pos.val ≤ table.val.length) :
    ∀ (n : Nat) (next : alloc.vec.Vec hpcc.HpccPacketInt) (i : Usize),
      i.val + n = pos.val →
      next.val.length = i.val →
      pos.val ≤ Usize.max →
      ∃ next', hpcc.live_int_insert_loop0_loop2 table pos next i = ok (next', pos) ∧
        next'.val = next.val ++ (table.val.take pos.val).drop i.val := by
  intro n
  induction n with
  | zero =>
    intro next i hi _ _
    have hieq : i = pos := (UScalar.eq_equiv _ _).mpr (by omega)
    refine ⟨next, ?_, ?_⟩
    · unfold hpcc.live_int_insert_loop0_loop2; simp [hieq]
    · have : (table.val.take pos.val).drop i.val = [] :=
        List.drop_eq_nil_of_le (by simp; omega)
      simp [this]
  | succ n ih =>
    intro next i hi hnext hmax
    have hlt_pos : i.val < pos.val := by omega
    have hlt_tab : i.val < table.val.length := by omega
    have hlt : i < pos := (UScalar.lt_equiv _ _).mpr hlt_pos
    have hidx := vec_index_usize_eq table i hlt_tab
    obtain ⟨next1, hpush, hnext1v⟩ := Protocols.success
      (alloc.vec.Vec.push_spec next table.val[i.val] (by omega))
    obtain ⟨i1, hi1, hi1v⟩ := usize_add i 1#usize (by
      rw [show (1#usize).val = 1 from rfl]; omega)
    rw [show (1#usize).val = 1 from rfl] at hi1v
    obtain ⟨next', hres, hnext'v⟩ := ih next1 i1 (by omega)
      (by rw [hnext1v]; simp [hnext, hi1v]) hmax
    refine ⟨next', ?_, ?_⟩
    · unfold hpcc.live_int_insert_loop0_loop2
      simp only [hlt, ↓reduceIte, hidx, clone_packet_int, hpush, hi1, bind_ok, hres]
    · rw [hnext'v, hnext1v, hi1v, List.append_assoc]
      congr 1
      have hlen_t : i.val < (table.val.take pos.val).length := by simp; omega
      rw [List.drop_eq_getElem_cons hlen_t]
      simp [List.getElem_take]

private theorem live_int_copy_suffix1
    (table : alloc.vec.Vec hpcc.HpccPacketInt) (hroom : table.val.length < Usize.max) :
    ∀ (n : Nat) (next : alloc.vec.Vec hpcc.HpccPacketInt) (i : Usize),
      i.val + n = table.val.length →
      next.val.length = i.val + 1 →
      ∃ next', hpcc.live_int_insert_loop0_loop1 table next i = ok next' ∧
        next'.val = next.val ++ table.val.drop i.val := by
  intro n
  induction n with
  | zero =>
    intro next i hi _
    have hge : ¬(i < alloc.vec.Vec.len table) := by
      intro hlt; have := (UScalar.lt_equiv _ _).mp hlt; rw [vec_len_val] at this; omega
    refine ⟨next, ?_, ?_⟩
    · unfold hpcc.live_int_insert_loop0_loop1; simp [hge]
    · simp [List.drop_eq_nil_of_le (show table.val.length ≤ i.val by omega)]
  | succ n ih =>
    intro next i hi hnext
    have hlt_tab : i.val < table.val.length := by omega
    have hidx := vec_index_usize_eq table i hlt_tab
    obtain ⟨next1, hpush, hnext1v⟩ := Protocols.success
      (alloc.vec.Vec.push_spec next table.val[i.val] (by omega))
    obtain ⟨i1, hi1, hi1v⟩ := usize_add i 1#usize (by
      rw [show (1#usize).val = 1 from rfl]; omega)
    rw [show (1#usize).val = 1 from rfl] at hi1v
    obtain ⟨next', hres, hnext'v⟩ := ih next1 i1 (by omega)
      (by rw [hnext1v]; simp [hnext, hi1v])
    refine ⟨next', ?_, ?_⟩
    · unfold hpcc.live_int_insert_loop0_loop1
      have hlt : i < alloc.vec.Vec.len table := (UScalar.lt_equiv _ _).mpr (by rw [vec_len_val]; exact hlt_tab)
      simp only [hlt, ↓reduceIte, hidx, clone_packet_int, hpush, hi1, bind_ok, hres]
    · rw [hnext'v, hnext1v, hi1v, List.append_assoc, List.singleton_append,
        ← List.drop_eq_getElem_cons hlt_tab]

private theorem live_int_copy_suffix3
    (table : alloc.vec.Vec hpcc.HpccPacketInt) (hroom : table.val.length < Usize.max) :
    ∀ (n : Nat) (next : alloc.vec.Vec hpcc.HpccPacketInt) (i : Usize),
      i.val + n = table.val.length →
      next.val.length = i.val + 1 →
      ∃ next', hpcc.live_int_insert_loop0_loop3 table next i = ok next' ∧
        next'.val = next.val ++ table.val.drop i.val := by
  intro n
  induction n with
  | zero =>
    intro next i hi _
    have hge : ¬(i < alloc.vec.Vec.len table) := by
      intro hlt; have := (UScalar.lt_equiv _ _).mp hlt; rw [vec_len_val] at this; omega
    refine ⟨next, ?_, ?_⟩
    · unfold hpcc.live_int_insert_loop0_loop3; simp [hge]
    · simp [List.drop_eq_nil_of_le (show table.val.length ≤ i.val by omega)]
  | succ n ih =>
    intro next i hi hnext
    have hlt_tab : i.val < table.val.length := by omega
    have hidx := vec_index_usize_eq table i hlt_tab
    obtain ⟨next1, hpush, hnext1v⟩ := Protocols.success
      (alloc.vec.Vec.push_spec next table.val[i.val] (by omega))
    obtain ⟨i1, hi1, hi1v⟩ := usize_add i 1#usize (by
      rw [show (1#usize).val = 1 from rfl]; omega)
    rw [show (1#usize).val = 1 from rfl] at hi1v
    obtain ⟨next', hres, hnext'v⟩ := ih next1 i1 (by omega)
      (by rw [hnext1v]; simp [hnext, hi1v])
    refine ⟨next', ?_, ?_⟩
    · unfold hpcc.live_int_insert_loop0_loop3
      have hlt : i < alloc.vec.Vec.len table := (UScalar.lt_equiv _ _).mpr (by rw [vec_len_val]; exact hlt_tab)
      simp only [hlt, ↓reduceIte, hidx, clone_packet_int, hpush, hi1, bind_ok, hres]
    · rw [hnext'v, hnext1v, hi1v, List.append_assoc, List.singleton_append,
        ← List.drop_eq_getElem_cons hlt_tab]

private theorem insert_preserves_sorted
    {xs : List hpcc.HpccPacketInt} {r : hpcc.HpccPacketInt} {p : Nat}
    (hsorted : StrictlySortedBy (fun x => x.payload.val) xs)
    (hp : p ≤ xs.length)
    (hbefore : ∀ j (hj : j < p), xs[j].payload.val < r.payload.val)
    (hafter : ∀ j (hj : j < xs.length), p ≤ j → r.payload.val < xs[j].payload.val) :
    StrictlySortedBy (fun x => x.payload.val) (xs.take p ++ [r] ++ xs.drop p) := by
  intro i j hi hj hij
  have hlen_take : (xs.take p).length = p := List.length_take_of_le hp
  have hget : ∀ k (hk : k < (xs.take p ++ [r] ++ xs.drop p).length),
      (xs.take p ++ [r] ++ xs.drop p)[k] =
        if hk1 : k < p then xs[k]'(by omega)
        else if hk2 : k = p then r
        else xs[k - 1]'(by simp only [List.length_append, List.length_singleton,
          List.length_drop, hlen_take] at hk; omega) := by
    intro k hk
    by_cases hkp : k < (xs.take p ++ [r]).length
    · rw [List.getElem_append_left hkp]
      by_cases hk1 : k < p
      · rw [List.getElem_append_left (by omega)]
        simp [hk1, List.getElem_take]
      · rw [List.getElem_append_right (by omega)]
        have hk2 : k = p := by simp [hlen_take] at hkp; omega
        simp [hlen_take, hk2]
    · rw [List.getElem_append_right (by omega)]
      have hnot1 : ¬(k < p) := by simp [hlen_take] at hkp; omega
      have hnot2 : k ≠ p := by simp [hlen_take] at hkp; omega
      simp only [List.length_append, List.length_singleton, hlen_take, hnot1, hnot2,
        ↓reduceDIte, List.getElem_drop]
      congr 1; omega
  rw [hget i hi, hget j hj]
  by_cases hi1 : i < p <;> by_cases hj1 : j < p
  · simp only [hi1, hj1, ↓reduceDIte]; exact hsorted i j (by omega) (by omega) hij
  · by_cases hj2 : j = p
    · subst hj2; simp only [hi1, Nat.lt_irrefl, ↓reduceDIte]; exact hbefore i hi1
    · simp only [hi1, hj1, hj2, ↓reduceDIte]; exact hsorted i (j - 1) (by omega) (by
        simp only [List.length_append, List.length_singleton, List.length_drop, hlen_take] at hj; omega) (by omega)
  · omega
  · by_cases hi2 : i = p
    · have hj2 : j ≠ p := by omega
      subst hi2
      simp only [Nat.lt_irrefl, hj1, hj2, ↓reduceDIte]
      exact hafter (j - 1) (by
        simp only [List.length_append, List.length_singleton, List.length_drop, hlen_take] at hj; omega) (by omega)
    · have hj2 : j ≠ p := by omega
      simp only [hi1, hj1, hi2, hj2, ↓reduceDIte]
      exact hsorted (i - 1) (j - 1) (by
        simp only [List.length_append, List.length_singleton, List.length_drop, hlen_take] at hi; omega) (by
        simp only [List.length_append, List.length_singleton, List.length_drop, hlen_take] at hj; omega) (by omega)

private theorem live_int_insert_loop0_spec
    (table : alloc.vec.Vec hpcc.HpccPacketInt) (record : hpcc.HpccPacketInt)
    (hsorted : StrictlySortedBy (fun x => x.payload.val) table.val)
    (hroom : table.val.length < Usize.max) :
    ∀ (n : Nat) (pos : Usize) (hpos : pos.val + n = table.val.length),
      (∀ j (hj : j < pos.val), (table.val[j]'(by omega)).payload.val < record.payload.val) →
      ∃ inserted next, hpcc.live_int_insert_loop0 table record pos = ok (inserted, next) ∧
        (if ∃ e ∈ table.val, e.payload = record.payload then
           inserted = false ∧ next = table
         else
           inserted = true ∧
           StrictlySortedBy (fun x => x.payload.val) next.val ∧
           ∃ p ≤ table.val.length,
             next.val = table.val.take p ++ [record] ++ table.val.drop p) := by
  intro n
  induction n with
  | zero =>
    intro pos hpos hbefore
    have hge : ¬(pos < alloc.vec.Vec.len table) := by
      intro hlt; have := (UScalar.lt_equiv _ _).mp hlt; rw [vec_len_val] at this; omega
    have hnotmem : ¬(∃ e ∈ table.val, e.payload = record.payload) := by
      rintro ⟨e, he, heq⟩
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem he
      have := hbefore j (by omega)
      have := congrArg UScalar.val heq
      omega
    obtain ⟨cap, hcap, _⟩ := usize_add (alloc.vec.Vec.len table) 1#usize (by
      rw [vec_len_val, show (1#usize).val = 1 from rfl]; omega)
    obtain ⟨next1, hpre, hpre_v⟩ := live_int_copy_prefix2 table pos (by omega) pos.val
      (alloc.vec.Vec.with_capacity hpcc.HpccPacketInt cap) 0#usize (by simp) (by simp [vec_with_capacity_val]) (by omega)
    simp only [show (0#usize).val = 0 from rfl, vec_with_capacity_val, List.nil_append, List.drop_zero] at hpre_v
    obtain ⟨next2, hpush, hnext2v⟩ := Protocols.success (alloc.vec.Vec.push_spec next1 record (by
      rw [hpre_v, List.length_take_of_le (by omega)]; omega))
    obtain ⟨next3, hsuf, hnext3v⟩ := live_int_copy_suffix3 table hroom 0 next2 pos (by omega) (by
      rw [hnext2v, List.length_append, hpre_v, List.length_take_of_le (by omega)]; simp)
    refine ⟨true, next3, ?_, ?_⟩
    · unfold hpcc.live_int_insert_loop0
      simp only [hge, ↓reduceIte, hcap, hpre, bind_ok]
      simp [hpush, hsuf]
    · simp only [hnotmem, ↓reduceIte, true_and]
      have heq_list : next3.val = table.val.take pos.val ++ [record] ++ table.val.drop pos.val := by
        rw [hnext3v, hnext2v, hpre_v]
      refine ⟨?_, pos.val, by omega, heq_list⟩
      rw [heq_list]
      exact insert_preserves_sorted hsorted (by omega) hbefore (fun j hj hge' => by omega)
  | succ n ih =>
    intro pos hpos hbefore
    have hlt_tab : pos.val < table.val.length := by omega
    have hidx := vec_index_usize_eq table pos hlt_tab
    by_cases heq : table.val[pos.val].payload = record.payload
    · have hmem : ∃ e ∈ table.val, e.payload = record.payload :=
        ⟨table.val[pos.val], List.getElem_mem hlt_tab, heq⟩
      refine ⟨false, table, ?_, ?_⟩
      · unfold hpcc.live_int_insert_loop0
        have hlt : pos < alloc.vec.Vec.len table := (UScalar.lt_equiv _ _).mpr (by rw [vec_len_val]; exact hlt_tab)
        simp only [hlt, ↓reduceIte, hidx, bind_ok, heq]
      · simp [hmem]
    · by_cases hgt : table.val[pos.val].payload > record.payload
      · have hgtv : record.payload.val < table.val[pos.val].payload.val := (UScalar.lt_equiv _ _).mp hgt
        have hafter : ∀ j (hj : j < table.val.length), pos.val ≤ j →
            record.payload.val < table.val[j].payload.val := by
          intro j hj hle
          rcases Nat.eq_or_lt_of_le hle with rfl | hlt'
          · exact hgtv
          · exact Nat.lt_trans hgtv (hsorted pos.val j hlt_tab hj hlt')
        have hnotmem : ¬(∃ e ∈ table.val, e.payload = record.payload) := by
          rintro ⟨e, he, heq'⟩
          obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem he
          have hv := congrArg UScalar.val heq'
          by_cases hlt' : j < pos.val
          · have := hbefore j hlt'; omega
          · have := hafter j hj (by omega); omega
        obtain ⟨cap, hcap, _⟩ := usize_add (alloc.vec.Vec.len table) 1#usize (by
          rw [vec_len_val, show (1#usize).val = 1 from rfl]; omega)
        obtain ⟨next1, hpre, hpre_v⟩ := live_int_copy_prefix0 table pos (by omega) pos.val
          (alloc.vec.Vec.with_capacity hpcc.HpccPacketInt cap) 0#usize (by simp) (by simp [vec_with_capacity_val]) (by omega)
        simp only [show (0#usize).val = 0 from rfl, vec_with_capacity_val, List.nil_append, List.drop_zero] at hpre_v
        obtain ⟨next2, hpush, hnext2v⟩ := Protocols.success (alloc.vec.Vec.push_spec next1 record (by
          rw [hpre_v, List.length_take_of_le (by omega)]; omega))
        obtain ⟨next3, hsuf, hnext3v⟩ := live_int_copy_suffix1 table hroom (n + 1) next2 pos (by omega) (by
          rw [hnext2v, List.length_append, hpre_v, List.length_take_of_le (by omega)]; simp)
        refine ⟨true, next3, ?_, ?_⟩
        · unfold hpcc.live_int_insert_loop0
          have hlt : pos < alloc.vec.Vec.len table := (UScalar.lt_equiv pos (alloc.vec.Vec.len table)).mpr (by rw [vec_len_val]; exact hlt_tab)
          simp only [hlt, ↓reduceIte, hidx, heq, hgt, hcap, hpre, bind_ok]
          simp [hpush, hsuf]
        · simp only [hnotmem, ↓reduceIte, true_and]
          have heq_list : next3.val = table.val.take pos.val ++ [record] ++ table.val.drop pos.val := by
            rw [hnext3v, hnext2v, hpre_v]
          refine ⟨?_, pos.val, by omega, heq_list⟩
          rw [heq_list]
          exact insert_preserves_sorted hsorted (by omega) hbefore hafter
      · have hlt_key : table.val[pos.val].payload.val < record.payload.val := by
          have hne_v : table.val[pos.val].payload.val ≠ record.payload.val :=
            fun h => heq ((UScalar.eq_equiv _ _).mpr h)
          have hle_v : table.val[pos.val].payload.val ≤ record.payload.val := by
            have := (UScalar.lt_equiv record.payload table.val[pos.val].payload).not.mp hgt; omega
          omega
        obtain ⟨pos1, hpos1, hpos1v⟩ := usize_add pos 1#usize (by
          rw [show (1#usize).val = 1 from rfl]; omega)
        rw [show (1#usize).val = 1 from rfl] at hpos1v
        have hbefore1 : ∀ j (hj : j < pos1.val), (table.val[j]'(by omega)).payload.val < record.payload.val := by
          intro j hj
          by_cases hj' : j < pos.val
          · exact hbefore j hj'
          · have : j = pos.val := by omega
            subst this; exact hlt_key
        obtain ⟨ins, next, hres, hspec⟩ := ih pos1 (by omega) hbefore1
        refine ⟨ins, next, ?_, hspec⟩
        unfold hpcc.live_int_insert_loop0
        have hlt : pos < alloc.vec.Vec.len table := (UScalar.lt_equiv _ _).mpr (by rw [vec_len_val]; exact hlt_tab)
        simp only [hlt, ↓reduceIte, hidx, heq, hgt, hpos1, bind_ok, hres]

theorem live_int_insert_spec
    (table : alloc.vec.Vec hpcc.HpccPacketInt) (record : hpcc.HpccPacketInt)
    (hsorted : StrictlySortedBy (fun x => x.payload.val) table.val)
    (hroom : table.val.length < Usize.max) :
    ∃ inserted next, hpcc.live_int_insert table record = ok (inserted, next) ∧
      (if ∃ e ∈ table.val, e.payload = record.payload then
         inserted = false ∧ next = table
       else
         inserted = true ∧
         StrictlySortedBy (fun x => x.payload.val) next.val ∧
         ∃ p ≤ table.val.length,
           next.val = table.val.take p ++ [record] ++ table.val.drop p) :=
  live_int_insert_loop0_spec table record hsorted hroom table.val.length 0#usize
    (by simp) (fun j hj => by simp at hj)

private theorem live_int_remove_copy
    (table : alloc.vec.Vec hpcc.HpccPacketInt) (pos : Usize)
    (hpos : pos.val < table.val.length) :
    ∀ (n : Nat) (next : alloc.vec.Vec hpcc.HpccPacketInt) (i : Usize),
      i.val + n = table.val.length →
      next.val.length = (if i.val ≤ pos.val then i.val else i.val - 1) →
      ∃ next', hpcc.live_int_remove_loop0_loop0 table pos next i = ok next' ∧
        next'.val = next.val ++
          (if i.val ≤ pos.val then
             (table.val.take pos.val).drop i.val ++ table.val.drop (pos.val + 1)
           else table.val.drop i.val) := by
  intro n
  induction n with
  | zero =>
    intro next i hi _
    have hge : ¬(i < alloc.vec.Vec.len table) := by
      intro hlt; have := (UScalar.lt_equiv _ _).mp hlt; rw [vec_len_val] at this; omega
    refine ⟨next, ?_, ?_⟩
    · unfold hpcc.live_int_remove_loop0_loop0; simp [hge]
    · have hgt : ¬(i.val ≤ pos.val) := by omega
      simp [hgt, List.drop_eq_nil_of_le (show table.val.length ≤ i.val by omega)]
  | succ n ih =>
    intro next i hi hnext
    have hlt_tab : i.val < table.val.length := by omega
    have hlen_max : table.val.length ≤ Usize.max := by
      have := table.property; omega
    obtain ⟨i2, hi2, hi2v⟩ := usize_add i 1#usize (by
      rw [show (1#usize).val = 1 from rfl]; omega)
    rw [show (1#usize).val = 1 from rfl] at hi2v
    by_cases heq_ip : i = pos
    · have hne_b : (i != pos) = false := by simp [heq_ip]
      have heq : i.val = pos.val := congrArg UScalar.val heq_ip
      obtain ⟨next', hres, hnext'v⟩ := ih next i2 (by omega) (by
        rw [hnext, hi2v]; split <;> split <;> omega)
      refine ⟨next', ?_, ?_⟩
      · unfold hpcc.live_int_remove_loop0_loop0
        have hlt : i < alloc.vec.Vec.len table := (UScalar.lt_equiv _ _).mpr (by rw [vec_len_val]; exact hlt_tab)
        simp only [hlt, ↓reduceIte, hne_b, Bool.false_eq_true, hi2, bind_ok, hres]
      · rw [hnext'v, hi2v, heq]
        have h2 : ¬(pos.val + 1 ≤ pos.val) := by omega
        simp [h2]
    · have hne_b : (i != pos) = true := by simp [heq_ip]
      have hne_nat : i.val ≠ pos.val := fun h => heq_ip ((UScalar.eq_equiv _ _).mpr h)
      have hidx := vec_index_usize_eq table i hlt_tab
      obtain ⟨next1, hpush, hnext1v⟩ := Protocols.success
        (alloc.vec.Vec.push_spec next table.val[i.val] (by split at hnext <;> omega))
      obtain ⟨next', hres, hnext'v⟩ := ih next1 i2 (by omega) (by
        rw [hnext1v, List.length_append, List.length_singleton, hnext, hi2v]
        split <;> split <;> omega)
      refine ⟨next', ?_, ?_⟩
      · unfold hpcc.live_int_remove_loop0_loop0
        have hlt : i < alloc.vec.Vec.len table := (UScalar.lt_equiv _ _).mpr (by rw [vec_len_val]; exact hlt_tab)
        simp only [hlt, ↓reduceIte, hne_b, hidx, clone_packet_int, hpush, hi2, bind_ok, hres]
      · rw [hnext'v, hnext1v, hi2v]
        by_cases hle : i.val ≤ pos.val
        · have hlt_p : i.val < pos.val := by omega
          have hle1 : i.val + 1 ≤ pos.val := by omega
          simp only [hle, hle1, ↓reduceIte, List.append_assoc]
          congr 1
          have hlt_take : i.val < (table.val.take pos.val).length := by simp; omega
          rw [List.drop_eq_getElem_cons hlt_take]
          simp [List.getElem_take]
        · have hgt1 : ¬(i.val + 1 ≤ pos.val) := by omega
          simp only [hle, hgt1, ↓reduceIte, List.append_assoc]
          congr 1
          rw [List.singleton_append, ← List.drop_eq_getElem_cons hlt_tab]

private theorem remove_preserves_sorted
    {xs : List hpcc.HpccPacketInt} {p : Nat}
    (hsorted : StrictlySortedBy (fun x => x.payload.val) xs)
    (hp : p < xs.length) :
    StrictlySortedBy (fun x => x.payload.val) (xs.take p ++ xs.drop (p + 1)) := by
  intro i j hi hj hij
  have hlen_take : (xs.take p).length = p := List.length_take_of_le (by omega)
  have hget : ∀ k (hk : k < (xs.take p ++ xs.drop (p + 1)).length),
      (xs.take p ++ xs.drop (p + 1))[k] =
        if hk1 : k < p then xs[k]'(by omega)
        else xs[k + 1]'(by simp only [List.length_append, List.length_drop, hlen_take] at hk; omega) := by
    intro k hk
    by_cases hk1 : k < p
    · rw [List.getElem_append_left (by omega)]
      simp [hk1, List.getElem_take]
    · rw [List.getElem_append_right (by omega)]
      simp only [hlen_take, hk1, ↓reduceDIte, List.getElem_drop]
      congr 1; omega
  rw [hget i hi, hget j hj]
  by_cases hi1 : i < p <;> by_cases hj1 : j < p
  · simp only [hi1, hj1, ↓reduceDIte]; exact hsorted i j (by omega) (by omega) hij
  · simp only [hi1, hj1, ↓reduceDIte]
    exact hsorted i (j + 1) (by omega) (by
      simp only [List.length_append, List.length_drop, hlen_take] at hj; omega) (by omega)
  · omega
  · simp only [hi1, hj1, ↓reduceDIte]
    exact hsorted (i + 1) (j + 1) (by
      simp only [List.length_append, List.length_drop, hlen_take] at hi; omega) (by
      simp only [List.length_append, List.length_drop, hlen_take] at hj; omega) (by omega)

private theorem live_int_remove_loop0_spec
    (table : alloc.vec.Vec hpcc.HpccPacketInt) (payload : event.PayloadId)
    (hsorted : StrictlySortedBy (fun x => x.payload.val) table.val) :
    ∀ (n : Nat) (pos : Usize) (hpos : pos.val + n = table.val.length),
      (∀ j (hj : j < pos.val), (table.val[j]'(by omega)).payload.val < payload.val) →
      ∃ removed next, hpcc.live_int_remove_loop0 table payload pos = ok (removed, next) ∧
        (match removed with
         | none => next = table ∧ ∀ e ∈ table.val, e.payload ≠ payload
         | some r =>
           ∃ p, ∃ (hp : p < table.val.length),
             r = table.val[p] ∧ r.payload = payload ∧
             next.val = table.val.take p ++ table.val.drop (p + 1) ∧
             StrictlySortedBy (fun x => x.payload.val) next.val) := by
  intro n
  induction n with
  | zero =>
    intro pos hpos hbefore
    have hge : ¬(pos < alloc.vec.Vec.len table) := by
      intro hlt; have := (UScalar.lt_equiv _ _).mp hlt; rw [vec_len_val] at this; omega
    refine ⟨none, table, ?_, rfl, ?_⟩
    · unfold hpcc.live_int_remove_loop0; simp [hge]
    · intro e he heq
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem he
      have := hbefore j (by omega)
      have := congrArg UScalar.val heq
      omega
  | succ n ih =>
    intro pos hpos hbefore
    have hlt_tab : pos.val < table.val.length := by omega
    have hidx := vec_index_usize_eq table pos hlt_tab
    by_cases heq : table.val[pos.val].payload = payload
    · obtain ⟨cap, hcap, _⟩ := usize_sub (alloc.vec.Vec.len table) 1#usize (by
        rw [vec_len_val, show (1#usize).val = 1 from rfl]; omega)
      obtain ⟨next1, hcopy, hcopyv⟩ := live_int_remove_copy table pos hlt_tab
        table.val.length (alloc.vec.Vec.with_capacity hpcc.HpccPacketInt cap) 0#usize
        (by simp) (by simp [vec_with_capacity_val])
      simp only [show (0#usize).val = 0 from rfl, Nat.zero_le, ↓reduceIte,
        vec_with_capacity_val, List.nil_append, List.drop_zero] at hcopyv
      refine ⟨some table.val[pos.val], next1, ?_, ?_⟩
      · unfold hpcc.live_int_remove_loop0
        have hlt : pos < alloc.vec.Vec.len table := (UScalar.lt_equiv _ _).mpr (by rw [vec_len_val]; exact hlt_tab)
        simp only [hlt, ↓reduceIte, hidx, heq, clone_packet_int, hcap, hcopy, bind_ok]
      · refine ⟨pos.val, hlt_tab, rfl, heq, hcopyv, ?_⟩
        rw [hcopyv]
        exact remove_preserves_sorted hsorted hlt_tab
    · by_cases hgt : table.val[pos.val].payload > payload
      · have hgtv : payload.val < table.val[pos.val].payload.val := (UScalar.lt_equiv _ _).mp hgt
        refine ⟨none, table, ?_, rfl, ?_⟩
        · unfold hpcc.live_int_remove_loop0
          have hlt : pos < alloc.vec.Vec.len table := (UScalar.lt_equiv _ _).mpr (by rw [vec_len_val]; exact hlt_tab)
          simp only [hlt, ↓reduceIte, hidx, heq, hgt, bind_ok]
        · intro e he heq'
          obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem he
          have hv := congrArg UScalar.val heq'
          by_cases hlt' : j < pos.val
          · have := hbefore j hlt'; omega
          · rcases Nat.eq_or_lt_of_le (show pos.val ≤ j by omega) with rfl | hgt'
            · omega
            · have := hsorted pos.val j hlt_tab hj hgt'; dsimp only at this; omega
      · have hlt_key : table.val[pos.val].payload.val < payload.val := by
          have hne_v : table.val[pos.val].payload.val ≠ payload.val :=
            fun h => heq ((UScalar.eq_equiv _ _).mpr h)
          have hle_v : table.val[pos.val].payload.val ≤ payload.val := by
            have := (UScalar.lt_equiv payload table.val[pos.val].payload).not.mp hgt; omega
          omega
        have hlen_max : table.val.length ≤ Usize.max := by
          have := table.property; omega
        obtain ⟨pos1, hpos1, hpos1v⟩ := usize_add pos 1#usize (by
          rw [show (1#usize).val = 1 from rfl]; omega)
        rw [show (1#usize).val = 1 from rfl] at hpos1v
        have hbefore1 : ∀ j (hj : j < pos1.val), (table.val[j]'(by omega)).payload.val < payload.val := by
          intro j hj
          by_cases hj' : j < pos.val
          · exact hbefore j hj'
          · have : j = pos.val := by omega
            subst this; exact hlt_key
        obtain ⟨rem, next, hres, hspec⟩ := ih pos1 (by omega) hbefore1
        refine ⟨rem, next, ?_, hspec⟩
        unfold hpcc.live_int_remove_loop0
        have hlt : pos < alloc.vec.Vec.len table := (UScalar.lt_equiv _ _).mpr (by rw [vec_len_val]; exact hlt_tab)
        simp only [hlt, ↓reduceIte, hidx, heq, hgt, hpos1, bind_ok, hres]

theorem live_int_remove_spec
    (table : alloc.vec.Vec hpcc.HpccPacketInt) (payload : event.PayloadId)
    (hsorted : StrictlySortedBy (fun x => x.payload.val) table.val) :
    ∃ removed next, hpcc.live_int_remove table payload = ok (removed, next) ∧
      (match removed with
       | none => next = table ∧ ∀ e ∈ table.val, e.payload ≠ payload
       | some r =>
         ∃ p, ∃ (hp : p < table.val.length),
           r = table.val[p] ∧ r.payload = payload ∧
           next.val = table.val.take p ++ table.val.drop (p + 1) ∧
           StrictlySortedBy (fun x => x.payload.val) next.val) :=
  live_int_remove_loop0_spec table payload hsorted table.val.length 0#usize
    (by simp) (fun j hj => by simp at hj)

private theorem history_index_loop_spec
    (histories : Slice hpcc.HpccSenderHistory) (flow : event.FlowId)
    (hsorted : StrictlySortedBy (fun x => x.flow.val) histories.val) :
    ∀ (n : Nat) (pos : Usize) (hpos : pos.val + n = histories.val.length),
      (∀ j (hj : j < pos.val), (histories.val[j]'(by omega)).flow.val < flow.val) →
      ∃ res, hpcc.history_index_loop histories flow pos = ok res ∧
        (match res with
         | none => ∀ e ∈ histories.val, e.flow ≠ flow
         | some idx =>
           ∃ (hi : idx.val < histories.val.length), histories.val[idx.val].flow = flow) := by
  intro n
  induction n with
  | zero =>
    intro pos hpos hbefore
    have hge : ¬(pos < Slice.len histories) := by
      intro hlt; have := (UScalar.lt_equiv _ _).mp hlt; rw [slice_len_val] at this; omega
    refine ⟨none, ?_, ?_⟩
    · unfold hpcc.history_index_loop; simp [hge]
    · intro e he heq
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem he
      have := hbefore j (by omega)
      have := congrArg UScalar.val heq
      omega
  | succ n ih =>
    intro pos hpos hbefore
    have hlt_h : pos.val < histories.val.length := by omega
    have hidx := slice_index_usize_eq histories pos hlt_h
    by_cases heq : histories.val[pos.val].flow = flow
    · refine ⟨some pos, ?_, hlt_h, heq⟩
      unfold hpcc.history_index_loop
      have hlt : pos < Slice.len histories := (UScalar.lt_equiv _ _).mpr (by rw [slice_len_val]; exact hlt_h)
      simp only [hlt, ↓reduceIte, hidx, heq, bind_ok]
    · by_cases hgt : histories.val[pos.val].flow > flow
      · have hgtv : flow.val < histories.val[pos.val].flow.val := (UScalar.lt_equiv _ _).mp hgt
        refine ⟨none, ?_, ?_⟩
        · unfold hpcc.history_index_loop
          have hlt : pos < Slice.len histories := (UScalar.lt_equiv _ _).mpr (by rw [slice_len_val]; exact hlt_h)
          simp only [hlt, ↓reduceIte, hidx, heq, hgt, bind_ok]
        · intro e he heq'
          obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem he
          have hv := congrArg UScalar.val heq'
          by_cases hlt' : j < pos.val
          · have := hbefore j hlt'; omega
          · rcases Nat.eq_or_lt_of_le (show pos.val ≤ j by omega) with rfl | hgt'
            · omega
            · have := hsorted pos.val j hlt_h hj hgt'; dsimp only at this; omega
      · have hlt_key : histories.val[pos.val].flow.val < flow.val := by
          have hne_v : histories.val[pos.val].flow.val ≠ flow.val :=
            fun h => heq ((UScalar.eq_equiv _ _).mpr h)
          have hle_v : histories.val[pos.val].flow.val ≤ flow.val := by
            have := (UScalar.lt_equiv flow histories.val[pos.val].flow).not.mp hgt; omega
          omega
        have hlen_max : histories.val.length ≤ Usize.max := by
          have := histories.property; omega
        obtain ⟨pos1, hpos1, hpos1v⟩ := usize_add pos 1#usize (by
          rw [show (1#usize).val = 1 from rfl]; omega)
        rw [show (1#usize).val = 1 from rfl] at hpos1v
        have hbefore1 : ∀ j (hj : j < pos1.val), (histories.val[j]'(by omega)).flow.val < flow.val := by
          intro j hj
          by_cases hj' : j < pos.val
          · exact hbefore j hj'
          · have : j = pos.val := by omega
            subst this; exact hlt_key
        obtain ⟨res, hres, hspec⟩ := ih pos1 (by omega) hbefore1
        refine ⟨res, ?_, hspec⟩
        unfold hpcc.history_index_loop
        have hlt : pos < Slice.len histories := (UScalar.lt_equiv _ _).mpr (by rw [slice_len_val]; exact hlt_h)
        simp only [hlt, ↓reduceIte, hidx, heq, hgt, hpos1, bind_ok, hres]

theorem history_index_spec
    (histories : Slice hpcc.HpccSenderHistory) (flow : event.FlowId)
    (hsorted : StrictlySortedBy (fun x => x.flow.val) histories.val) :
    ∃ res, hpcc.history_index histories flow = ok res ∧
      (match res with
       | none => ∀ e ∈ histories.val, e.flow ≠ flow
       | some idx =>
         ∃ (hi : idx.val < histories.val.length), histories.val[idx.val].flow = flow) :=
  history_index_loop_spec histories flow hsorted histories.val.length 0#usize
    (by simp) (fun j hj => by simp at hj)

end HpccProof
