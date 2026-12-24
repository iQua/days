import Proof.Selective.Sender

/-!
# What an ACK does to the sets of a sender

The body of `apply_selective_ack`, after its checks of the header: the frontier moves, the acknowledged packets come in, the
repairs that they answer go, and the timeout starts again if the frontier has moved.
-/

namespace SelectiveProof

open Aeneas Aeneas.Std Result Protocols RustTime RustTime.image RustTime.roce
  RustTime.roce_selective SelectiveSpec

/-- Core body of `apply_selective_ack` after validating `cack_ord`, `trigger_ord`, `sack_base_ord`,
and `legal_ack_anchor`. Factored so both the `acknowledgment = total_bytes` and
`acknowledgment % mtu_bytes = 0` branches share one proof. -/
theorem apply_selective_ack_core {g r s} (h : SenderInv g r s) (hcm : CursorLeMin s)
    (hdr : RoceSelectiveAckHeader) (cackU trigU sackBaseU nowNs : U64)
    (hleg : legalAckAnchor cackU.val trigU.val sackBaseU.val s.high_ord.val s.reorder_packets.val = true) :
    let baseUna := max s.una_ord.val cackU.val
    let rawEv := insertOrd trigU.val (decodeSackBits sackBaseU.val hdr.sack_bitmap.val)
    let inFlight := rawEv.filter (fun x => decide (baseUna ≤ x ∧ x < s.high_ord.val))
    let merged := unionOrd (filterGe baseUna (sliceSet s.acked s.una_ord.val s.high_ord.val)) inFlight
    let cp := closePrefix baseUna s.high_ord.val merged
    ∃ (res : core.result.Result (Option SelectiveAckUpdate) Unit) (r' : RoceGenerator) (s' : RoceSelectiveSenderState),
      (if s.exhausted then
        ok (core.result.Result.Ok (E := Unit) (some
          ({ old_una_ord := s.una_ord, old_snd_una := r.snd_una, trigger_ord := trigU,
             una_advanced := false, superseded_deadline_ns := none, armed_deadline_ns := none } : SelectiveAckUpdate)), r, s)
       else do
        let (i2, sA, sR, i3) ←
          if cackU > s.una_ord then do
            let (_, s2) ← ring_clear_range s.acked s.una_ord cackU
            let (cleared_repairs, s3) ← ring_clear_range s.pending_repairs s.una_ord cackU
            let i4 ← s.pending_repair_count - cleared_repairs
            ok (cackU, s2, s3, i4)
          else ok (s.una_ord, s.acked, s.pending_repairs, s.pending_repair_count)
        let (s2, s3, i4) ←
          if trigU >= i2 then
            if trigU < s.high_ord then do
              let (_, s4) ← ring_set sA trigU
              let (b1, s5) ← ring_clear sR trigU
              let i5 ← if b1 then i3 - 1#u32 else ok i3
              ok (s4, s5, i5)
            else ok (sA, sR, i3)
          else ok (sA, sR, i3)
        let (s4, s5, i5) ← ring_or_sack s2 s3 i4 sackBaseU hdr.sack_bitmap i2 s.high_ord
        let (new_una_ord, s6) ← ring_close_prefix s4 i2 s.high_ord
        let (i6, s7, i7) ←
          if new_una_ord > i2 then do
            let (cleared, s8) ← ring_clear_range s5 i2 new_una_ord
            let i8 ← i5 - cleared
            ok (new_una_ord, s8, i8)
          else ok (i2, s5, i5)
        let i8 ← frontier_bytes r.pacer.mtu_bytes r.pacer.total_bytes i6
        let i9 ← if i7 = 0#u32 then ok i6 else if s.repair_cursor < i6 then ok i6 else ok s.repair_cursor
        if i6 > s.una_ord then do
          let superseded_deadline_ns ← if s.una_ord < s.high_ord then ok (some r.rto_deadline_ns) else ok none
          let o2 ← lift (U64.checked_add s.timer_generation 1#u64)
          let r0 ← core.option.Option.ok_or o2 ()
          let cf ← core.result.Result.Insts.CoreOpsTry.branch r0
          match cf with
          | .Continue val =>
            if i6 < s.high_ord then do
              let o3 ← lift (U64.checked_add nowNs r.rto_ns)
              let r1 ← core.option.Option.ok_or o3 ()
              let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
              match cf1 with
              | .Continue val1 =>
                ok (core.result.Result.Ok (E := Unit) (some
                  ({ old_una_ord := s.una_ord, old_snd_una := r.snd_una, trigger_ord := trigU,
                     una_advanced := (i6 > s.una_ord), superseded_deadline_ns, armed_deadline_ns := some val1 } : SelectiveAckUpdate)),
                  { r with snd_una := i8, rto_deadline_ns := val1 },
                  { s with
                    una_ord := i6, acked := s6, pending_repairs := s7, pending_repair_count := i7,
                    repair_cursor := i9, timer_generation := val, active_timer_generation := val, retry_count := 0#u32 })
              | .Break residual =>
                let r2 ← core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
                  (Option SelectiveAckUpdate) (core.convert.FromSame Unit) residual
                ok (r2, { r with snd_una := i8 },
                  { s with
                    una_ord := i6, acked := s6, pending_repairs := s7, pending_repair_count := i7,
                    repair_cursor := i9, timer_generation := val, retry_count := 0#u32 })
            else
              ok (core.result.Result.Ok (E := Unit) (some
                ({ old_una_ord := s.una_ord, old_snd_una := r.snd_una, trigger_ord := trigU,
                   una_advanced := (i6 > s.una_ord), superseded_deadline_ns, armed_deadline_ns := none } : SelectiveAckUpdate)),
                { r with snd_una := i8, rto_deadline_ns := 0#u64 },
                { s with
                  una_ord := i6, acked := s6, pending_repairs := s7, pending_repair_count := i7,
                  repair_cursor := i9, timer_generation := val, active_timer_generation := 0#u64, retry_count := 0#u32 })
          | .Break residual =>
            let r1 ← core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
              (Option SelectiveAckUpdate) (core.convert.FromSame Unit) residual
            ok (r1, { r with snd_una := i8 },
              { s with
                una_ord := i6, acked := s6, pending_repairs := s7, pending_repair_count := i7,
                repair_cursor := i9, retry_count := 0#u32 })
        else
          ok (core.result.Result.Ok (E := Unit) (some
            ({ old_una_ord := s.una_ord, old_snd_una := r.snd_una, trigger_ord := trigU,
               una_advanced := (i6 > s.una_ord), superseded_deadline_ns := none, armed_deadline_ns := none } : SelectiveAckUpdate)),
            { r with snd_una := i8 },
            { s with
              una_ord := i6, acked := s6, pending_repairs := s7, pending_repair_count := i7,
              repair_cursor := i9 })) = ok (res, r', s') ∧
      ((res = .Err () ∧ ¬(s.timer_generation.val + 1 ≤ U64.max ∧ nowNs.val + r.rto_ns.val ≤ U64.max)) ∨
      ∃ upd, res = .Ok (some upd) ∧ (upd.old_snd_una = r.snd_una ∧ upd.trigger_ord = trigU) ∧ SenderInv g r' s' ∧
      CursorLeMin s' ∧
      (if s.exhausted then r' = r ∧ s' = s ∧ upd.una_advanced = false ∧
          upd.superseded_deadline_ns = none ∧ upd.armed_deadline_ns = none
       else
        s'.una_ord.val = cp.1 ∧
        r'.snd_una.val = frontierBytes r.pacer.mtu_bytes.val r.pacer.total_bytes.val cp.1 ∧
        s'.high_ord = s.high_ord ∧
        sliceSet s'.acked s'.una_ord.val s'.high_ord.val = cp.2 ∧
        sliceSet s'.pending_repairs s'.una_ord.val s'.high_ord.val =
          diffOrd (filterGe cp.1 (sliceSet s.pending_repairs s.una_ord.val s.high_ord.val)) cp.2 ∧
        upd.una_advanced = decide (cp.1 > s.una_ord.val) ∧
        (cp.1 > s.una_ord.val →
          s'.retry_count = 0#u32 ∧
          s'.timer_generation.val = s.timer_generation.val + 1 ∧
          (if cp.1 < s.high_ord.val then
            s'.active_timer_generation = s'.timer_generation ∧
            r'.rto_deadline_ns.val = nowNs.val + r.rto_ns.val ∧
            upd.armed_deadline_ns = some r'.rto_deadline_ns
           else
            s'.active_timer_generation = 0#u64 ∧
            r'.rto_deadline_ns = 0#u64 ∧
            upd.armed_deadline_ns = none)) ∧
        (cp.1 = s.una_ord.val →
          s'.retry_count = s.retry_count ∧
          s'.timer_generation = s.timer_generation ∧
          s'.active_timer_generation = s.active_timer_generation ∧
          r'.rto_deadline_ns = r.rto_deadline_ns ∧
          upd.superseded_deadline_ns = none ∧
          upd.armed_deadline_ns = none) ∧
        (cp.1 > s.una_ord.val → upd.superseded_deadline_ns =
          (if s.una_ord < s.high_ord then some r.rto_deadline_ns else none)) ∧
        (∃ a b, r' = {r with snd_una := a, rto_deadline_ns := b}) ∧
        ∃ a b m n c i j k, s' = {s with
          una_ord := a, acked := b, pending_repairs := m, pending_repair_count := n, repair_cursor := c
          timer_generation := i, active_timer_generation := j, retry_count := k})) := by
  cases hexh : s.exhausted
  · simp only [Bool.false_eq_true, ↓reduceIte]
    have hack_full := h.acked_ring_full
    have hrep_ring := h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have hdisj0 := h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have hrc0 := h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    simp only [legalAckAnchor, Bool.and_eq_true, decide_eq_true_eq] at hleg
    have hcack_le_hi : cackU.val ≤ s.high_ord.val := hleg.1.1.1.1.1
    -- Step 1: advance baseUna to `max una_ord cack_ord`, clearing `[una_ord, baseUna)` from both bitmaps.
    have hstep1 : ∃ (baseU : U64) (sA sR : Slice U64) (rc1 : U32),
        (if cackU > s.una_ord then do
           let (_, s2) ← ring_clear_range s.acked s.una_ord cackU
           let (cleared_repairs, s3) ← ring_clear_range s.pending_repairs s.una_ord cackU
           let i4 ← s.pending_repair_count - cleared_repairs
           ok (cackU, s2, s3, i4)
         else ok (s.una_ord, s.acked, s.pending_repairs, s.pending_repair_count)) = ok (baseU, sA, sR, rc1) ∧
        baseU.val = max s.una_ord.val cackU.val ∧
        sA.length = s.acked.length ∧ sR.length = s.pending_repairs.length ∧
        RingInv sA baseU.val s.high_ord.val ∧ RingInv sR baseU.val s.high_ord.val ∧
        SliceDisjoint sA sR ∧
        sliceSet sA baseU.val s.high_ord.val = filterGe baseU.val (sliceSet s.acked s.una_ord.val s.high_ord.val) ∧
        sliceSet sR baseU.val s.high_ord.val = filterGe baseU.val (sliceSet s.pending_repairs s.una_ord.val s.high_ord.val) ∧
        rc1.val = (sliceSet sR baseU.val s.high_ord.val).length := by
      by_cases hgt : s.una_ord.val < cackU.val
      · have hgt' : cackU > s.una_ord := hgt
        obtain ⟨_, sA, hca, hlena, hringa, hseta, _⟩ :=
          ring_clear_range_refines s.acked s.una_ord cackU hack_full rfl (Nat.le_of_lt hgt)
        obtain ⟨clR, sR, hcr, hlenr, hringr, hsetr, hcntR⟩ :=
          ring_clear_range_refines s.pending_repairs s.una_ord cackU hrep_ring rfl (Nat.le_of_lt hgt)
        have hmin : min cackU.val s.high_ord.val = cackU.val := Nat.min_eq_left hcack_le_hi
        rw [hmin] at hringa hseta hringr hsetr hcntR
        obtain ⟨rc1, hrc1, vrc1, _⟩ := success (U32.sub_spec (x := s.pending_repair_count) (y := clR) (by omega))
        have hd1 : SliceDisjoint sA sR := by
          have hd0len := hdisj0.1
          refine ⟨by omega, fun wi hwi bi hbi => ?_⟩
          cases hba : sliceBit sA wi bi
          · simp
          · cases hbr : sliceBit sR wi bi
            · simp
            · exfalso
              obtain ⟨xa, hxa1, hxa2, hxaw, hxab⟩ := hringa.2.2.2.2 wi hwi bi hbi hba
              obtain ⟨xr, hxr1, hxr2, hxrw, hxrb⟩ := hringr.2.2.2.2 wi (by omega) bi hbi hbr
              have hma : mem xa (sliceSet sA cackU.val s.high_ord.val) = true := by
                rw [mem_sliceSet _ _ _ _ hringa.1, hxaw, hxab]; simp [hxa1, hxa2, hba]
              have hmr : mem xr (sliceSet sR cackU.val s.high_ord.val) = true := by
                rw [mem_sliceSet _ _ _ _ hringr.1, hxrw, hxrb]; simp [hxr1, hxr2, hbr]
              have heq := no_alias_after_wrap hringa.1 hringa.2.2.2.1 hxa1 hxa2 hxr1 hxr2
                (by rw [hxaw, ← hxrw, hlena, hlenr, hdisj0.1]) (hxab.trans hxrb.symm)
              subst heq
              rw [hseta, mem_filterGe] at hma; rw [hsetr, mem_filterGe] at hmr
              have hf := sliceSet_disjoint_of_SliceDisjoint hack_full hdisj0 xa
                ((Bool.and_eq_true _ _ |>.mp hma).2)
              rw [(Bool.and_eq_true _ _ |>.mp hmr).2] at hf; simp at hf
        exact ⟨cackU, sA, sR, rc1, by simp [hgt', hca, hcr, hrc1], by omega, hlena, hlenr,
          hringa, hringr, hd1, hseta, hsetr, by omega⟩
      · have hnot : ¬ cackU > s.una_ord := by rw [gt_iff_lt, UScalar.lt_equiv]; omega
        have hfg : ∀ (ws : Slice U64), RingInv ws s.una_ord.val s.high_ord.val →
            sliceSet ws s.una_ord.val s.high_ord.val = filterGe s.una_ord.val (sliceSet ws s.una_ord.val s.high_ord.val) := by
          intro ws hws
          apply sortedNodup_ext (sliceSet_sorted _ _ _) (filterGe_sorted _ (sliceSet_sorted _ _ _))
          intro x; rw [mem_filterGe, mem_sliceSet _ _ _ _ hws.1]
          by_cases hxr : s.una_ord.val ≤ x ∧ x < s.high_ord.val <;> simp [hxr]
        exact ⟨s.una_ord, s.acked, s.pending_repairs, s.pending_repair_count, by simp [hnot], by omega,
          rfl, rfl, hack_full, hrep_ring, hdisj0, hfg _ hack_full, hfg _ hrep_ring, hrc0⟩
    obtain ⟨baseU, sA1, sR1, rc1, hrun1, vbase, hlena1, hlenr1, hringa1, hringr1, hdisj1, hseta1, hsetr1, hrc1⟩ := hstep1
    -- Step 2: insert `trigU` into `sA1` and cancel from `sR1` if `baseU ≤ trigU < high_ord`.
    have hstep2 : ∃ (sA2 sR2 : Slice U64) (rc2 : U32),
        (if trigU >= baseU then
           if trigU < s.high_ord then do
             let (_, s4) ← ring_set sA1 trigU
             let (b1, s5) ← ring_clear sR1 trigU
             let i5 ← if b1 then rc1 - 1#u32 else ok rc1
             ok (s4, s5, i5)
           else ok (sA1, sR1, rc1)
         else ok (sA1, sR1, rc1)) = ok (sA2, sR2, rc2) ∧
        sA2.length = s.acked.length ∧ sR2.length = s.pending_repairs.length ∧
        RingInv sA2 baseU.val s.high_ord.val ∧ RingInv sR2 baseU.val s.high_ord.val ∧
        SliceDisjoint sA2 sR2 ∧
        (∀ x, mem x (sliceSet sA2 baseU.val s.high_ord.val) =
          (mem x (sliceSet sA1 baseU.val s.high_ord.val) ||
            decide (baseU.val ≤ trigU.val ∧ trigU.val < s.high_ord.val ∧ x = trigU.val))) ∧
        (∀ x, mem x (sliceSet sR2 baseU.val s.high_ord.val) =
          (mem x (sliceSet sR1 baseU.val s.high_ord.val) &&
            !decide (baseU.val ≤ trigU.val ∧ trigU.val < s.high_ord.val ∧ x = trigU.val))) ∧
        rc2.val = (sliceSet sR2 baseU.val s.high_ord.val).length := by
      have htr_lt : trigU.val < s.high_ord.val := hleg.1.1.1.1.2
      by_cases htr_ge : baseU.val ≤ trigU.val
      · have hge' : trigU ≥ baseU := htr_ge
        have hlt' : trigU < s.high_ord := htr_lt
        obtain ⟨_, sA2, hsetRun, _, hringa2, hseta2⟩ := ring_set_refines sA1 trigU hringa1 htr_ge htr_lt
        obtain ⟨wasSet, sR2, hclrRun, hwsEq, hringr2, hsetr2⟩ := ring_clear_refines sR1 trigU hringr1 htr_ge htr_lt
        have hlena2 : sA2.length = sA1.length := by
          obtain ⟨_, w1, h1, h1l, _⟩ := ring_set_spec sA1 trigU hringa1.1 hringa1.2.1
          rw [hsetRun, Result.ok.injEq] at h1; cases h1; exact h1l
        have hlenr2 : sR2.length = sR1.length := by
          obtain ⟨_, w1, h1, h1l, _⟩ := ring_clear_spec sR1 trigU hringr1.1 hringr1.2.1
          rw [hclrRun, Result.ok.injEq] at h1; cases h1; exact h1l
        have hd2 : SliceDisjoint sA2 sR2 := by
          obtain ⟨_, wA, h1, _, _, hba⟩ := ring_set_spec sA1 trigU hringa1.1 hringa1.2.1
          obtain ⟨_, wR, h2, _, _, hbr⟩ := ring_clear_spec sR1 trigU hringr1.1 hringr1.2.1
          rw [hsetRun, Result.ok.injEq] at h1; cases h1; rw [hclrRun, Result.ok.injEq] at h2; cases h2
          have hd1len := hdisj1.1
          refine ⟨by omega, fun wi hwi bi hbi => ?_⟩
          rw [hba wi (by omega) bi hbi, hbr wi (by omega) bi hbi, ← hdisj1.1]
          by_cases hc : wi = (trigU.val / 64) % sA1.length ∧ bi = trigU.val % 64
          · simp [hc]
          · simp only [hc, ↓reduceIte]; exact hdisj1.2 wi (by omega) bi hbi
        have hlen_erase : ∀ (x : Nat) (l : List Nat), isSortedNodup l = true →
            (eraseOrd x l).length = l.length - if mem x l then 1 else 0 := by
          intro x l; induction l with
          | nil => intro _; simp [eraseOrd, mem]
          | cons a rest ih =>
            intro hs
            have ha := sortedNodup_lt_all hs; have hrest := sortedNodup_tail hs
            unfold eraseOrd
            split
            · rename_i hlt
              have hf : mem x (a :: rest) = false := by
                cases hm : mem x (a :: rest)
                · rfl
                · rcases List.mem_cons.mp ((mem_iff_in x _).mp hm) with rfl | hr
                  · omega
                  · have := ha x hr; omega
              simp [hf]
            · split
              · rename_i _ heq; subst heq; simp [mem]
              · rename_i _ hne
                have hmeq : mem x (a :: rest) = mem x rest := by simp [mem, Ne.symm hne]
                have hrec := ih hrest
                have hle1 : (if mem x rest then 1 else 0) ≤ rest.length := by
                  cases hm : mem x rest
                  · simp
                  · cases rest with | nil => simp [mem] at hm | cons _ _ => simp
                simp [hmeq, hrec]; omega
        have hrc2_res : ∃ rc2 : U32, (if wasSet then rc1 - 1#u32 else ok rc1) = ok rc2 ∧
            rc2.val = (sliceSet sR2 baseU.val s.high_ord.val).length := by
          have her := hlen_erase trigU.val (sliceSet sR1 baseU.val s.high_ord.val) (sliceSet_sorted _ _ _)
          rw [← hsetr2, ← hwsEq] at her
          cases wasSet with
          | true =>
            have hpos : 1 ≤ rc1.val := by
              rw [hrc1]
              cases hl : sliceSet sR1 baseU.val s.high_ord.val
              · rw [hl] at hwsEq; simp [mem] at hwsEq
              · simp
            obtain ⟨rc2, hrc2, vrc2, _⟩ := success (U32.sub_spec (x := rc1) (y := 1#u32) hpos)
            exact ⟨rc2, by simp [hrc2], by rw [vrc2, her, hrc1]; rfl⟩
          | false =>
            exact ⟨rc1, rfl, by rw [her, hrc1]; simp⟩
        obtain ⟨rc2, hrc2_run, vrc2⟩ := hrc2_res
        refine ⟨sA2, sR2, rc2, by simp [hge', hlt', hsetRun, hclrRun, hrc2_run],
          by omega, by omega, hringa2, hringr2, hd2, ?_, ?_, vrc2⟩
        · intro x; rw [hseta2, mem_insertOrd]; by_cases hx : x = trigU.val <;> simp [htr_ge, htr_lt, hx, Bool.or_comm]
        · intro x; rw [hsetr2, mem_eraseOrd _ _ (sliceSet_sorted _ _ _)]; by_cases hx : x = trigU.val <;> simp [htr_ge, htr_lt, hx, Bool.and_comm]
      · have hnot : ¬ trigU ≥ baseU := by rw [ge_iff_le, UScalar.le_equiv]; omega
        exact ⟨sA1, sR1, rc1, by simp [hnot], hlena1, hlenr1, hringa1, hringr1, hdisj1,
          fun x => by simp [htr_ge], fun x => by simp [htr_ge], hrc1⟩
    obtain ⟨sA2, sR2, rc2, hrun2, hlena2, hlenr2, hringa2, hringr2, hdisj2, hseta2, hsetr2, hrc2⟩ := hstep2
    -- Step 3: `ring_or_sack` ORs SACK bitmap into `sA2` and cancels from `sR2`.
    obtain ⟨sA3, sR3, rc3, hrun3, hlena3, hlenr3, hringa3, hringr3, hdisj3, hseta3, hsetr3, hrc3⟩ :=
      ring_or_sack_refines sA2 sR2 rc2 sackBaseU hdr.sack_bitmap baseU s.high_ord hringa2 hringr2 hdisj2 hrc2
    -- Show `sliceSet sA3 baseU high_ord = merged`!
    set baseUna := max s.una_ord.val cackU.val
    set rawEv := insertOrd trigU.val (decodeSackBits sackBaseU.val hdr.sack_bitmap.val)
    set inFlight := rawEv.filter (fun x => decide (baseUna ≤ x ∧ x < s.high_ord.val))
    set merged := unionOrd (filterGe baseUna (sliceSet s.acked s.una_ord.val s.high_ord.val)) inFlight
    have hrawS := insertOrd_sorted trigU.val (decodeSackBits_sorted sackBaseU.val hdr.sack_bitmap.val)
    have hinfS : isSortedNodup inFlight = true := by
      rw [isSortedNodup_iff_pairwise]; exact ((isSortedNodup_iff_pairwise _).mp hrawS).filter _
    have hmergS := unionOrd_sorted (filterGe_sorted baseUna (sliceSet_sorted s.acked s.una_ord.val s.high_ord.val)) hinfS
    have hA3_eq_merged : sliceSet sA3 baseU.val s.high_ord.val = merged := by
      apply sortedNodup_ext (sliceSet_sorted _ _ _) hmergS
      intro x
      rw [hseta3, mem_unionOrd, hseta2 x, hseta1, mem_unionOrd, vbase]
      have hmem_inf : mem x inFlight =
          (decide (baseUna ≤ x ∧ x < s.high_ord.val) &&
            (decide (x = trigU.val) || decide (sackBaseU.val ≤ x ∧ x < sackBaseU.val + 64 ∧ (hdr.sack_bitmap.val / 2 ^ (x - sackBaseU.val)) % 2 = 1))) := by
        rw [Bool.eq_iff_iff, mem_iff_in]
        simp only [inFlight, rawEv, List.mem_filter, ← mem_iff_in, mem_insertOrd,
          mem_decodeSackBits, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq]
        tauto
      rw [hmem_inf]
      have hmem_sb : mem x ((decodeSackBits sackBaseU.val hdr.sack_bitmap.val).filter
          (fun y => decide (baseUna ≤ y ∧ y < s.high_ord.val))) =
          (decide (baseUna ≤ x ∧ x < s.high_ord.val) &&
            decide (sackBaseU.val ≤ x ∧ x < sackBaseU.val + 64 ∧ (hdr.sack_bitmap.val / 2 ^ (x - sackBaseU.val)) % 2 = 1)) := by
        rw [Bool.eq_iff_iff, mem_iff_in]
        simp only [List.mem_filter, ← mem_iff_in, mem_decodeSackBits, Bool.and_eq_true, decide_eq_true_eq]
        tauto
      -- Simplify `mem x ...`:
      by_cases hxr : baseUna ≤ x ∧ x < s.high_ord.val
      · by_cases hxt : x = trigU.val
        · subst hxt; simp [hxr]
        · simp only [hxr, hxt, decide_false, Bool.false_or, Bool.or_false, and_false]
          have := hmem_sb; simp only [hxr] at this
          rw [this]
      · have hmf : mem x ((decodeSackBits sackBaseU.val hdr.sack_bitmap.val).filter
            (fun y => decide (baseUna ≤ y ∧ y < s.high_ord.val))) = false := by
          rw [hmem_sb]; simp [hxr]
        have hnot_t : ¬ (baseUna ≤ trigU.val ∧ trigU.val < s.high_ord.val ∧ x = trigU.val) := by
          rintro ⟨a, b, rfl⟩; exact hxr ⟨a, b⟩
        rw [hmf]
        simp [hxr, hnot_t]
    -- Step 4: `ring_close_prefix` closes contiguous prefix from `baseU` up to `high_ord`!
    obtain ⟨newUnaU, sA4, hrun4, hlena4, hcp4, hringa4⟩ := ring_close_prefix_refines sA3 baseU s.high_ord hringa3
    rw [hA3_eq_merged, vbase] at hcp4
    set cp := closePrefix baseUna s.high_ord.val merged
    have vnewUna : newUnaU.val = cp.1 := congrArg Prod.fst hcp4
    have hA4_set : sliceSet sA4 newUnaU.val s.high_ord.val = cp.2 := by
      rw [← vnewUna] at *; exact congrArg Prod.snd hcp4
    have hcp_spec := closePrefix_spec baseUna s.high_ord.val merged hmergS (by have := h.2.2.2.2.2.2.2.2.1; omega)
    have hcp1 : baseUna ≤ cp.1 := hcp_spec.1
    have hcp2 : cp.1 ≤ s.high_ord.val := hcp_spec.2.1
    have hcp4_false : cp.1 < s.high_ord.val → mem cp.1 merged = false := hcp_spec.2.2.2.1
    have hcp5_sorted : isSortedNodup cp.2 = true := hcp_spec.2.2.2.2.1
    have hcp6_mem : ∀ x, mem x cp.2 = (decide (cp.1 ≤ x) && mem x merged) := hcp_spec.2.2.2.2.2
    -- Step 5: clear `[baseU, newUnaU)` from `sR3` if `newUnaU > baseU`.
    have hstep5 : ∃ (unaOut : U64) (sR4 : Slice U64) (rc4 : U32),
        (if newUnaU > baseU then do
           let (cleared, s8) ← ring_clear_range sR3 baseU newUnaU
           let i8 ← rc3 - cleared
           ok (newUnaU, s8, i8)
         else ok (baseU, sR3, rc3)) = ok (unaOut, sR4, rc4) ∧
        unaOut.val = cp.1 ∧
        sR4.length = s.pending_repairs.length ∧
        RingInv sR4 cp.1 s.high_ord.val ∧
        SliceDisjoint sA4 sR4 ∧
        sliceSet sR4 cp.1 s.high_ord.val =
          diffOrd (filterGe cp.1 (sliceSet s.pending_repairs s.una_ord.val s.high_ord.val)) cp.2 ∧
        rc4.val = (sliceSet sR4 cp.1 s.high_ord.val).length := by
      have hset_eq : ∀ (sR4 : Slice U64), RingInv sR4 cp.1 s.high_ord.val →
          sliceSet sR4 cp.1 s.high_ord.val = filterGe cp.1 (sliceSet sR3 baseU.val s.high_ord.val) →
          sliceSet sR4 cp.1 s.high_ord.val =
            diffOrd (filterGe cp.1 (sliceSet s.pending_repairs s.una_ord.val s.high_ord.val)) cp.2 := by
        intro sR4 hrr4 hfg
        apply sortedNodup_ext (sliceSet_sorted _ _ _)
          (diffOrd_sorted (filterGe_sorted _ (sliceSet_sorted _ _ _)) hcp5_sorted)
        intro x
        rw [hfg, mem_filterGe, hsetr3, mem_diffOrd x (sliceSet_sorted _ _ _) (by
          rw [isSortedNodup_iff_pairwise]; exact ((isSortedNodup_iff_pairwise _).mp (decodeSackBits_sorted _ _)).filter _),
          hsetr2 x, hsetr1, mem_filterGe,
          mem_diffOrd x (filterGe_sorted _ (sliceSet_sorted _ _ _)) hcp5_sorted,
          mem_filterGe, hcp6_mem x, mem_unionOrd, mem_filterGe]
        by_cases hxr : cp.1 ≤ x ∧ x < s.high_ord.val
        · have hx_base : baseU.val ≤ x := by rw [vbase]; exact Nat.le_trans hcp1 hxr.1
          have hmem_sb : mem x ((decodeSackBits sackBaseU.val hdr.sack_bitmap.val).filter
              (fun y => decide (baseU.val ≤ y ∧ y < s.high_ord.val))) =
              decide (sackBaseU.val ≤ x ∧ x < sackBaseU.val + 64 ∧ (hdr.sack_bitmap.val / 2 ^ (x - sackBaseU.val)) % 2 = 1) := by
            rw [Bool.eq_iff_iff, mem_iff_in, List.mem_filter]
            simp only [← mem_iff_in, mem_decodeSackBits, decide_eq_true_eq]
            exact ⟨fun h => h.1, fun h => ⟨h, hx_base, hxr.2⟩⟩
          have hmem_inf : mem x inFlight =
              (decide (x = trigU.val) || decide (sackBaseU.val ≤ x ∧ x < sackBaseU.val + 64 ∧ (hdr.sack_bitmap.val / 2 ^ (x - sackBaseU.val)) % 2 = 1)) := by
            rw [Bool.eq_iff_iff, mem_iff_in]
            simp only [inFlight, rawEv, List.mem_filter, ← mem_iff_in, mem_insertOrd,
              mem_decodeSackBits, Bool.or_eq_true, decide_eq_true_eq]
            exact ⟨fun h => h.1, fun h => ⟨h, by rw [← vbase]; exact hx_base, hxr.2⟩⟩
          rw [hmem_sb, hmem_inf]
          cases hmr : mem x (sliceSet s.pending_repairs s.una_ord.val s.high_ord.val)
          · simp [hxr]
          · -- Since `x ∈ old pendingRepairs` and `SliceDisjoint old acked old repairs`, `x ∉ old acked`!
            have hna : mem x (sliceSet s.acked s.una_ord.val s.high_ord.val) = false := by
              cases hma : mem x (sliceSet s.acked s.una_ord.val s.high_ord.val)
              · rfl
              · have := sliceSet_disjoint_of_SliceDisjoint hack_full hdisj0 x hma
                rw [hmr] at this; simp at this
            by_cases hxt : x = trigU.val
            · subst hxt; simp [hxr, hx_base, hna]
            · simp [hxr, hx_base, hna, hxt]
        · have hnotr : mem x (sliceSet s.pending_repairs s.una_ord.val s.high_ord.val) = false ∨ ¬ cp.1 ≤ x := by
            by_cases h1 : cp.1 ≤ x
            · left; rw [mem_sliceSet _ _ _ _ hrep_ring.1]; simp [show ¬ x < s.high_ord.val by omega]
            · exact Or.inr h1
          rcases hnotr with hmf | hnotc
          · simp [hmf]
          · simp [hnotc]
      -- Disjointness helper: since `sA4` only clears bits from `sA3` and `sR4` only clears bits from `sR3`:
      have hdisj_of : ∀ (sR4 : Slice U64), sR4.length = sR3.length →
          RingInv sR4 cp.1 s.high_ord.val →
          sliceSet sR4 cp.1 s.high_ord.val = diffOrd (filterGe cp.1 (sliceSet s.pending_repairs s.una_ord.val s.high_ord.val)) cp.2 →
          SliceDisjoint sA4 sR4 := by
        intro sR4 hlr4 hrr4 hsr4
        have hd3len := hdisj3.1
        refine ⟨by omega, fun wi hwi bi hbi => ?_⟩
        cases hba : sliceBit sA4 wi bi
        · simp
        · cases hbr : sliceBit sR4 wi bi
          · simp
          · exfalso
            obtain ⟨xa, hxa1, hxa2, hxaw, hxab⟩ := hringa4.2.2.2.2 wi hwi bi hbi hba
            obtain ⟨xr, hxr1, hxr2, hxrw, hxrb⟩ := hrr4.2.2.2.2 wi (by omega) bi hbi hbr
            have heq := no_alias_after_wrap hringa4.1 hringa4.2.2.2.1 hxa1 hxa2 (by rw [vnewUna]; exact hxr1) hxr2
              (by rw [hxaw, ← hxrw, show sR4.length = sA4.length by omega]) (hxab.trans hxrb.symm)
            subst heq
            have hma : mem xa cp.2 = true := by
              rw [← hA4_set, mem_sliceSet _ _ _ _ hringa4.1, hxaw, hxab]; simp [hxa1, hxa2, hba]
            have hmr : mem xa (sliceSet sR4 cp.1 s.high_ord.val) = true := by
              rw [mem_sliceSet _ _ _ _ hrr4.1, hxrw, hxrb]; simp [hxr1, hxr2, hbr]
            rw [hsr4, mem_diffOrd xa (filterGe_sorted _ (sliceSet_sorted _ _ _)) hcp5_sorted, hma] at hmr
            simp at hmr
      by_cases hgt : baseU.val < newUnaU.val
      · have hgt' : newUnaU > baseU := hgt
        obtain ⟨cl, sR4, hcr, hlenr4, hringr4, hsetr4, hcnt4⟩ :=
          ring_clear_range_refines sR3 baseU newUnaU hringr3 rfl (Nat.le_of_lt hgt)
        have hmin : min newUnaU.val s.high_ord.val = cp.1 := by rw [vnewUna]; exact Nat.min_eq_left hcp2
        rw [hmin] at hringr4 hsetr4 hcnt4
        rw [vnewUna] at hsetr4
        obtain ⟨rc4, hrc4, vrc4, _⟩ := success (U32.sub_spec (x := rc3) (y := cl) (by omega))
        have hsr4 := hset_eq sR4 hringr4 hsetr4
        refine ⟨newUnaU, sR4, rc4, by simp [hgt', hcr, hrc4], vnewUna, by omega, hringr4,
          hdisj_of sR4 hlenr4 hringr4 hsr4, hsr4, by omega⟩
      · have hnot : ¬ newUnaU > baseU := by rw [gt_iff_lt, UScalar.lt_equiv]; omega
        have heq_cp : baseU.val = cp.1 := by omega
        have hfg : sliceSet sR3 cp.1 s.high_ord.val = filterGe cp.1 (sliceSet sR3 baseU.val s.high_ord.val) := by
          rw [← heq_cp]
          apply sortedNodup_ext (sliceSet_sorted _ _ _) (filterGe_sorted _ (sliceSet_sorted _ _ _))
          intro x; rw [mem_filterGe, mem_sliceSet _ _ _ _ hringr3.1]
          by_cases hxr : baseU.val ≤ x ∧ x < s.high_ord.val <;> simp [hxr]
        have hrr4 : RingInv sR3 cp.1 s.high_ord.val := by rw [← heq_cp]; exact hringr3
        have hsr4 := hset_eq sR3 hrr4 hfg
        refine ⟨baseU, sR3, rc3, by simp [hnot], heq_cp, by omega, hrr4,
          hdisj_of sR3 rfl hrr4 hsr4, hsr4, by rw [← heq_cp]; exact hrc3⟩
    obtain ⟨unaOut, sR4, rc4, hrun5, vunaOut, hlenr4, hringr4, hdisj4, hsetr4, hrc4⟩ := hstep5
    -- Strict `RingInv sA4` on `(cp.1, high_ord)`:
    have hringa4_strict : RingInv sA4
        (if unaOut.val < s.high_ord.val then unaOut.val + 1 else unaOut.val) s.high_ord.val := by
      rw [vnewUna] at hringa4
      rw [vunaOut]
      refine ⟨hringa4.1, hringa4.2.1, by split <;> omega, by have := hringa4.2.2.2.1; split <;> omega,
        fun wi hwi bi hbi hset => ?_⟩
      obtain ⟨x, hx1, hx2, hxw, hxb⟩ := hringa4.2.2.2.2 wi hwi bi hbi hset
      split
      · rename_i hlt_ch
        have hne : x ≠ cp.1 := by
          intro heq; subst heq
          have hm : mem cp.1 cp.2 = true := by
            rw [← hA4_set, vnewUna, mem_sliceSet _ _ _ _ hringa4.1, hxw, hxb]; simp [hlt_ch, hset]
          rw [hcp6_mem, hcp4_false hlt_ch] at hm; simp at hm
        exact ⟨x, by omega, hx2, hxw, hxb⟩
      · exact ⟨x, hx1, hx2, hxw, hxb⟩
    obtain ⟨sndUnaU, hsndUna, vsndUna⟩ := frontier_bytes_refines r.pacer.mtu_bytes r.pacer.total_bytes unaOut h.1
    set curOut := if rc4 = 0#u32 then unaOut else if s.repair_cursor < unaOut then unaOut else s.repair_cursor
    have hcur_ite : (if rc4 = 0#u32 then ok unaOut else if s.repair_cursor < unaOut then ok unaOut else ok s.repair_cursor) = ok curOut := by
      dsimp only [curOut]; split
      · rfl
      · split <;> rfl
    have hcur_bounds : unaOut.val ≤ curOut.val ∧ curOut.val ≤ s.high_ord.val ∧
        (rc4.val = 0 → curOut.val = unaOut.val) := by
      dsimp only [curOut]
      split
      · rename_i h0; exact ⟨Nat.le_refl _, by omega, fun _ => rfl⟩
      · rename_i hnz
        have hrc_nz : rc4.val ≠ 0 := fun h0 => hnz ((UScalar.eq_equiv rc4 0#u32).mpr h0)
        split
        · exact ⟨Nat.le_refl _, by omega, fun h0 => absurd h0 hrc_nz⟩
        · rename_i hge; rw [UScalar.lt_equiv] at hge
          exact ⟨by omega, h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, fun h0 => absurd h0 hrc_nz⟩
    have hcm_next : ∀ x, mem x (sliceSet sR4 unaOut.val s.high_ord.val) = true → curOut.val ≤ x := by
      intro x hx
      rw [vunaOut, hsetr4, mem_diffOrd x (filterGe_sorted _ (sliceSet_sorted _ _ _)) hcp5_sorted,
        mem_filterGe] at hx
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hx
      have hle_old := hcm x hx.1.2
      dsimp only [curOut]
      split
      · omega
      · split <;> omega
    have hlena_out : sA4.length = bitmapWords s.reorder_packets.val := by
      have := h.2.2.2.2.2.2.1; omega
    have hlenr_out : sR4.length = bitmapWords s.reorder_packets.val := by
      have := h.2.2.2.2.2.2.2.1; omega
    have hspan_out : s.high_ord.val - unaOut.val ≤ s.reorder_packets.val := by
      have := h.2.2.2.2.2.2.2.2.2.2.1; omega
    have hrl_pos : 1 ≤ s.retry_limit.val := h.2.2.2.2.2.1
    simp only [hrun1, bind_ok, uncurry_apply_pair, hrun2, hrun3, hrun4, hrun5, hsndUna, hcur_ite]
    -- Split on whether `unaOut > s.una_ord`:
    by_cases hadv : s.una_ord.val < cp.1
    · have hadv' : unaOut > s.una_ord := by rw [gt_iff_lt, UScalar.lt_equiv, vunaOut]; exact hadv
      set sup := if s.una_ord < s.high_ord then some r.rto_deadline_ns else none
      have hsup_ite : (if s.una_ord < s.high_ord then ok (some r.rto_deadline_ns) else ok none) = ok sup := by
        dsimp only [sup]; split <;> rfl
      by_cases hgenFit : s.timer_generation.val + 1 ≤ U64.max
      case neg =>
        have hchk_g : U64.checked_add s.timer_generation 1#u64 = none := u64_checked_add_none hgenFit
        simp only [hadv', ↓reduceIte, hsup_ite, lift, hchk_g, core.option.Option.ok_or,
          core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
        exact ⟨.Err (), _, _, refused_call _, .inl ⟨rfl, fun fit => hgenFit fit.1⟩⟩
      obtain ⟨gen1, hgen1, vgen1⟩ := success (U64.add_spec (x := s.timer_generation) (y := 1#u64) hgenFit)
      rw [show (1#u64).val = 1 from rfl] at vgen1
      have hchk_g : U64.checked_add s.timer_generation 1#u64 = some gen1 := u64_checked_add_of_add hgen1
      simp only [hadv', ↓reduceIte, hsup_ite, lift, hchk_g, core.option.Option.ok_or,
        core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
      by_cases hrem : cp.1 < s.high_ord.val
      · have hrem' : unaOut < s.high_ord := by rw [UScalar.lt_equiv, vunaOut]; exact hrem
        by_cases hnowFit : nowNs.val + r.rto_ns.val ≤ U64.max
        case neg =>
          have hchk_d : U64.checked_add nowNs r.rto_ns = none := u64_checked_add_none hnowFit
          simp only [hrem', ↓reduceIte, hchk_d, bind_ok]
          exact ⟨.Err (), _, _, refused_call _, .inl ⟨rfl, fun fit => hnowFit fit.2⟩⟩
        obtain ⟨dl1, hdl1, vdl1⟩ := success (U64.add_spec (x := nowNs) (y := r.rto_ns) hnowFit)
        have hchk_d : U64.checked_add nowNs r.rto_ns = some dl1 := u64_checked_add_of_add hdl1
        simp only [hrem', ↓reduceIte, hchk_d, bind_ok]
        refine ⟨_, _, _, rfl, .inr ⟨_, rfl, ⟨rfl, rfl⟩, ?_, hcm_next, ?_⟩⟩
        · refine ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1,
            hlena_out, hlenr_out, by dsimp only; omega, h.2.2.2.2.2.2.2.2.2.1, hspan_out,
            vsndUna, h.2.2.2.2.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
            hringa4_strict, by rw [vunaOut]; exact hringr4, hdisj4, by rw [vunaOut]; exact hrc4,
            hcur_bounds.1, hcur_bounds.2.1, hcur_bounds.2.2, by dsimp only; exact Nat.zero_le _, by simp,
            by simp [vgen1, vunaOut, hrem], by simp,
            h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
            h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2⟩
        · refine ⟨vunaOut, by rw [vsndUna, vunaOut], rfl, by rw [vunaOut, ← vnewUna, hA4_set],
            by rw [vunaOut, hsetr4], by simp [hadv],
            fun _ => ⟨rfl, vgen1, by simp [hrem, vdl1]⟩, fun heq => by omega, fun _ => rfl, ⟨_, _, rfl⟩, _, _, _, _, _, _, _, _, rfl⟩
      · have hnotrem : ¬ unaOut < s.high_ord := by rw [UScalar.lt_equiv, vunaOut]; omega
        simp only [hnotrem, ↓reduceIte]
        refine ⟨_, _, _, rfl, .inr ⟨_, rfl, ⟨rfl, rfl⟩, ?_, hcm_next, ?_⟩⟩
        · refine ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1,
            hlena_out, hlenr_out, by dsimp only; omega, h.2.2.2.2.2.2.2.2.2.1, hspan_out,
            vsndUna, h.2.2.2.2.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
            hringa4_strict, by rw [vunaOut]; exact hringr4, hdisj4, by rw [vunaOut]; exact hrc4,
            hcur_bounds.1, hcur_bounds.2.1, hcur_bounds.2.2, by dsimp only; exact Nat.zero_le _, by simp,
            by simp [vunaOut, hrem], by simp,
            h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
            h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2⟩
        · refine ⟨vunaOut, by rw [vsndUna, vunaOut], rfl, by rw [vunaOut, ← vnewUna, hA4_set],
            by rw [vunaOut, hsetr4], by simp [hadv],
            fun _ => ⟨rfl, vgen1, by simp [hrem]⟩, fun heq => by omega, fun _ => rfl, ⟨_, _, rfl⟩, _, _, _, _, _, _, _, _, rfl⟩
    · have hnotadv : ¬ unaOut > s.una_ord := by rw [gt_iff_lt, UScalar.lt_equiv, vunaOut]; omega
      have hcp_eq : cp.1 = s.una_ord.val := by omega
      simp only [hnotadv, ↓reduceIte]
      refine ⟨_, _, _, rfl, .inr ⟨_, rfl, ⟨rfl, rfl⟩, ?_, hcm_next, ?_⟩⟩
      · refine ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1,
          hlena_out, hlenr_out, by dsimp only; omega, h.2.2.2.2.2.2.2.2.2.1, hspan_out,
          vsndUna, h.2.2.2.2.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
          hringa4_strict, by rw [vunaOut]; exact hringr4, hdisj4, by rw [vunaOut]; exact hrc4,
          hcur_bounds.1, hcur_bounds.2.1, hcur_bounds.2.2, h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
          by simp, by dsimp only; rw [vunaOut, hcp_eq]; simpa [hexh] using h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
          h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
          h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
          h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2⟩
      · refine ⟨vunaOut, by rw [vsndUna, vunaOut], rfl, by rw [vunaOut, ← vnewUna, hA4_set],
          by rw [vunaOut, hsetr4], by simp [hadv], fun hlt => by omega,
          fun _ => ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, fun hlt => by omega, ⟨_, _, rfl⟩, _, _, _, _, _, _, _, _, rfl⟩
  · simp only [↓reduceIte]
    exact ⟨_, r, s, rfl, .inr ⟨_, rfl, ⟨rfl, rfl⟩, h, hcm, rfl, rfl, rfl, rfl, rfl⟩⟩

end SelectiveProof
