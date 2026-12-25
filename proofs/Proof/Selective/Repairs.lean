import Proof.Selective.Sender

/-!
# What a NACK and a timeout do to the repairs of a sender

`exhaust_selective_sender` ends a sender whose retries are used up. The body of `apply_selective_nack` asks for one packet again.
`apply_selective_timeout` asks for all packets that are not acknowledged.
-/

namespace SelectiveProof

open Aeneas Aeneas.Std Result Protocols RustTime RustTime.image RustTime.roce
  RustTime.roce_selective SelectiveSpec

theorem exhaust_loop (s : RoceSelectiveSenderState) :
    ∃ pr', exhaust_selective_sender_loop s 0#usize =
        ok (s.flow, s.reorder_packets, s.retry_limit, s.una_ord, s.high_ord, s.acked,
          pr', s.timer_generation, s.active_timer_generation, s.retry_count, s.exhausted, s.first_send_time_ns) ∧
      pr'.length = s.pending_repairs.length ∧ ∀ w < pr'.length, wordVal pr' w = 0 := by
  -- Loop zeroes `s.pending_repairs`:
  have hloop : ∀ k (st : RoceSelectiveSenderState) (i : Usize),
      st.pending_repairs.length = s.pending_repairs.length →
      st.pending_repairs.length - i.val = k → i.val ≤ st.pending_repairs.length →
      st.flow = s.flow ∧ st.reorder_packets = s.reorder_packets ∧ st.retry_limit = s.retry_limit ∧
      st.una_ord = s.una_ord ∧ st.high_ord = s.high_ord ∧ st.acked = s.acked ∧
      st.timer_generation = s.timer_generation ∧ st.active_timer_generation = s.active_timer_generation ∧
      st.retry_count = s.retry_count ∧ st.exhausted = s.exhausted ∧ st.first_send_time_ns = s.first_send_time_ns →
      (∀ w < i.val, wordVal st.pending_repairs w = 0) →
      ∃ pr', exhaust_selective_sender_loop st i =
          ok (s.flow, s.reorder_packets, s.retry_limit, s.una_ord, s.high_ord, s.acked,
            pr', s.timer_generation, s.active_timer_generation, s.retry_count, s.exhausted, s.first_send_time_ns) ∧
        pr'.length = s.pending_repairs.length ∧ ∀ w < pr'.length, wordVal pr' w = 0 := by
    intro k
    induction k with
    | zero =>
      intro st i hlen hk hi hf hz
      rw [exhaust_selective_sender_loop]
      have hnot : ¬ i < Slice.len st.pending_repairs := by rw [UScalar.lt_equiv, Slice.len_val]; omega
      simp only [hnot, ↓reduceIte, hf.1, hf.2.1, hf.2.2.1, hf.2.2.2.1, hf.2.2.2.2.1, hf.2.2.2.2.2.1,
        hf.2.2.2.2.2.2.1, hf.2.2.2.2.2.2.2.1, hf.2.2.2.2.2.2.2.2.1, hf.2.2.2.2.2.2.2.2.2.1, hf.2.2.2.2.2.2.2.2.2.2]
      exact ⟨st.pending_repairs, rfl, hlen, fun w hw => hz w (by omega)⟩
    | succ k ih =>
      intro st i hlen hk hi hf hz
      have hlt : i.val < st.pending_repairs.length := by omega
      have hlt' : i < Slice.len st.pending_repairs := by rw [UScalar.lt_equiv, Slice.len_val]; exact hlt
      rw [exhaust_selective_sender_loop]
      obtain ⟨pr1, hupd, hupd_eq⟩ := success (Slice.update_spec st.pending_repairs i 0#u64 hlt)
      have hlen1 : pr1.length = st.pending_repairs.length := by rw [hupd_eq, Slice.set_length]
      have hval1 : pr1.val = st.pending_repairs.val.set i.val 0#u64 := by rw [hupd_eq, Slice.set_val_eq]
      obtain ⟨i1, hi1, vi1⟩ := success (Usize.add_spec (x := i) (y := 1#usize) (by
        have := (Slice.len st.pending_repairs).hBounds; rw [Slice.len_val] at this; scalar_tac))
      rw [show (1#usize).val = 1 from rfl] at vi1
      simp only [hlt', ↓reduceIte, hupd, hi1, bind_ok]
      apply ih { st with pending_repairs := pr1 } i1 (by dsimp only; omega) (by dsimp only; omega) (by dsimp only; omega) hf
      intro w hw
      have hltw : w < pr1.val.length := by rw [← Slice.length, hlen1]; omega
      unfold wordVal; simp only [List.getElem?_eq_getElem hltw, Option.map_some, Option.getD_some]
      simp only [hval1, List.getElem_set]
      by_cases hwi : i.val = w
      · simp [hwi]
      · simp only [hwi, ↓reduceIte]
        have hltw_old : w < st.pending_repairs.val.length := by rw [← Slice.length]; omega
        have hzw := hz w (by omega)
        simp only [wordVal, List.getElem?_eq_getElem hltw_old, Option.map_some, Option.getD_some] at hzw
        exact hzw
  exact hloop s.pending_repairs.length s 0#usize rfl (by simp) (by simp)
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ (fun _ h => by simp [show (0#usize).val = 0 from rfl] at h)

/-- `exhaust_selective_sender`, with every field of the state that it returns. -/
theorem exhaust_selective_sender_full {g r s} (h : SenderInv g r s) (cancelActive : Bool)
    (hnotcomp : s.una_ord.val < totalPackets r.pacer.mtu_bytes.val r.pacer.total_bytes.val)
    (hgenFit : s.timer_generation.val + 1 ≤ U64.max) :
    ∃ superseded r' s',
      exhaust_selective_sender r s cancelActive = ok (.Ok superseded, r', s') ∧
      SenderInv g r' s' ∧
      CursorLeMin s' ∧
      s'.exhausted = true ∧
      s'.una_ord = s.una_ord ∧
      s'.high_ord = s.high_ord ∧
      s'.acked = s.acked ∧
      sliceSet s'.pending_repairs s'.una_ord.val s'.high_ord.val = [] ∧
      s'.pending_repair_count = 0#u32 ∧
      s'.repair_cursor = s.una_ord ∧
      s'.timer_generation.val = s.timer_generation.val + 1 ∧
      s'.active_timer_generation = 0#u64 ∧
      r'.rto_deadline_ns = 0#u64 ∧
      r'.snd_una = r.snd_una ∧
      r'.next_psn = r.next_psn ∧
      superseded = (if cancelActive && (s.active_timer_generation != 0#u64) then some r.rto_deadline_ns else none) ∧
      r' = {r with rto_deadline_ns := 0#u64} ∧
      ∃ m gen, s' = {s with
        pending_repairs := m, pending_repair_count := 0#u32, repair_cursor := s.una_ord
        timer_generation := gen, active_timer_generation := 0#u64, exhausted := true} := by
  unfold exhaust_selective_sender
  obtain ⟨pr', hloopRun, hprLen, hprZero⟩ := exhaust_loop s
  obtain ⟨gen1, hgen1, vgen1⟩ := success (U64.add_spec (x := s.timer_generation) (y := 1#u64) hgenFit)
  rw [show (1#u64).val = 1 from rfl] at vgen1
  have hchk : U64.checked_add s.timer_generation 1#u64 = some gen1 := u64_checked_add_of_add hgen1
  set sup := if cancelActive && (s.active_timer_generation != 0#u64) then some r.rto_deadline_ns else none
  have hsup_ite : (if cancelActive then if s.active_timer_generation != 0#u64 then ok (r, some r.rto_deadline_ns)
      else ok (r, none) else ok (r, none)) = ok (r, sup) := by
    dsimp only [sup]; cases cancelActive <;> cases (s.active_timer_generation != 0#u64) <;> rfl
  simp only [hloopRun, bind_ok, uncurry_apply_pair, hsup_ite, lift, hchk, core.option.Option.ok_or,
    core.result.Result.Insts.CoreOpsTry.branch]
  have hring_pr : RingInv pr' s.una_ord.val s.high_ord.val :=
    ⟨by rw [hprLen]; exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.1,
     by rw [hprLen]; exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.2.1,
     h.2.2.2.2.2.2.2.2.1, by rw [hprLen]; exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.2.2.2.1,
     fun w hw b hb hset => by have := hprZero w hw; simp [sliceBit, this, bitAt] at hset⟩
  have hdisj' : SliceDisjoint s.acked pr' :=
    ⟨by rw [hprLen]; exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.1,
     fun w hw b hb => by have := hprZero w (by rw [hprLen, ← h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.1]; exact hw); simp [sliceBit, this, bitAt]⟩
  have hemp : sliceSet pr' s.una_ord.val s.high_ord.val = [] := by
    apply sortedNodup_ext (sliceSet_sorted _ _ _) rfl
    intro x; rw [mem_sliceSet _ _ _ _ hring_pr.1]
    have := hprZero ((x / 64) % pr'.length) (Nat.mod_lt _ hring_pr.1)
    simp [sliceBit, this, bitAt, mem]
  let r' : RoceGenerator := { r with rto_deadline_ns := 0#u64 }
  let s' : RoceSelectiveSenderState :=
    { flow := s.flow
      reorder_packets := s.reorder_packets
      retry_limit := s.retry_limit
      una_ord := s.una_ord
      high_ord := s.high_ord
      acked := s.acked
      pending_repairs := pr'
      pending_repair_count := 0#u32
      repair_cursor := s.una_ord
      timer_generation := gen1
      active_timer_generation := 0#u64
      retry_count := s.retry_count
      exhausted := true
      first_send_time_ns := s.first_send_time_ns }
  refine ⟨sup, r', s', rfl, ?_, fun x hx => by dsimp only [s'] at hx; rw [hemp] at hx; simp [mem] at hx,
    rfl, rfl, rfl, rfl, hemp, rfl, rfl, vgen1, rfl, rfl, rfl, rfl, rfl, rfl, _, _, rfl⟩
  refine ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1,
    h.2.2.2.2.2.2.1, by rw [hprLen]; exact h.2.2.2.2.2.2.2.1,
    h.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.2.1,
    h.2.2.2.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.2.2.2.1,
    h.2.2.2.2.2.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
    h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hring_pr, hdisj',
    by rw [hemp]; rfl, Nat.le_refl _, h.2.2.2.2.2.2.2.2.1, fun _ => rfl,
    h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
    fun _ => ⟨rfl, rfl, rfl, hnotcomp⟩,
    by simp [s'], by simp [s'],
    h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
    h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2⟩

/-- Shared scheduling path in `apply_selective_nack` after confirming `target_ord` is unacked
and not already queued (and not exhausting at `retry_limit`). -/
theorem apply_selective_nack_schedule {g r s} (h : SenderInv g r s) (hcm : CursorLeMin s)
    (targetU nowNs : U64)
    (hexh : s.exhausted = false)
    (huna_le : s.una_ord.val ≤ targetU.val) (hlt_hi : targetU.val < s.high_ord.val)
    (hnot_ack : mem targetU.val (sliceSet s.acked s.una_ord.val s.high_ord.val) = false)
    (hnot_rep : mem targetU.val (sliceSet s.pending_repairs s.una_ord.val s.high_ord.val) = false)
    (hretry_ok : targetU = s.una_ord → s.retry_count.val < s.retry_limit.val)
    (hgenFit : s.timer_generation.val + 1 ≤ U64.max)
    (hnowFit : nowNs.val + r.rto_ns.val ≤ U64.max) :
    ∃ (upd : SelectiveNackUpdate) (r' : RoceGenerator) (s' : RoceSelectiveSenderState),
      (do
        let i1 ← if targetU = s.una_ord then s.retry_count + 1#u32 else ok s.retry_count
        let (_, s0) ← ring_set s.pending_repairs targetU
        let i2 ← s.pending_repair_count + 1#u32
        let (s1, i3) ←
          if i2 = 1#u32 then ok (s0, targetU)
          else do
            let i4 ← if targetU < s.repair_cursor then ok targetU else ok s.repair_cursor
            ok (s0, i4)
        let superseded ← if s.active_timer_generation != 0#u64 then ok (some r.rto_deadline_ns) else ok none
        let o ← lift (U64.checked_add s.timer_generation 1#u64)
        let r0 ← core.option.Option.ok_or o ()
        let cf ← core.result.Result.Insts.CoreOpsTry.branch r0
        match cf with
        | .Continue val =>
          let o1 ← lift (U64.checked_add nowNs r.rto_ns)
          let r1 ← core.option.Option.ok_or o1 ()
          let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
          match cf1 with
          | .Continue val1 =>
            ok (core.result.Result.Ok (E := Unit) (some
              ({ target_ord := targetU, scheduled_repair := true, exhausted_now := false,
                 superseded_deadline_ns := superseded, armed_deadline_ns := some val1 } : SelectiveNackUpdate)),
              { r with rto_deadline_ns := val1 },
              { s with
                pending_repairs := s1, pending_repair_count := i2, repair_cursor := i3,
                timer_generation := val, active_timer_generation := val, retry_count := i1 })
          | .Break residual =>
            let r2 ← core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
              (Option SelectiveNackUpdate) (core.convert.FromSame Unit) residual
            ok (r2, r,
              { s with
                pending_repairs := s1, pending_repair_count := i2, repair_cursor := i3,
                timer_generation := val, retry_count := i1 })
        | .Break residual =>
          let r1 ← core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
            (Option SelectiveNackUpdate) (core.convert.FromSame Unit) residual
          ok (r1, r,
            { s with
              pending_repairs := s1, pending_repair_count := i2, repair_cursor := i3,
              retry_count := i1 })) = ok (.Ok (some upd), r', s') ∧
      SenderInv g r' s' ∧ CursorLeMin s' ∧
      s'.una_ord = s.una_ord ∧ s'.high_ord = s.high_ord ∧ s'.acked = s.acked ∧
      sliceSet s'.pending_repairs s'.una_ord.val s'.high_ord.val =
        insertOrd targetU.val (sliceSet s.pending_repairs s.una_ord.val s.high_ord.val) ∧
      (upd.target_ord = targetU ∧ upd.scheduled_repair = true ∧ upd.exhausted_now = false) ∧
      upd.superseded_deadline_ns =
        (if s.active_timer_generation != 0#u64 then some r.rto_deadline_ns else none) ∧
      ∃ d m n c i k, upd.armed_deadline_ns = some d ∧ d.val = nowNs.val + r.rto_ns.val ∧
        r' = {r with rto_deadline_ns := d} ∧
        s' = {s with
          pending_repairs := m, pending_repair_count := n, repair_cursor := c, timer_generation := i
          active_timer_generation := i, retry_count := k} ∧
        i.val = s.timer_generation.val + 1 ∧
        k.val = if targetU = s.una_ord then s.retry_count.val + 1 else s.retry_count.val := by
  have hrep_ring := h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hdisj0 := h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hrc0 := h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hret_res : ∃ ret1 : U32,
      (if targetU = s.una_ord then s.retry_count + 1#u32 else ok s.retry_count) = ok ret1 ∧
      ret1.val ≤ s.retry_limit.val ∧
      ret1.val = if targetU = s.una_ord then s.retry_count.val + 1 else s.retry_count.val := by
    by_cases heq : targetU = s.una_ord
    · have hlt := hretry_ok heq
      obtain ⟨ret1, hret1, vret1⟩ := success (U32.add_spec (x := s.retry_count) (y := 1#u32) (by
        rw [show (1#u32).val = 1 from rfl, U32.max_eq]; have := U32.le_max s.retry_limit; omega))
      exact ⟨ret1, by simp [heq, hret1], by rw [vret1]; change s.retry_count.val + 1 ≤ _; omega,
        by rw [ite_eq_left heq, vret1]; rfl⟩
    · exact ⟨s.retry_count, by simp [heq], h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, by rw [ite_eq_right heq]⟩
  obtain ⟨ret1, hret_run, hret_le, hret_val⟩ := hret_res
  obtain ⟨_, sR1, hsetRun, _, hringr1, hsetr1⟩ := ring_set_refines s.pending_repairs targetU hrep_ring huna_le hlt_hi
  have hlenr1 : sR1.length = s.pending_repairs.length := by
    obtain ⟨_, w1, h1, h1l, _⟩ := ring_set_spec s.pending_repairs targetU hrep_ring.1 hrep_ring.2.1
    rw [hsetRun, Result.ok.injEq] at h1; cases h1; exact h1l
  have hlen_ins : (insertOrd targetU.val (sliceSet s.pending_repairs s.una_ord.val s.high_ord.val)).length =
      (sliceSet s.pending_repairs s.una_ord.val s.high_ord.val).length + 1 := by
    have haux : ∀ (x : Nat) (l : List Nat), isSortedNodup l = true → mem x l = false →
        (insertOrd x l).length = l.length + 1 := by
      intro x l; induction l with
      | nil => intro _ _; rfl
      | cons a rest ih =>
        intro hs hm
        have hne : a ≠ x := by intro he; subst he; simp [mem] at hm
        have hmr : mem x rest = false := by
          cases h1 : mem x rest
          · rfl
          · have : mem x (a :: rest) = true := by simp [mem, (mem_iff_in x rest).mp h1]
            rw [this] at hm; simp at hm
        unfold insertOrd
        split
        · simp
        · split
          · rename_i _ heq; exact absurd heq.symm hne
          · simp [ih (sortedNodup_tail hs) hmr]
    exact haux targetU.val _ (sliceSet_sorted _ _ _) hnot_rep
  have hrc1_le : s.pending_repair_count.val + 1 ≤ U32.max := by
    have hle1 := slicePopcount_le sR1
    rw [slicePopcount_eq_card sR1 s.una_ord.val s.high_ord.val hringr1, hsetr1, hlen_ins] at hle1
    have := hringr1.2.1; rw [U32.max_eq]; omega
  obtain ⟨rc1, hrc1, vrc1⟩ := success (U32.add_spec (x := s.pending_repair_count) (y := 1#u32) hrc1_le)
  rw [show (1#u32).val = 1 from rfl] at vrc1
  have hdisj1 : SliceDisjoint s.acked sR1 := by
    obtain ⟨_, w1, h1, _, _, hbr⟩ := ring_set_spec s.pending_repairs targetU hrep_ring.1 hrep_ring.2.1
    rw [hsetRun, Result.ok.injEq] at h1; cases h1
    have hd0len := hdisj0.1
    refine ⟨by omega, fun wi hwi bi hbi => ?_⟩
    rw [hbr wi (by omega) bi hbi, ← hdisj0.1]
    by_cases hc : wi = (targetU.val / 64) % s.acked.length ∧ bi = targetU.val % 64
    · rcases hc with ⟨rfl, rfl⟩
      have hba : sliceBit s.acked ((targetU.val / 64) % s.acked.length) (targetU.val % 64) = false := by
        rw [mem_sliceSet _ _ _ _ h.acked_ring_full.1] at hnot_ack
        simp [huna_le, hlt_hi] at hnot_ack; exact hnot_ack
      simp [hba]
    · simp only [hc, ↓reduceIte]; exact hdisj0.2 wi hwi bi hbi
  set cur1 := if rc1 = 1#u32 then targetU else if targetU < s.repair_cursor then targetU else s.repair_cursor
  have hcur_ite : (if rc1 = 1#u32 then ok (sR1, targetU)
      else do
        let i4 ← if targetU < s.repair_cursor then ok targetU else ok s.repair_cursor
        ok (sR1, i4)) = ok (sR1, cur1) := by
    dsimp only [cur1]; split
    · rfl
    · split <;> simp [bind_ok]
  have hcur1_b : s.una_ord.val ≤ cur1.val ∧ cur1.val ≤ s.high_ord.val := by
    dsimp only [cur1]; split
    · omega
    · split
      · omega
      · exact ⟨h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1⟩
  have hcm1 : ∀ x, mem x (sliceSet sR1 s.una_ord.val s.high_ord.val) = true → cur1.val ≤ x := by
    intro x hx
    rw [hsetr1, mem_insertOrd] at hx
    simp only [Bool.or_eq_true, decide_eq_true_eq] at hx
    dsimp only [cur1]
    split
    · rename_i h1
      have hrc_z : (sliceSet s.pending_repairs s.una_ord.val s.high_ord.val).length = 0 := by
        have hv1 : rc1.val = 1 := by rw [h1]; rfl
        omega
      have hemp : sliceSet s.pending_repairs s.una_ord.val s.high_ord.val = [] :=
        List.eq_nil_of_length_eq_zero hrc_z
      rcases hx with rfl | hm
      · exact Nat.le_refl _
      · rw [hemp] at hm; simp [mem] at hm
    · split
      · rename_i _ hlt; rw [UScalar.lt_equiv] at hlt
        rcases hx with rfl | hm
        · exact Nat.le_refl _
        · have := hcm x hm; omega
      · rename_i _ hge; rw [UScalar.lt_equiv] at hge
        rcases hx with rfl | hm
        · omega
        · exact hcm x hm
  obtain ⟨gen1, hgen1, vgen1⟩ := success (U64.add_spec (x := s.timer_generation) (y := 1#u64) hgenFit)
  rw [show (1#u64).val = 1 from rfl] at vgen1
  have hchk_g : U64.checked_add s.timer_generation 1#u64 = some gen1 := u64_checked_add_of_add hgen1
  obtain ⟨dl1, hdl1, vdl1⟩ := success (U64.add_spec (x := nowNs) (y := r.rto_ns) hnowFit)
  have hchk_d : U64.checked_add nowNs r.rto_ns = some dl1 := u64_checked_add_of_add hdl1
  set sup := if s.active_timer_generation != 0#u64 then some r.rto_deadline_ns else none
  have hsup_ite : (if s.active_timer_generation != 0#u64 then ok (some r.rto_deadline_ns) else ok none) = ok sup := by
    dsimp only [sup]; split <;> rfl
  simp only [hret_run, hsetRun, bind_ok, uncurry_apply_pair, hrc1, hcur_ite, hsup_ite, lift,
    hchk_g, hchk_d, core.option.Option.ok_or, core.result.Result.Insts.CoreOpsTry.branch]
  let s1 : RoceSelectiveSenderState :=
    { s with
      pending_repairs := sR1
      pending_repair_count := rc1
      repair_cursor := cur1
      timer_generation := gen1
      active_timer_generation := gen1
      retry_count := ret1 }
  refine ⟨{ target_ord := targetU, scheduled_repair := true, exhausted_now := false,
            superseded_deadline_ns := sup, armed_deadline_ns := some dl1 },
    { r with rto_deadline_ns := dl1 }, s1, rfl, ?_,
    fun x hx => hcm1 x hx, rfl, rfl, rfl, hsetr1, ⟨rfl, rfl, rfl⟩, rfl,
    _, _, _, _, _, _, rfl, vdl1, rfl, rfl, vgen1, hret_val⟩
  refine ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1,
    h.2.2.2.2.2.2.1, by dsimp only [s1]; rw [hlenr1]; exact h.2.2.2.2.2.2.2.1,
    h.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.2.1,
    h.2.2.2.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.2.2.2.1,
    h.2.2.2.2.2.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
    h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hringr1, hdisj1,
    by dsimp only [s1]; rw [hsetr1, hlen_ins, vrc1, hrc0], hcur1_b.1, hcur1_b.2,
    fun h0 => by dsimp only [s1] at h0; omega, hret_le, by simp [s1, hexh],
    by simp [s1, hexh, vgen1, show s.una_ord.val < s.high_ord.val by omega], by simp [s1],
    h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
    h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2⟩

theorem live_selective_timeout_refines {g r s} (token : event.PayloadId) (nowNs : U64) :
    live_selective_timeout r s token nowNs =
      ok (liveTimeout (selectiveSenderState g r s) nowNs.val s.timer_generation.val &&
        decide (r.pacing_timer_payload = token)) := by
  unfold live_selective_timeout liveTimeout selectiveSenderState
  cases hexh : s.exhausted
  · simp only [Bool.false_eq_true, ↓reduceIte, Bool.not_false, Bool.true_and, UScalar.lt_equiv]
    by_cases hlt : s.una_ord.val < s.high_ord.val
    · simp only [hlt, ↓reduceIte, decide_true, Bool.true_and]
      by_cases hnz : s.active_timer_generation.val ≠ 0
      · have hne : (s.active_timer_generation != 0#u64) = true := by
          simp [bne_iff_ne, hnz]
        simp only [hne, ↓reduceIte, UScalar.eq_equiv]
        by_cases hgen : s.active_timer_generation.val = s.timer_generation.val
        · by_cases hdl : r.rto_deadline_ns.val = nowNs.val
          · simp [hgen, hdl, show s.timer_generation.val ≠ 0 by omega]
          · simp [hgen, hdl]
        · simp [hgen]
      · have hne : (s.active_timer_generation != 0#u64) = false := by
          simp [UScalar.eq_equiv]; omega
        simp [hne, hnz]
    · simp [hlt]
  · simp

/-- Shipped `apply_selective_timeout`:
- exhausts cleanly when `retry_count ≥ retry_limit`,
- otherwise schedules exactly `[una_ord, high_ord) \ acked` in strictly increasing order
  (`repair_cursor = una_ord`, restoring `CursorLeMin`), increments `retry_count`, and re-arms
  the generation-tagged timer at `now_ns + rto_ns`. -/
theorem apply_selective_timeout_full {g r s} (h : SenderInv g r s)
    (hexh : s.exhausted = false) (huna_lt : s.una_ord.val < s.high_ord.val)
    (nowNs : U64)
    (hgenFit : s.timer_generation.val + 1 ≤ U64.max)
    (hnowFit : nowNs.val + r.rto_ns.val ≤ U64.max) :
    ∃ upd r' s', apply_selective_timeout r s nowNs = ok (.Ok upd, r', s') ∧
      SenderInv g r' s' ∧ CursorLeMin s' ∧
      s'.una_ord = s.una_ord ∧ s'.high_ord = s.high_ord ∧ s'.acked = s.acked ∧
      (if s.retry_count.val ≥ s.retry_limit.val then
        upd.exhausted_now = true ∧ upd.armed_deadline_ns = none ∧
        s'.exhausted = true ∧ s'.active_timer_generation = 0#u64 ∧ r'.rto_deadline_ns = 0#u64 ∧
        sliceSet s'.pending_repairs s'.una_ord.val s'.high_ord.val = []
      else
        upd.exhausted_now = false ∧
        s'.exhausted = false ∧
        s'.retry_count.val = s.retry_count.val + 1 ∧
        s'.repair_cursor = s.una_ord ∧
        s'.timer_generation.val = s.timer_generation.val + 1 ∧
        s'.active_timer_generation = s'.timer_generation ∧
        r'.rto_deadline_ns.val = nowNs.val + r.rto_ns.val ∧
        upd.armed_deadline_ns = some r'.rto_deadline_ns ∧
        sliceSet s'.pending_repairs s'.una_ord.val s'.high_ord.val =
          diffOrd (rangeOrd s.una_ord.val s.high_ord.val) (sliceSet s.acked s.una_ord.val s.high_ord.val)) ∧
      (∃ d, r' = {r with rto_deadline_ns := d}) ∧
      ∃ m n c i j k e, s' = {s with
        pending_repairs := m, pending_repair_count := n, repair_cursor := c, timer_generation := i
        active_timer_generation := j, retry_count := k, exhausted := e} ∧
        (upd.exhausted_now = true → i.val = s.timer_generation.val + 1 ∧ k = s.retry_count) := by
  unfold apply_selective_timeout
  simp only [ge_iff_le, UScalar.le_equiv]
  have hnotcomp : s.una_ord.val < totalPackets r.pacer.mtu_bytes.val r.pacer.total_bytes.val := by
    have := h.2.2.2.2.2.2.2.2.2.1; omega
  by_cases hlim : s.retry_limit.val ≤ s.retry_count.val
  · simp only [hlim, ↓reduceIte]
    obtain ⟨sup, r', s', hexRun, hinv', hcm', hex', huna', hhi', hack', hemp', _, _, hgen', hact', hdl', _, _, _,
        rfl, m, gen, rfl⟩ := exhaust_selective_sender_full h false hnotcomp hgenFit
    simp only [hexRun, bind_ok, uncurry_apply_pair, core.result.Result.Insts.CoreOpsTry.branch]
    exact ⟨_, _, _, rfl, hinv', hcm', huna', hhi', hack', ⟨rfl, rfl, hex', hact', hdl', hemp'⟩,
      ⟨_, rfl⟩, _, _, _, _, _, _, _, rfl, fun _ => ⟨hgen', rfl⟩⟩
  · simp only [hlim, ↓reduceIte]
    obtain ⟨ret1, hret1, vret1⟩ := success (U32.add_spec (x := s.retry_count) (y := 1#u32) (by
      rw [show (1#u32).val = 1 from rfl, U32.max_eq]; have := U32.le_max s.retry_limit; omega))
    rw [show (1#u32).val = 1 from rfl] at vret1
    obtain ⟨cnt, sR1, hfill, hlenr1, hringr1, hdisj1, hsetr1, hcnt1⟩ :=
      ring_fill_unacked_refines s.acked s.pending_repairs s.una_ord s.high_ord
        h.acked_ring_full h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.1
    obtain ⟨gen1, hgen1, vgen1⟩ := success (U64.add_spec (x := s.timer_generation) (y := 1#u64) hgenFit)
    rw [show (1#u64).val = 1 from rfl] at vgen1
    have hchk_g : U64.checked_add s.timer_generation 1#u64 = some gen1 := u64_checked_add_of_add hgen1
    obtain ⟨dl1, hdl1, vdl1⟩ := success (U64.add_spec (x := nowNs) (y := r.rto_ns) hnowFit)
    have hchk_d : U64.checked_add nowNs r.rto_ns = some dl1 := u64_checked_add_of_add hdl1
    simp only [hret1, hfill, bind_ok, uncurry_apply_pair, lift, hchk_g, hchk_d,
      core.option.Option.ok_or, core.result.Result.Insts.CoreOpsTry.branch]
    let s1 : RoceSelectiveSenderState :=
      { s with
        pending_repairs := sR1
        pending_repair_count := cnt
        repair_cursor := s.una_ord
        timer_generation := gen1
        active_timer_generation := gen1
        retry_count := ret1 }
    have hcm1 : CursorLeMin s1 := by
      intro x hx
      dsimp only [s1] at hx ⊢
      rw [mem_sliceSet _ _ _ _ hringr1.1] at hx
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hx
      exact hx.1.1
    refine ⟨_, { r with rto_deadline_ns := dl1 }, s1, rfl, ?_, hcm1, rfl, rfl, rfl,
      ⟨rfl, hexh, vret1, rfl, vgen1, rfl, vdl1, rfl, hsetr1⟩, ⟨_, rfl⟩,
      _, _, _, _, _, _, _, rfl, fun no => by cases no⟩
    refine ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1,
      h.2.2.2.2.2.2.1, by dsimp only [s1]; rw [hlenr1]; exact h.2.2.2.2.2.2.2.1,
      h.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.2.1,
      h.2.2.2.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.2.2.2.1,
      h.2.2.2.2.2.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
      h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hringr1, hdisj1, hcnt1,
      Nat.le_refl _, h.2.2.2.2.2.2.2.2.1, fun _ => rfl, by dsimp only [s1]; omega, by simp [s1, hexh],
      by simp [s1, hexh, vgen1, huna_lt], by simp [s1],
      h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
      h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2⟩

end SelectiveProof
