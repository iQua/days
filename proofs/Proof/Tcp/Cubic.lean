import Proof.Tcp.Root
import Proof.Tcp.Reno

/-! CUBIC: every shipped `TcpCubic` step computes the specification's transition (RFC 9438 §4)
on every admitted state, and keeps the state admitted. -/

namespace TcpProof

open Aeneas Aeneas.Std Result Protocols RustTime TcpSpec

set_option maxHeartbeats 1000000

/-- The specification's view of a CUBIC state: every field, so the view is injective. -/
def cubicOf (s : tcp.TcpCubic) : Cubic :=
  { smss := s.mss_bytes.val, cwnd := s.cwnd_scaled.val, ssthresh := s.ssthresh_scaled.val,
    phase := phaseOf s.phase, dupacks := s.duplicate_acks.val,
    recover := s.recovery_high_sequence.val, wmax := s.w_max_scaled.val,
    prior := s.w_last_max_scaled.val, west := s.w_est_scaled.val,
    epoch := s.epoch_start_ns.val, srtt := s.srtt_ns.val, k := s.k_ns.val }

/-- The admitted CUBIC domain: validation (`validate.rs`, the TCP generator check) refuses any
other controller state. -/
structure Admitted (s : Cubic) : Prop where
  mss : 0 < s.smss
  floor : seg ≤ s.cwnd
  cwnd : s.cwnd ≤ maxWindow
  ssthresh : s.ssthresh ≤ maxWindow
  west : s.west ≤ maxWindow
  wmax : s.wmax ≤ maxWindow
  prior : s.prior ≤ maxWindow

theorem seg_le_max : seg ≤ maxWindow := by simp [seg, maxWindow]

theorem start_eq (s : tcp.TcpCubic) (now : U64) (h : Admitted (cubicOf s)) :
    ∃ r, tcp.TcpCubic.start_epoch s now = ok r ∧ cubicOf r = (cubicOf s).start now.val := by
  have hw := h.wmax
  have hc := h.cwnd
  simp only [cubicOf] at hw hc
  -- The gap to the peak stays within the window limit.
  have gap : (core.num.U64.saturating_sub (if s.w_max_scaled = 0#u64 then s.cwnd_scaled
      else s.w_max_scaled) s.cwnd_scaled).val ≤ maxWindow := by
    rw [sat_sub_val]; split_ifs <;> omega
  obtain ⟨k, hk, kv⟩ := k_eq _ gap
  rw [sat_sub_val] at kv
  unfold tcp.TcpCubic.start_epoch
  refine ⟨_, by simp only [apply_ite ok, bind_ok, lift] ; simp only [← apply_ite ok, hk, bind_ok]; rfl, ?_⟩
  simp only [cubicOf, Cubic.start, kOf, kv]
  by_cases a : s.w_max_scaled = 0#u64
  · have a' : s.w_max_scaled.val = 0 := by rw [a]; rfl
    by_cases b : s.w_last_max_scaled = 0#u64
    · have b' : s.w_last_max_scaled.val = 0 := by rw [b]; rfl
      simp [a, b, a', b']
    · have b' : s.w_last_max_scaled.val ≠ 0 := fun e => b (UScalar.eq_of_val_eq (by rw [e]; rfl))
      simp [a, b, a', b']
  · have a' : s.w_max_scaled.val ≠ 0 := fun e => a (UScalar.eq_of_val_eq (by rw [e]; rfl))
    by_cases b : s.w_last_max_scaled = 0#u64
    · have b' : s.w_last_max_scaled.val = 0 := by rw [b]; rfl
      simp [a, b, a', b']
    · have b' : s.w_last_max_scaled.val ≠ 0 := fun e => b (UScalar.eq_of_val_eq (by rw [e]; rfl))
      simp [a, b, a', b']

/-- `Cubic.grow` after its epoch start. -/
def growAt (e : Cubic) (now acked : ℕ) : Cubic :=
  let t := now - e.epoch
  let inc := if e.west < e.prior then acked * 9 * seg / (17 * e.cwnd) else acked * seg / e.cwnd
  let west := min maxWindow (sat (e.west + inc))
  let cwnd :=
    if wCubic e.wmax e.k t < west then max e.cwnd west
    else
      let target := min (e.cwnd + e.cwnd / 2) (max e.cwnd (wCubic e.wmax e.k (sat (t + e.srtt))))
      min maxWindow (e.cwnd + (target - e.cwnd) * seg / e.cwnd)
  { e with west, cwnd }

theorem grow_at (s : Cubic) (now acked : ℕ) :
    s.grow now acked = growAt (if s.epoch = word then s.start now else s) now acked := rfl

theorem start_admitted {s : Cubic} (h : Admitted s) (now : ℕ) : Admitted (s.start now) := by
  obtain ⟨m, f, c, t, w, x, p⟩ := h
  refine ⟨m, f, c, t, ?_, ?_, ?_⟩ <;> simp only [Cubic.start] <;> first | omega | (split_ifs <;> omega)

private theorem scaled_growth {a n d c : ℕ} (hc : seg ≤ c) (hn : n ≤ d) (hd : 0 < d) :
    a * n * seg / (d * c) ≤ a := by
  apply Nat.div_le_of_le_mul
  calc a * n * seg ≤ a * d * c := Nat.mul_le_mul (Nat.mul_le_mul_left a hn) hc
    _ = d * c * a := by ring

theorem grow_eq (s : tcp.TcpCubic) (now acked : U64) (h : Admitted (cubicOf s)) :
    ∃ r, tcp.TcpCubic.update_cubic_window s now acked = ok r ∧
      cubicOf r = (cubicOf s).grow now.val acked.val := by
  rw [grow_at]
  unfold tcp.TcpCubic.update_cubic_window
  refine bind_exists (fun e => cubicOf e = (if (cubicOf s).epoch = word then
      (cubicOf s).start now.val else cubicOf s)) _ ?_ ?_
  · by_cases z : s.epoch_start_ns = core.num.U64.MAX
    · have z' : (cubicOf s).epoch = word := by simp only [cubicOf]; rw [z, u64_max_val]
      obtain ⟨r, hr, rv⟩ := start_eq s now h
      exact ⟨r, by simp only [z, ite_true, hr], by rw [rv, if_pos z']⟩
    · have z' : ¬ (cubicOf s).epoch = word := by
        simp only [cubicOf]; rw [← u64_max_val]; exact fun e => z (UScalar.eq_of_val_eq e)
      exact ⟨s, by simp only [z, ite_false], by rw [if_neg z']⟩
  intro e he
  have ha : Admitted (cubicOf e) := by
    rw [he]; split_ifs
    · exact start_admitted h _
    · exact h
  rw [← he]
  obtain ⟨m, f, c, t, w, x, p⟩ := ha
  simp only [cubicOf] at m f c t w x p
  have hS := scale_val
  obtain ⟨W, hW, Wv⟩ := max_window
  have hacked := u64_le acked
  rw [word_eq] at hacked
  -- Figure 4.
  obtain ⟨num, den, hnd, nv, dv, ndv⟩ : ∃ num den : U64,
      (if e.w_est_scaled < e.w_last_max_scaled then ok (9#u64, 17#u64) else ok (1#u64, 1#u64) :
        Result (U64 × U64)) = ok (num, den) ∧
      (num.val = if e.w_est_scaled.val < e.w_last_max_scaled.val then 9 else 1) ∧
      (den.val = if e.w_est_scaled.val < e.w_last_max_scaled.val then 17 else 1) ∧
      num.val ≤ den.val := by
    by_cases q : e.w_est_scaled < e.w_last_max_scaled
    · have q' : e.w_est_scaled.val < e.w_last_max_scaled.val := q
      exact ⟨9#u64, 17#u64, by simp only [q, ite_true], by rw [if_pos q']; rfl,
        by rw [if_pos q']; rfl, by decide⟩
    · have q' : ¬ e.w_est_scaled.val < e.w_last_max_scaled.val := q
      exact ⟨1#u64, 1#u64, by simp only [q, ite_false], by rw [if_neg q']; rfl,
        by rw [if_neg q']; rfl, le_refl _⟩
  obtain ⟨i, hi, iv⟩ := success (U64.mul_spec (x := num) (y := tcp.CUBIC_WINDOW_SCALE) (by
    rw [hS, nv, U64.max_eq]; simp only [seg]; split_ifs <;> omega))
  obtain ⟨i1, hi1, i1v⟩ := success (U64.mul_spec (x := den) (y := e.cwnd_scaled) (by
    rw [dv, U64.max_eq]; simp only [maxWindow, seg] at c; split_ifs <;> omega))
  have dpos : 0 < den.val := by rw [dv]; split_ifs <;> omega
  obtain ⟨g, hg, gv⟩ := mul_ratio_eq acked i i1 (by rw [i1v]; simp only [seg] at f; positivity)
  rw [iv, i1v, hS] at gv
  have gle : acked.val * (num.val * seg) / (den.val * e.cwnd_scaled.val) ≤ word := by
    rw [word_eq]
    have := scaled_growth (a := acked.val) (n := num.val) (d := den.val) (c := e.cwnd_scaled.val)
      f ndv dpos
    rw [← mul_assoc]; omega
  rw [min_eq_left gle] at gv
  obtain ⟨wc, hwc, wcv⟩ := window_eq e.w_max_scaled e.k_ns
    (core.num.U64.saturating_sub now e.epoch_start_ns)
  rw [sat_sub_val] at wcv
  have inc : acked.val * (num.val * seg) / (den.val * e.cwnd_scaled.val) =
      if e.w_est_scaled.val < e.w_last_max_scaled.val
      then acked.val * 9 * seg / (17 * e.cwnd_scaled.val) else acked.val * seg / e.cwnd_scaled.val := by
    rw [nv, dv]; split_ifs <;> ring_nf
  simp only [lift, bind_ok, hnd, uncurry_apply_pair, hi, hi1, hg, hW, hwc]
  have westv : (core.cmp.impls.OrdU64.min (core.num.U64.saturating_add e.w_est_scaled g) W).val =
      min maxWindow (sat (e.w_est_scaled.val + (if e.w_est_scaled.val < e.w_last_max_scaled.val
        then acked.val * 9 * seg / (17 * e.cwnd_scaled.val)
        else acked.val * seg / e.cwnd_scaled.val))) := by
    rw [core.cmp.impls.OrdU64.min_val, sat_add_val, gv, inc, Wv, min_comm]
  by_cases lt : wc < core.cmp.impls.OrdU64.min (core.num.U64.saturating_add e.w_est_scaled g) W
  · have lt' : wc.val < (core.cmp.impls.OrdU64.min (core.num.U64.saturating_add e.w_est_scaled g) W).val := lt
    refine ⟨_, by simp only [lt, ite_true]; rfl, ?_⟩
    rw [westv, wcv] at lt'
    dsimp only [cubicOf, growAt]
    simp only [core.cmp.impls.OrdU64.max_val, westv]
    generalize hX : min maxWindow (sat (e.w_est_scaled.val + (if e.w_est_scaled.val < e.w_last_max_scaled.val
      then acked.val * 9 * seg / (17 * e.cwnd_scaled.val)
      else acked.val * seg / e.cwnd_scaled.val))) = X at lt' ⊢
    simp only [lt', ite_true]
  · have ge' : ¬ wc.val < (core.cmp.impls.OrdU64.min (core.num.U64.saturating_add e.w_est_scaled g) W).val := lt
    rw [westv, wcv] at ge'
    obtain ⟨wc2, hwc2, wcv2⟩ := window_eq e.w_max_scaled e.k_ns
      (core.num.U64.saturating_add (core.num.U64.saturating_sub now e.epoch_start_ns) e.srtt_ns)
    rw [sat_add_val, sat_sub_val] at wcv2
    obtain ⟨hf, hhf, hfv⟩ := success (U64.div_spec e.cwnd_scaled (y := 2#u64) (by decide))
    have two : (2#u64).val = 2 := rfl
    rw [two] at hfv
    obtain ⟨up, hup, upv⟩ := success (U64.add_spec (x := e.cwnd_scaled) (y := hf) (by
      rw [hfv, U64.max_eq]; simp only [maxWindow, seg] at c; omega))
    obtain ⟨tg, htg, tgv⟩ := clamp_eq wc2 e.cwnd_scaled up (by rw [upv]; omega)
    obtain ⟨d, hd, dv', _⟩ := success (U64.sub_spec (x := tg) (y := e.cwnd_scaled) (by
      rw [tgv]; omega))
    obtain ⟨q, hq, qv⟩ := mul_ratio_eq d tcp.CUBIC_WINDOW_SCALE e.cwnd_scaled (by
      simp only [seg] at f; omega)
    have dle : d.val ≤ e.cwnd_scaled.val / 2 := by rw [dv', tgv, upv, hfv]; omega
    have qle : d.val * tcp.CUBIC_WINDOW_SCALE.val / e.cwnd_scaled.val ≤ seg / 2 := by
      rw [hS]
      apply Nat.div_le_of_le_mul
      simp only [seg]
      omega
    rw [min_eq_left (by rw [word_eq]; simp only [seg] at qle; omega)] at qv
    obtain ⟨n2, hn2, n2v⟩ := success (U64.add_spec (x := e.cwnd_scaled) (y := q) (by
      rw [qv, U64.max_eq]; simp only [maxWindow, seg] at c qle; omega))
    refine ⟨_, by simp only [lt, ite_false, hhf, hup, hwc2, htg, hd, hq, hn2, bind_ok]; rfl, ?_⟩
    dsimp only [cubicOf, growAt]
    simp only [core.cmp.impls.OrdU64.min_val, westv, Wv, n2v, qv, dv', tgv, upv, hfv, wcv2, hS]
    generalize hX : min maxWindow (sat (e.w_est_scaled.val + (if e.w_est_scaled.val < e.w_last_max_scaled.val
      then acked.val * 9 * seg / (17 * e.cwnd_scaled.val)
      else acked.val * seg / e.cwnd_scaled.val))) = X at ge' ⊢
    have hmid : max e.cwnd_scaled.val (min (wCubic e.w_max_scaled.val e.k_ns.val
        (sat (now.val - e.epoch_start_ns.val + e.srtt_ns.val)))
        (e.cwnd_scaled.val + e.cwnd_scaled.val / 2)) =
        min (e.cwnd_scaled.val + e.cwnd_scaled.val / 2) (max e.cwnd_scaled.val (wCubic e.w_max_scaled.val
          e.k_ns.val (sat (now.val - e.epoch_start_ns.val + e.srtt_ns.val)))) := by omega
    rw [if_neg ge']
    simp only [sat, word_eq] at hmid ⊢
    rw [hmid, min_comm (maxWindow)]

theorem exit_eq (s : tcp.TcpCubic) :
    ∃ r, tcp.TcpCubic.on_recovery_exit s = ok r ∧
      cubicOf r = { (cubicOf s) with
        cwnd := max seg (min s.ssthresh_scaled.val maxWindow)
        phase := .avoidance
        dupacks := 0 } := by
  obtain ⟨W, hW, Wv⟩ := max_window
  obtain ⟨c, hc, cv⟩ := clamp_eq s.ssthresh_scaled tcp.CUBIC_WINDOW_SCALE W (by
    rw [scale_val, Wv]; exact seg_le_max)
  refine ⟨_, by simp only [tcp.TcpCubic.on_recovery_exit, hW, hc, bind_ok]; rfl, ?_⟩
  simp only [cubicOf, cv, scale_val, Wv, phaseOf, zero_val]

@[simp] theorem start_recover (c : Cubic) (now : ℕ) : (c.start now).recover = c.recover := rfl

@[simp] theorem grow_recover (c : Cubic) (now a : ℕ) : (c.grow now a).recover = c.recover := by
  simp only [Cubic.grow]; split_ifs <;> rfl

/-- Setting recover back to its old value after a step that keeps it. -/
theorem recover_back (c : Cubic) (v : ℕ) (h : c.recover = v) : { c with recover := v } = c := by
  subst h; rfl

/-- RFC 6298 (2.2)–(2.3) for CUBIC's smoothed RTT, as shipped in `on_new_ack`. -/
theorem smooth_val (srtt rtt : U64) (z : ¬ srtt = 0#u64) :
    ∃ r : U64, (do
        let i1 ← core.convert.num.FromU128U64.from srtt * 7#u128
        let i3 ← i1 + core.convert.num.FromU128U64.from (core.cmp.impls.OrdU64.max rtt 1#u64)
        let i4 ← i3 / 8#u128
        ok (UScalar.cast .U64 i4) : Result U64) = ok r ∧ r.val = smooth srtt.val rtt.val := by
  have one : (1#u64).val = 1 := rfl
  have z' : srtt.val ≠ 0 := fun e => z (UScalar.eq_of_val_eq (by rw [e]; rfl))
  have hs := u64_le srtt
  have hr := u64_le rtt
  rw [word_eq] at hs hr
  have mx : (core.cmp.impls.OrdU64.max rtt 1#u64).val = max rtt.val 1 := by
    rw [core.cmp.impls.OrdU64.max_val, one]
  have seven : (7#u128).val = 7 := rfl
  have eight : (8#u128).val = 8 := rfl
  obtain ⟨a, ha, av⟩ := success (U128.mul_spec (x := core.convert.num.FromU128U64.from srtt)
    (y := 7#u128) (by rw [core.convert.num.FromU128U64.from_val_eq, seven, U128.max_eq]; omega))
  obtain ⟨b, hb, bv⟩ := success (U128.add_spec (x := a)
    (y := core.convert.num.FromU128U64.from (core.cmp.impls.OrdU64.max rtt 1#u64)) (by
      rw [av, core.convert.num.FromU128U64.from_val_eq, core.convert.num.FromU128U64.from_val_eq,
        seven, mx, U128.max_eq]; omega))
  obtain ⟨c, hc, cv⟩ := success (U128.div_spec b (y := 8#u128) (by decide))
  rw [eight, bv, av, seven, core.convert.num.FromU128U64.from_val_eq,
    core.convert.num.FromU128U64.from_val_eq, mx] at cv
  refine ⟨UScalar.cast .U64 c, by simp only [bind_ok, ha, hb, hc], ?_⟩
  rw [UScalar.cast_val_mod_pow_of_inBounds_eq _ _ (by simp; rw [cv]; omega), cv, smooth,
    if_neg z', Nat.mul_comm]

theorem cubic_new_ack (s : tcp.TcpCubic) (a now rtt ack : U64) (h : Admitted (cubicOf s)) :
    ∃ r, tcp.TcpCubic.on_new_ack s a now rtt ack = ok r ∧
      cubicOf r = { (cubicOf s).newAck a.val now.val rtt.val ack.val with
        recover := s.recovery_high_sequence.val } := by
  have hm := h.mss
  simp only [cubicOf] at hm
  obtain ⟨ac, hac, acv⟩ := to_seg_eq a s.mss_bytes hm
  obtain ⟨W, hW, Wv⟩ := max_window
  have hS := scale_val
  have hc := h.cwnd
  have hf := h.floor
  simp only [cubicOf] at hc hf
  unfold tcp.TcpCubic.on_new_ack
  simp only [lift, bind_ok]
  refine bind_exists (fun x : U64 => x.val = smooth s.srtt_ns.val rtt.val) _ ?_ ?_
  · by_cases z : s.srtt_ns = 0#u64
    · have z' : s.srtt_ns.val = 0 := by rw [z]; rfl
      refine ⟨_, by simp only [z, ite_true]; rfl, ?_⟩
      rw [core.cmp.impls.OrdU64.max_val, smooth, if_pos z']; rfl
    · obtain ⟨r, hr, rv⟩ := smooth_val s.srtt_ns rtt z
      exact ⟨r, by simp only [z, ite_false, hr], rv⟩
  intro sr srv
  -- The state after resetting the duplicate count and smoothing the RTT.
  have h0 : Admitted (cubicOf { s with duplicate_acks := 0#u64, srtt_ns := sr }) := by
    obtain ⟨m, f, c, t, w, x, p⟩ := h
    exact ⟨m, f, c, t, w, x, p⟩
  simp only [hac, bind_ok]
  cases hp : s.phase with
  | SlowStart =>
    simp only
    obtain ⟨i1, hi1, i1v⟩ := success (U64.add_spec (x := s.cwnd_scaled)
      (y := core.cmp.impls.OrdU64.min ac tcp.CUBIC_WINDOW_SCALE) (by
        rw [core.cmp.impls.OrdU64.min_val, hS, U64.max_eq]; simp only [maxWindow, seg] at hc ⊢; omega))
    have wv : (core.cmp.impls.OrdU64.min i1 W).val =
        min (s.cwnd_scaled.val + min (toSeg a.val s.mss_bytes.val) seg) maxWindow := by
      rw [core.cmp.impls.OrdU64.min_val, i1v, core.cmp.impls.OrdU64.min_val, hS, acv, Wv]
    simp only [hi1, hW, bind_ok]
    by_cases g : core.cmp.impls.OrdU64.min i1 W ≥ s.ssthresh_scaled
    · have g' : s.ssthresh_scaled.val ≤ min (s.cwnd_scaled.val + min (toSeg a.val s.mss_bytes.val) seg)
          maxWindow := by have := g; rw [ge_iff_le, UScalar.le_equiv, wv] at this; exact this
      have hx : Admitted (cubicOf { s with
          cwnd_scaled := core.cmp.impls.OrdU64.min i1 W
          phase := tcp.TcpPhase.CongestionAvoidance
          duplicate_acks := 0#u64
          srtt_ns := sr }) := by
        obtain ⟨m, f, c, t, w, x, p⟩ := h
        refine ⟨m, ?_, ?_, t, w, x, p⟩
        · show seg ≤ (core.cmp.impls.OrdU64.min i1 W).val
          rw [wv]; exact le_min (le_trans f (Nat.le_add_right _ _)) seg_le_max
        · show (core.cmp.impls.OrdU64.min i1 W).val ≤ maxWindow
          rw [wv]; exact min_le_right _ _
      obtain ⟨r, hr, rv⟩ := start_eq _ now hx
      refine ⟨r, by simp only [g, ite_true, hr], ?_⟩
      rw [rv]
      have hX : cubicOf { s with
          cwnd_scaled := core.cmp.impls.OrdU64.min i1 W
          phase := tcp.TcpPhase.CongestionAvoidance
          duplicate_acks := 0#u64
          srtt_ns := sr } = { (cubicOf s) with
            dupacks := 0
            srtt := smooth s.srtt_ns.val rtt.val
            cwnd := min (s.cwnd_scaled.val + min (toSeg a.val s.mss_bytes.val) seg) maxWindow
            phase := .avoidance } := by
        simp only [cubicOf, wv, srv, zero_val, phaseOf]
      rw [hX]
      simp only [Cubic.newAck, cubicOf, hp, phaseOf, if_pos g']
      rw [recover_back _ _ (by simp only [start_recover])]
    · have g' : ¬ s.ssthresh_scaled.val ≤ min (s.cwnd_scaled.val + min (toSeg a.val s.mss_bytes.val) seg)
          maxWindow := by have := g; rw [ge_iff_le, UScalar.le_equiv, wv] at this; exact this
      refine ⟨_, by simp only [g, ite_false]; rfl, ?_⟩
      simp only [Cubic.newAck, cubicOf, hp, phaseOf, if_neg g', srv, wv, zero_val]
  | CongestionAvoidance =>
    obtain ⟨r, hr, rv⟩ := grow_eq { s with duplicate_acks := 0#u64, srtt_ns := sr } now ac h0
    have hX : cubicOf { s with duplicate_acks := 0#u64, srtt_ns := sr } = { (cubicOf s) with
        dupacks := 0
        srtt := smooth s.srtt_ns.val rtt.val } := by
      simp only [cubicOf, srv, zero_val]
    rw [hX, acv] at rv
    rw [hp] at hr
    refine ⟨r, by simp only [hr], ?_⟩
    rw [rv]
    simp only [Cubic.newAck, cubicOf, hp, phaseOf]
    rw [recover_back _ _ (by simp only [grow_recover])]
  | FastRecovery =>
    simp only
    by_cases z : s.recovery_high_sequence != 0#u64
    · have z' : s.recovery_high_sequence.val ≠ 0 := by
        intro e; simp only [bne_iff_ne, ne_eq] at z; exact z (UScalar.eq_of_val_eq (by rw [e]; rfl))
      by_cases fa : ack ≥ s.recovery_high_sequence
      · have fa' : s.recovery_high_sequence.val ≤ ack.val := fa
        obtain ⟨x, hx, xv⟩ := exit_eq { s with duplicate_acks := 0#u64, srtt_ns := sr }
        have hxa : Admitted (cubicOf x) := by
          obtain ⟨m, f, c, t, w, x', p⟩ := h
          rw [xv]
          exact ⟨m, le_max_left _ _, max_le seg_le_max (min_le_right _ _), t, w, x', p⟩
        obtain ⟨r, hr, rv⟩ := start_eq x now hxa
        rw [hp] at hx
        refine ⟨r, by simp only [z, ite_true, fa, hx, bind_ok, hr], ?_⟩
        rw [rv, xv]
        have hfull : full s.recovery_high_sequence.val ack.val := ⟨z', fa'⟩
        simp only [Cubic.newAck, cubicOf, hp, phaseOf, if_pos hfull, srv, zero_val]
        rw [recover_back _ _ (by simp only [start_recover])]
      · have fa' : ¬ s.recovery_high_sequence.val ≤ ack.val := fa
        obtain ⟨d, hd, dv⟩ := deflate_eq s.cwnd_scaled ac tcp.CUBIC_WINDOW_SCALE
        refine ⟨_, by simp only [z, ite_true, fa, ite_false, hd, bind_ok]; rfl, ?_⟩
        rw [acv, hS] at dv
        have hfull : ¬ full s.recovery_high_sequence.val ack.val := fun h => fa' h.2
        simp only [Cubic.newAck, cubicOf, hp, phaseOf, if_neg hfull, srv, zero_val, dv]
    · have z' : s.recovery_high_sequence.val = 0 := by
        simp only [bne_iff_ne, ne_eq, not_not] at z; rw [z]; rfl
      obtain ⟨d, hd, dv⟩ := deflate_eq s.cwnd_scaled ac tcp.CUBIC_WINDOW_SCALE
      refine ⟨_, by simp only [z, hd, bind_ok]; rfl, ?_⟩
      rw [acv, hS] at dv
      have hfull : ¬ full s.recovery_high_sequence.val ack.val := fun h => h.1 z'
      simp only [Cubic.newAck, cubicOf, hp, phaseOf, if_neg hfull, srv, zero_val, dv]

end TcpProof
