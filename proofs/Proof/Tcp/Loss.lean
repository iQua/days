import Proof.Tcp.Cubic

/-! CUBIC on loss: the shipped fast retransmit, recovery inflation and timeout steps are the
specification's RFC 9438 §§4.6–4.8 transitions on every admitted state. -/

namespace TcpProof

open Aeneas Aeneas.Std Result Protocols RustTime TcpSpec

set_option maxHeartbeats 1000000

private theorem thr_le_word (x : ℕ) : min x maxWindow * 7 / 10 ≤ word := by
  rw [word_eq]; simp only [maxWindow, seg]; omega

private theorem thr_le_max (x : ℕ) : max (min x maxWindow * 7 / 10) (2 * seg) ≤ maxWindow := by
  simp only [maxWindow, seg]; omega

private theorem cwnd_17_le (c : ℕ) (h : c ≤ maxWindow) : c * 17 ≤ 2 ^ 64 - 1 + 0 := by
  simp only [maxWindow, seg] at h ⊢; omega

private theorem two_seg_fits : 2 * seg ≤ 2 ^ 64 - 1 := by simp only [seg]; omega

private theorem three_seg_fits (t : ℕ) (h : t ≤ maxWindow) : t + 3 * seg ≤ 2 ^ 64 - 1 := by
  simp only [maxWindow, seg] at h ⊢; omega

theorem reduce_eq (s : tcp.TcpCubic) (flight window : U64) (hm : 0 < s.mss_bytes.val) :
    ∃ r, tcp.TcpCubic.reduce s flight window = ok r ∧
      cubicOf r = { (cubicOf s).reduce (lossFlight flight.val window.val (cubicOf s).windowBytes)
        with prior := window.val } := by
  obtain ⟨bytes, hbytes, vbytes⟩ := scaled_to_bytes_eq window s.mss_bytes hm
  obtain ⟨b, hb, bv⟩ := to_seg_eq (core.cmp.impls.OrdU64.min flight bytes) s.mss_bytes hm
  rw [core.cmp.impls.OrdU64.min_val, vbytes] at bv
  obtain ⟨W, hW, Wv⟩ := max_window
  have hS := scale_val
  have fv : (core.cmp.impls.OrdU64.min b W).val =
      min (toSeg (min flight.val (sat (window.val * s.mss_bytes.val / seg))) s.mss_bytes.val)
        maxWindow := by
    rw [core.cmp.impls.OrdU64.min_val, bv, Wv]
  obtain ⟨m, hm', mv⟩ := mul_ratio_eq (core.cmp.impls.OrdU64.min b W) 7#u64 10#u64 (by decide)
  have seven : (7#u64).val = 7 := rfl
  have ten : (10#u64).val = 10 := rfl
  rw [fv, seven, ten] at mv
  rw [min_eq_left (thr_le_word _)] at mv
  obtain ⟨two, h2, v2⟩ := success (U64.mul_spec (x := 2#u64) (y := tcp.CUBIC_WINDOW_SCALE) (by
    rw [hS, U64.max_eq]; exact two_seg_fits))
  have tv : (2#u64).val = 2 := rfl
  rw [tv, hS] at v2
  refine ⟨_, by simp only [tcp.TcpCubic.reduce, hbytes, tcp.bytes_to_scaled, hb, hW, hm', h2,
    lift, bind_ok]; rfl, ?_⟩
  simp only [cubicOf, Cubic.reduce, Cubic.threshold, lossFlight, Cubic.windowBytes,
    core.cmp.impls.OrdU64.max_val, mv, v2,
    u64_max_val, zero_val]

theorem more_dup_eq (s : tcp.TcpCubic) (h : Admitted (cubicOf s)) :
    ∃ r, tcp.TcpCubic.on_more_duplicate_ack s = ok r ∧
      cubicOf r = if phaseOf s.phase = .recovery
        then { (cubicOf s) with cwnd := min (s.cwnd_scaled.val + seg) maxWindow } else cubicOf s := by
  have hc := h.cwnd
  simp only [cubicOf] at hc
  obtain ⟨W, hW, Wv⟩ := max_window
  have hS := scale_val
  obtain ⟨i, hi, iv⟩ := success (U64.add_spec (x := s.cwnd_scaled) (y := tcp.CUBIC_WINDOW_SCALE) (by
    rw [hS, U64.max_eq]; simp only [maxWindow, seg] at hc ⊢; omega))
  unfold tcp.TcpCubic.on_more_duplicate_ack
  rw [phase_eq_ok]
  cases hp : s.phase <;>
    simp [lift, cubicOf, hp, phaseOf, hi, hW, iv, hS, Wv, core.cmp.impls.OrdU64.min_val]

theorem fast_retransmit_eq (s : tcp.TcpCubic) (flight : U64) (h : Admitted (cubicOf s)) :
    ∃ r, tcp.TcpCubic.on_fast_retransmit s flight = ok r ∧
      let covered := lossFlight flight.val s.cwnd_scaled.val (cubicOf s).windowBytes
      cubicOf r = { ((cubicOf s).reduce covered) with
        wmax := if s.cwnd_scaled.val < s.w_max_scaled.val then s.cwnd_scaled.val * 17 / 20
          else s.cwnd_scaled.val
        cwnd := min ((cubicOf s).threshold covered + 3 * seg) maxWindow
        phase := .recovery } := by
  have hm := h.mss
  have hc := h.cwnd
  simp only [cubicOf] at hm hc
  let covered := lossFlight flight.val s.cwnd_scaled.val (cubicOf s).windowBytes
  obtain ⟨x, hx, xv⟩ := reduce_eq s flight s.cwnd_scaled hm
  change cubicOf x = (cubicOf s).reduce covered at xv
  obtain ⟨W, hW, Wv⟩ := max_window
  have hS := scale_val
  have xc : x.cwnd_scaled.val = s.cwnd_scaled.val := by
    have := congrArg Cubic.cwnd xv; simpa [cubicOf, Cubic.reduce] using this
  have xw : x.w_max_scaled.val = s.w_max_scaled.val := by
    have := congrArg Cubic.wmax xv; simpa [cubicOf, Cubic.reduce] using this
  have xt : x.ssthresh_scaled.val = (cubicOf s).threshold covered := by
    have := congrArg Cubic.ssthresh xv; simpa [cubicOf, Cubic.reduce] using this
  have tle : (cubicOf s).threshold covered ≤ maxWindow := thr_le_max _
  obtain ⟨wm, hwm, wmv⟩ : ∃ wm : U64, (if x.cwnd_scaled < x.w_max_scaled then
      tcp.mul_ratio x.cwnd_scaled 17#u64 20#u64 else ok x.cwnd_scaled) = ok wm ∧
      wm.val = if s.cwnd_scaled.val < s.w_max_scaled.val then s.cwnd_scaled.val * 17 / 20
        else s.cwnd_scaled.val := by
    by_cases q : x.cwnd_scaled < x.w_max_scaled
    · have q' : s.cwnd_scaled.val < s.w_max_scaled.val := by
        have := q; simp only [UScalar.lt_equiv, xc, xw] at this; exact this
      obtain ⟨m, hm2, mv⟩ := mul_ratio_eq x.cwnd_scaled 17#u64 20#u64 (by decide)
      refine ⟨m, by simp only [q, ite_true, hm2], ?_⟩
      have h17 : (17#u64).val = 17 := rfl
      have h20 : (20#u64).val = 20 := rfl
      rw [mv, if_pos q', xc, h17, h20]
      exact min_eq_left (le_trans (Nat.div_le_self _ _) (by
        have := cwnd_17_le s.cwnd_scaled.val hc; exact this))
    · have q' : ¬ s.cwnd_scaled.val < s.w_max_scaled.val := by
        have := q; simp only [UScalar.lt_equiv, xc, xw] at this; exact this
      exact ⟨x.cwnd_scaled, by simp only [q, ite_false], by rw [if_neg q', xc]⟩
  have three' : (3#u64).val = 3 := rfl
  obtain ⟨three, h3, v3⟩ := success (U64.mul_spec (x := 3#u64) (y := tcp.CUBIC_WINDOW_SCALE) (by
    rw [hS, U64.max_eq, three']; exact le_trans (Nat.le_add_left _ _) (three_seg_fits 0 (Nat.zero_le _))))
  obtain ⟨up, hup, upv⟩ := success (U64.add_spec (x := x.ssthresh_scaled) (y := three) (by
    rw [v3, xt, hS, U64.max_eq, three']; exact three_seg_fits _ tle))
  rw [three', hS] at v3
  refine ⟨_, by simp only [tcp.TcpCubic.on_fast_retransmit, hx, hwm, h3, hup, hW, lift, bind_ok]; rfl, ?_⟩
  dsimp only
  rw [← xv]
  simp only [cubicOf, core.cmp.impls.OrdU64.min_val, upv, v3, xt, Wv, wmv, phaseOf]
  rfl

/-- On a lost retransmission the window is converted to whole bytes before
applying the CUBIC reduction. A repeat expiry leaves both saved values alone. -/
theorem timeout_eq (s : tcp.TcpCubic) (flight high : U64) (h : Admitted (cubicOf s)) :
    ∃ r, tcp.TcpCubic.on_timeout s flight (core.num.U64.saturating_sub high flight) = ok r ∧
      cubicOf r = { (cubicOf s).timeout flight.val high.val with
        recover := s.recovery_high_sequence.val } := by
  have hm : 0 < s.mss_bytes.val := h.mss
  obtain ⟨w, hw, wv⟩ := loss_window_eq s.phase s.cwnd_scaled s.ssthresh_scaled
  obtain ⟨x, hx, xv⟩ := reduce_eq s flight w hm
  simp only [cubicOf, Cubic.reduce, Cubic.mk.injEq] at xv
  obtain ⟨xm, _, xt, xp, _, xr, _, _, xw, xe, xs, xk⟩ := xv
  have hp := (phase_eq_iff _ _).mp xp
  have hr := (UScalar.eq_equiv _ _).mpr xr
  obtain ⟨⟨a, b⟩, ha, av⟩ := timeout_loss_eq s.phase s.recovery_high_sequence flight high
    s.cwnd_scaled s.ssthresh_scaled tcp.CUBIC_WINDOW_SCALE s.w_last_max_scaled x.ssthresh_scaled w
    (cubicOf s).windowBytes (cubicOf s).threshold wv xt
  refine ⟨_, by simp only [tcp.TcpCubic.on_timeout, hw, hx, hp, hr, ha, bind_ok]; rfl, ?_⟩
  simp only [cubicOf, scale_val, phaseOf] at av
  simp only [cubicOf, Cubic.timeout, ← av, scale_val, phaseOf, zero_val, xm, xw, xe, xs, xk]

end TcpProof
