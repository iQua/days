import Proof.Tcp.Increment

namespace TcpProof

open Aeneas Aeneas.Std Result RustTcp RustTcp.tcp LeanGuard.Days.TcpEventLog

theorem elapsed_val (now epoch : U64) :
    (core.num.U64.saturating_sub now epoch).val =
      now.val - (encodedEpoch epoch.val).getD now.val := by
  rw [sat_sub, encodedEpoch]
  split
  · rename_i h
    have bound : now.val ≤ maxU64 := U64.le_max now
    rw [h, Nat.sub_eq_zero_of_le bound]
    exact (Nat.sub_self _).symm
  · rfl

/-- The continuation of the original checker's congestion avoidance branch.
    The epoch validation may use the K from the candidate after-state. -/
def nextWindow (w threshold m now acked : Nat) (epoch : Snapshot) : Snapshot :=
  let elapsed := now - epoch.epochStartNs.getD now
  let target := cubicWindow epoch.wMaxScaled epoch.kNs
  let friendly := tcpFriendlyWindow epoch acked
  let window := if target elapsed < friendly then max w friendly else
    cubicAckStep w (target (saturatingAdd elapsed epoch.srttNs))
  setCubicWindow {epoch with caCredit := friendly} m window threshold

private theorem update_run (before s : TcpCubic) (now acked ack : U64)
    (init : (if before.epoch_start_ns = core.num.U64.MAX then before.start_epoch now
      else ok before) = ok s)
    (lo : scale ≤ s.cwnd_scaled.val) (hi : s.cwnd_scaled.val ≤ maxCubicWindow) :
    ∃ x, before.update_cubic_window now acked = ok x ∧ x.mss_bytes = s.mss_bytes ∧
      project x ack = nextWindow s.cwnd_scaled.val s.ssthresh_scaled.val s.mss_bytes.val
        now.val acked.val (project s ack) := by
  obtain ⟨num, den, p, q, g, coeff, hp, hq, hg, friendly⟩ :=
    friendly_refines s acked ack lo hi
  let elapsed := core.num.U64.saturating_sub now s.epoch_start_ns
  obtain ⟨current, hc, cv⟩ := cubic_window_refines s.w_max_scaled s.k_ns elapsed
  dsimp only [elapsed] at hc cv
  simp only [UScalar.lt_equiv] at coeff
  simp only [TcpCubic.update_cubic_window, init, lift, bind_ok, coeff, UScalar.lt_equiv]
  simp only [Aeneas.Std.uncurry, hp, hq, hg, scale_max, hc, bind_ok, friendly]
  by_cases prefer : current.val < tcpFriendlyWindow (project s ack) acked.val
  · simp only [ite_eq_left prefer]
    refine ⟨_, rfl, rfl, ?_⟩
    rw [cv, elapsed_val] at prefer
    simp only [nextWindow, setCubicWindow, project, cubic] at prefer ⊢
    simp only [project, cubic] at friendly
    simp only [core.cmp.impls.OrdU64.max_val, friendly]
    simp only [prefer, ite_true]
  · obtain ⟨raw, hr, rv⟩ := cubic_window_refines s.w_max_scaled s.k_ns
      (core.num.U64.saturating_add elapsed s.srtt_ns)
    obtain ⟨half, top, target, gap, inc, w, hh, ht, hb, hd, hi', hw, wv⟩ :=
      ack_step_refines s.cwnd_scaled raw lo hi
    dsimp only [elapsed] at hr rv
    simp only [ite_eq_right prefer, hr, hh, ht, hb, hd, hi', hw, bind_ok]
    refine ⟨_, rfl, rfl, ?_⟩
    rw [cv, elapsed_val] at prefer
    rw [rv, sat_add, elapsed_val] at wv
    simp only [nextWindow, setCubicWindow, project, cubic] at prefer ⊢
    simp only [project, cubic] at friendly
    simp only [friendly, wv]
    simp only [prefer, ite_false]

theorem update_refines (s : TcpCubic) (now acked ack : U64)
    (lo : scale ≤ s.cwnd_scaled.val) (hi : s.cwnd_scaled.val ≤ maxCubicWindow)
    (peak : s.epoch_start_ns = core.num.U64.MAX → s.w_max_scaled.val ≤ maxCubicWindow)
    (ca : s.phase = .CongestionAvoidance) :
    ∃ x, s.update_cubic_window now acked = ok x ∧ x.mss_bytes = s.mss_bytes ∧
      ∀ (r : Row) (msg : String), r.timeNs = now.val →
        let b := project s ack
        ((do
          let epoch ← if b.epochStartNs.isNone then startCubicEpoch r b else pure b
          let expected := nextWindow b.cwndScaled b.ssthreshScaled s.mss_bytes.val
            r.timeNs acked.val epoch
          LeanGuard.Shared.require r.srcLine (r.after = expected) msg) = .ok () ↔
            r.after = project x ack) := by
  have absent : (project s ack).epochStartNs.isNone = true ↔ s.epoch_start_ns = core.num.U64.MAX := by
    simp only [project, cubic, encodedEpoch, UScalar.eq_equiv,
      show core.num.U64.MAX.val = maxU64 from rfl]
    split <;> simp_all
  by_cases empty : s.epoch_start_ns = core.num.U64.MAX
  · obtain ⟨e, he, w, m, threshold, predicts⟩ := epoch_refines s now ack (peak empty) ca
    obtain ⟨x, hx, mx, xv⟩ := update_run s e now acked ack
      (by rw [ite_eq_left empty, he]) (by rwa [w]) (by rwa [w])
    rw [w, m, threshold] at xv
    refine ⟨x, hx, mx.trans m, ?_⟩
    intro r msg time
    dsimp only
    rw [ite_eq_left (absent.mpr empty), xv, time]
    exact (predicts r time).check (nextWindow _ _ _ _ _) rfl msg
  · obtain ⟨x, hx, mx, xv⟩ := update_run s s now acked ack
      (by rw [ite_eq_right empty]) lo hi
    refine ⟨x, hx, mx, ?_⟩
    intro r msg time
    dsimp only
    rw [ite_eq_right (mt absent.mp empty), xv, time, pure_bind, RoceProof.require_last_iff]
    exact decide_eq_true_iff

end TcpProof
