import Proof.Nscc.Room
import Proof.Nscc.Words
import Proof.Card.Call
import Proof.Time.Funs

/-!
# The steps of the controller are those of the specification

`Good` says that a configuration is admitted for a flow and that its four products are those of the specification. Each theorem
starts from a state with `Room`, and says that the Rust function returns, with the state of the specification. `Room` of the next
state is in `Proof.Nscc.Room`.
-/

namespace NsccProof

open Aeneas Aeneas.Std Result Protocols RustTime
open NsccSpec (Q16)

def configOf (c : nscc.NsccConfig) : NsccSpec.Config where
  linkBps := c.link_bps.val
  mtuBytes := c.mtu_bytes.val
  baseRttNs := c.base_rtt_ns.val
  targetNs := c.target_ns.val
  qaThresholdNs := if c.qa_threshold_ns.val = 18446744073709551615 then none else some c.qa_threshold_ns.val

def stateOf (s : nscc.NsccState) : NsccSpec.State where
  cwnd := s.cwnd.val
  inflight := s.inflight.val
  baseRttNs := s.base_rtt_ns.val
  maxWnd := s.max_wnd.val
  achievedBytes := s.achieved_bytes.val
  receivedBytes := s.received_bytes.val
  fiCount := s.fi_count.val
  triggerQa := s.trigger_qa
  qaEndNs := s.qa_end_ns.val
  bytesToIgnore := s.bytes_to_ignore.val
  bytesIgnored := s.bytes_ignored.val
  incBytes := s.inc_bytes.val
  lastAdjustNs := s.last_adjust_ns.val
  increaseMode := s.increase_mode
  lastDecNs := s.last_dec_ns.val
  avgDelayQ16 := s.avg_delay_q16.val
  prevRcvdUnits := s.prev_rcvd_units.val

/-- The configuration of a flow with `bytes` bytes. -/
structure Good (c : nscc.NsccConfig) (bytes : Nat) : Prop where
  admitted : Admitted (configOf c) bytes
  bdp : c.bdp_bytes.val = (configOf c).bdp
  fi : c.fair_increase.val = (configOf c).fi
  alpha : c.proportional_q16.val = (configOf c).alphaQ16
  eta : c.eta_bytes.val = (configOf c).eta

/-- The events of a flow bring less than `2^62` bytes in all. -/
def mostEvents : Nat := 4611686018427387904

theorem q16_val : nscc.Q16.val = 65536 := by simp [nscc.Q16]
theorem near_zero_val : nscc.NEAR_ZERO_NS.val = 1000 := by simp [nscc.NEAR_ZERO_NS]

variable {c : nscc.NsccConfig} {s : nscc.NsccState} {bytes budget fresh : Nat}

/-! ## The bounds that a step needs -/

/-- The numbers of a configuration. -/
structure Small (c : nscc.NsccConfig) : Prop where
  mtu : 1 ≤ c.mtu_bytes.val
  mtuTop : c.mtu_bytes.val ≤ 4294967295
  base : 1 ≤ c.base_rtt_ns.val
  baseTop : c.base_rtt_ns.val ≤ 4294967295
  target : 1 ≤ c.target_ns.val
  targetTop : c.target_ns.val ≤ 4294967295
  window : limit (configOf c) ≤ 4294967295
  eta : c.eta_bytes.val ≤ 18446744073710

theorem link_rtt {c : NsccSpec.Config} (h : limit c ≤ 4294967295) : c.linkBps * c.baseRttNs ≤ 22906492245333333333 := by
  have : 3 * c.linkBps * c.baseRttNs / 16000000000 ≤ limit c := Nat.le_max_right _ _
  rw [Nat.mul_assoc] at this
  omega

theorem mtu_bdp {c : NsccSpec.Config} (r : Ranges c) : c.mtuBytes * c.bdp ≤ 4294967295 * 2863311530 := by
  have := link_rtt r.window
  exact Nat.mul_le_mul r.mtuTop (by unfold NsccSpec.Config.bdp; omega)

theorem Good.small (g : Good c bytes) : Small c := by
  have r := ranges g.admitted.valid
  have product := mtu_bdp r
  refine ⟨r.mtu, r.mtuTop, r.base, r.baseTop, r.target, r.targetTop, r.window, ?_⟩
  rw [g.eta]
  unfold NsccSpec.Config.eta
  omega

/-! ## The largest window -/

theorem max_window_eq (link mtu rtt : U64) (hrtt : rtt.val ≤ 4294967295)
    (small : 3 * link.val * rtt.val / 16000000000 ≤ 4294967295) :
    ∃ w, nscc.max_window link mtu rtt = ok w ∧ w.val = max mtu.val (3 * link.val * rtt.val / 16000000000) := by
  have n3 : (3#u64).val = 3 := by simp
  have n9 : (1000000000#u64).val = 1000000000 := by simp
  have n16 : (16#u64).val = 16 := by simp
  obtain ⟨three, e1, v1⟩ := mul64 (x := 3#u64) (y := rtt) (by rw [n3]; omega)
  obtain ⟨q, e2, v2⟩ := div64 link (y := 1000000000#u64) (by rw [n9]; omega)
  obtain ⟨r, e3, v3⟩ := rem64 link (y := 1000000000#u64) (by rw [n9]; omega)
  rw [n3] at v1
  rw [n9] at v2 v3
  have parts : 3 * link.val * rtt.val = 1000000000 * (three.val * q.val) + three.val * r.val := by
    have : link.val = 1000000000 * q.val + r.val := by rw [v2, v3]; exact (Nat.div_add_mod _ _).symm
    rw [v1, this]; ring
  have low : three.val * r.val ≤ 12884901885 * 999999999 := Nat.mul_le_mul (by omega) (by omega)
  obtain ⟨whole, e4, v4⟩ := mul64 (x := three) (y := q) (by omega)
  obtain ⟨rest, e5, v5⟩ := mul64 (x := three) (y := r) (by omega)
  obtain ⟨rest', e6, v6⟩ := div64 rest (y := 1000000000#u64) (by rw [n9]; omega)
  rw [n9] at v6
  obtain ⟨sum, e7, v7⟩ := add64 (x := whole) (y := rest') (by omega)
  obtain ⟨window, e8, v8⟩ := div64 sum (y := 16#u64) (by rw [n16]; omega)
  rw [n16] at v8
  have value : window.val = 3 * link.val * rtt.val / 16000000000 := by omega
  unfold nscc.max_window
  simp only [e1, e2, e3, e4, e5, e6, e7, e8, bind_ok, UScalar.lt_equiv]
  split
  · exact ⟨mtu, rfl, by omega⟩
  · exact ⟨window, rfl, by omega⟩

/-- `max_window` for a round trip that is at most the configured one. -/
theorem max_window_refines (k : Small c) (rtt : U64) (le : rtt.val ≤ c.base_rtt_ns.val) :
    ∃ w, nscc.max_window c.link_bps c.mtu_bytes rtt = ok w ∧ w.val = (configOf c).maxWndAt rtt.val := by
  have top := k.baseTop
  have mono := maxWndAt_mono (configOf c) le
  have window : (configOf c).maxWndAt c.base_rtt_ns.val ≤ 4294967295 := k.window
  exact max_window_eq _ _ _ (by omega) (Nat.le_trans (Nat.le_trans (Nat.le_max_right _ _) mono) window)

/-! ## Before the reactions -/

theorem newly_received_refines (units prev : U64) (h : 256 * units.val ≤ 1099511627520) :
    ∃ n, nscc.newly_received units prev = ok n ∧ n.val = NsccSpec.newlyRcvd units.val prev.val := by
  have n256 : (256#u64).val = 256 := by simp
  obtain ⟨n, e, v⟩ := mul64 (x := core.num.U64.saturating_sub units prev) (y := 256#u64) (by rw [sat64, n256]; omega)
  unfold nscc.newly_received
  exact ⟨n, by simp only [lift, bind_ok, e], by rw [v, sat64, n256]; rfl⟩

theorem update_base_rtt_refines (k : Small c) (base : s.base_rtt_ns.val ≤ c.base_rtt_ns.val) (rtt : U64) :
    ∃ r, nscc.update_base_rtt c s rtt = ok r ∧ stateOf r = NsccSpec.updateBaseRtt (configOf c) rtt.val (stateOf s) := by
  unfold nscc.update_base_rtt NsccSpec.updateBaseRtt
  by_cases less : rtt.val < s.base_rtt_ns.val
  · obtain ⟨w, e, v⟩ := max_window_refines k rtt (by omega)
    rw [ite_eq_left ((UScalar.lt_equiv _ _).mpr less), ite_eq_left (show rtt.val < (stateOf s).baseRttNs from less)]
    exact ⟨_, by simp only [e, bind_ok]; rfl, by simp only [stateOf, v]⟩
  · rw [ite_eq_right (fun h => less ((UScalar.lt_equiv _ _).mp h)),
      ite_eq_right (show ¬ rtt.val < (stateOf s).baseRttNs from less)]
    exact ⟨_, rfl, rfl⟩

theorem update_delay_refines (delay : U64) (average : s.avg_delay_q16.val ≤ 65536 * maxTimeNs) (short : delay.val ≤ maxTimeNs) :
    ∃ r, nscc.update_delay s delay = ok r ∧ stateOf r = NsccSpec.updateDelay delay.val (stateOf s) := by
  unfold maxTimeNs at average short
  have n79 : (79#u64).val = 79 := by simp
  have n80 : (80#u64).val = 80 := by simp
  obtain ⟨a, e1, v1⟩ := mul64 (x := 79#u64) (y := s.avg_delay_q16) (by rw [n79]; omega)
  obtain ⟨b, e2, v2⟩ := mul64 (x := nscc.Q16) (y := delay) (by rw [q16_val]; omega)
  rw [n79] at v1
  rw [q16_val] at v2
  obtain ⟨sum, e3, v3⟩ := add64 (x := a) (y := b) (by omega)
  obtain ⟨q, e4, v4⟩ := div64 sum (y := 80#u64) (by rw [n80]; omega)
  rw [n80, v3, v1, v2] at v4
  unfold nscc.update_delay
  exact ⟨_, by simp only [e1, e2, e3, e4, bind_ok]; rfl, by simp only [stateOf, NsccSpec.updateDelay, v4]; rfl⟩

/-- `delay > qa_threshold`; the largest word switches it off. -/
theorem very_late_iff (delay : U64) : (delay > c.qa_threshold_ns) ↔ (configOf c).veryLate delay.val = true := by
  have := u64_lt delay
  simp only [gt_iff_lt, UScalar.lt_equiv, NsccSpec.Config.veryLate, configOf]
  by_cases off : c.qa_threshold_ns.val = 18446744073709551615
  · simp only [off, ite_true, Bool.false_eq_true, iff_false]; omega
  · simp only [off, ite_false, decide_eq_true_eq]

/-! ## Quick adapt -/

theorem was_on_its_way_refines (marked : Bool) :
    ∃ b, nscc.was_on_its_way s marked = ok b ∧
      (b = true ↔ (stateOf s).bytesIgnored < (stateOf s).bytesToIgnore ∧ marked = true) := by
  unfold nscc.was_on_its_way
  cases marked with
  | true => exact ⟨_, by rw [ite_eq_left rfl], by simp only [decide_eq_true_eq, UScalar.lt_equiv, and_true]; exact Iff.rfl⟩
  | false => exact ⟨false, by simp, by simp⟩

theorem adapts_refines (delay : U64) (loss : Bool) :
    ∃ b, nscc.adapts c s loss delay = ok b ∧
      (b = true ↔ (stateOf s).qaEndNs ≠ 0 ∧ ((stateOf s).triggerQa || loss || (configOf c).veryLate delay.val) = true ∧
        (stateOf s).achievedBytes < (stateOf s).maxWnd / 8) := by
  have n0 : (0#u64).val = 0 := by simp
  have n8 : (8#u64).val = 8 := by simp
  obtain ⟨eighth, e, v⟩ := div64 s.max_wnd (y := 8#u64) (by rw [n8]; omega)
  rw [n8] at v
  have late : (configOf c).veryLate delay.val = decide (delay > c.qa_threshold_ns) := by
    rw [Bool.eq_iff_iff, decide_eq_true_eq]; exact (very_late_iff (c := c) delay).symm
  have few : (s.achieved_bytes < eighth) ↔ (stateOf s).achievedBytes < (stateOf s).maxWnd / 8 := by
    rw [UScalar.lt_equiv, v]; exact Iff.rfl
  have first : (stateOf s).qaEndNs ≠ 0 ↔ ¬ s.qa_end_ns = 0#u64 := by rw [UScalar.eq_equiv, n0]; exact Iff.rfl
  have trigger : s.trigger_qa = (stateOf s).triggerQa := rfl
  unfold nscc.adapts
  rw [← few, late, first, ← trigger]
  by_cases h1 : s.qa_end_ns = 0#u64 <;> cases h2 : s.trigger_qa <;> cases loss <;>
    by_cases h3 : delay > c.qa_threshold_ns <;> by_cases h4 : s.achieved_bytes.val < eighth.val <;>
    simp [h1, h3, h4, e]

theorem set_to_achieved_refines :
    ∃ r, nscc.set_to_achieved c s = ok r ∧ stateOf r = { stateOf s with
      cwnd := max (stateOf s).achievedBytes (configOf c).mtuBytes
      bytesToIgnore := (stateOf s).inflight.toNat
      bytesIgnored := 0
      triggerQa := false
      incBytes := 0
      receivedBytes := 0 } := by
  have i0 : (0#i64).val = 0 := by simp
  have n0 : (0#u64).val = 0 := by simp
  unfold nscc.set_to_achieved
  by_cases some : s.inflight > 0#i64
  · have pos : 0 < s.inflight.val := by have := (IScalar.lt_equiv _ _).mp some; rwa [i0] at this
    exact ⟨_, by simp only [some, ite_true, lift, bind_ok]; rfl,
      by simp only [stateOf, configOf, max64, n0, unsigned (Int.le_of_lt pos)]⟩
  · have neg : ¬ 0 < s.inflight.val := fun h => some ((IScalar.lt_equiv _ _).mpr (by rw [i0]; exact h))
    refine ⟨_, by simp only [some, ite_false, lift, bind_ok]; rfl, ?_⟩
    simp only [stateOf, configOf, max64, n0]
    rw [show s.inflight.val.toNat = 0 by omega]

theorem quick_adapt_refines (g : Good c bytes) (room : Room (configOf c) bytes budget fresh (stateOf s))
    (now delay : U64) (early : now.val ≤ maxTimeNs) (loss marked : Bool) :
    ∃ r, nscc.quick_adapt c s now loss marked delay = ok r ∧
      (r.1, stateOf r.2) = NsccSpec.quickAdapt (configOf c) now.val loss marked delay.val (stateOf s) := by
  have k := g.small
  have baseTop := k.baseTop
  have targetTop := k.targetTop
  have base : s.base_rtt_ns.val ≤ c.base_rtt_ns.val := room.base
  unfold maxTimeNs at early
  have n0 : (0#u64).val = 0 := by simp
  obtain ⟨t1, e2, v2⟩ := add64 (x := now) (y := s.base_rtt_ns) (by omega)
  obtain ⟨t2, e3, v3⟩ := add64 (x := t1) (y := c.target_ns) (by omega)
  obtain ⟨way, e4, v4⟩ := was_on_its_way_refines (s := s) marked
  obtain ⟨set, e5, v5⟩ := adapts_refines (c := c) (s := s) delay loss
  obtain ⟨sr, e6, v6⟩ := set_to_achieved_refines (c := c) (s := s)
  have ends : t2.val = now.val + (stateOf s).baseRttNs + (configOf c).targetNs := by rw [v3, v2]; rfl
  have order : (now < s.qa_end_ns) ↔ ¬ (stateOf s).qaEndNs ≤ now.val := by
    rw [UScalar.lt_equiv]; exact Nat.not_le.symm
  unfold nscc.quick_adapt NsccSpec.quickAdapt
  simp only [e4, bind_ok]
  by_cases h1 : way = true
  · rw [ite_eq_left h1, ite_eq_left (v4.mp h1)]
    exact ⟨_, rfl, by simp only [stateOf, n0]⟩
  · rw [ite_eq_right h1, ite_eq_right (fun h => h1 (v4.mpr h))]
    by_cases h2 : now < s.qa_end_ns
    · rw [ite_eq_left h2, ite_eq_right (order.mp h2)]
      exact ⟨_, rfl, rfl⟩
    · rw [ite_eq_right h2, ite_eq_left (Classical.not_not.mp fun h => h2 (order.mpr h))]
      simp only [e5, bind_ok]
      by_cases h3 : set = true
      · have baseSame : sr.base_rtt_ns = s.base_rtt_ns := by
          apply UScalar.eq_of_val_eq
          exact congrArg NsccSpec.State.baseRttNs v6
        rw [ite_eq_left (v5.mp h3)]
        have e2' : now + sr.base_rtt_ns = ok t1 := by rw [baseSame]; exact e2
        refine ⟨(true, { sr with achieved_bytes := 0#u64, qa_end_ns := t2 }), by simp only [h3, ite_true, e6, bind_ok, e2', e3], ?_⟩
        dsimp only
        have next : ∀ x : nscc.NsccState, stateOf { x with achieved_bytes := 0#u64, qa_end_ns := t2 } =
            { stateOf x with achievedBytes := 0, qaEndNs := t2.val } := fun x => by simp only [stateOf, n0]
        rw [next, v6, ends]
      · rw [ite_eq_right (fun h => h3 (v5.mpr h))]
        have off : set = false := by simpa using h3
        refine ⟨(false, { s with achieved_bytes := 0#u64, qa_end_ns := t2 }), by
          simp only [off, Bool.false_eq_true, ite_false, bind_ok, e2, e3], ?_⟩
        simp only [stateOf, configOf, n0, v3, v2]

/-! ## The reactions -/

theorem fast_increase_refines (g : Good c bytes) (room : Room (configOf c) bytes budget fresh (stateOf s)) (newly delay : U64)
    (all : newly.val = fresh) :
    ∃ r, nscc.fast_increase c s newly delay = ok r ∧
      stateOf r = NsccSpec.fastIncrease (configOf c) newly.val delay.val (stateOf s) := by
  have k := g.small
  have size := g.admitted.size
  have windowTop := k.window
  have n0 : (0#u64).val = 0 := by simp
  have n6 : (600000#u64).val = 600000 := by simp
  have cwnd : s.cwnd.val ≤ limit (configOf c) := room.cwnd
  have count : s.fi_count.val + fresh ≤ 256 * s.prev_rcvd_units.val := room.fiCount
  have units : 256 * s.prev_rcvd_units.val ≤ bytes := room.units
  have product : newly.val * c.bdp_bytes.val ≤ 9223372036854775807 := by
    have := g.admitted.bdp
    rw [g.bdp, Nat.mul_comm]
    exact Nat.le_trans (Nat.mul_le_mul_left _ (by omega)) this
  obtain ⟨n, e1, v1⟩ := add64 (x := s.fi_count) (y := newly) (by omega)
  obtain ⟨p, e2, v2⟩ := mul64 (x := newly) (y := c.bdp_bytes) (by omega)
  obtain ⟨q, e3, v3⟩ := div64 p (y := 600000#u64) (by rw [n6]; omega)
  rw [n6] at v3
  obtain ⟨w, e4, v4⟩ := add64 (x := s.cwnd) (y := q) (by omega)
  have near : (delay >= nscc.NEAR_ZERO_NS) ↔ ¬ delay.val < NsccSpec.nearZeroNs := by
    simp only [ge_iff_le, UScalar.le_equiv, near_zero_val, NsccSpec.nearZeroNs]; omega
  have more : (n > s.cwnd) ↔ (stateOf s).fiCount + newly.val > (stateOf s).cwnd := by
    simp only [gt_iff_lt, UScalar.lt_equiv, v1]; exact Iff.rfl
  have value : w.val = (stateOf s).cwnd + newly.val * (configOf c).bdp / 600000 := by rw [v4, v3, v2, g.bdp]; rfl
  unfold nscc.fast_increase NsccSpec.fastIncrease
  by_cases h1 : delay >= nscc.NEAR_ZERO_NS
  · rw [ite_eq_left h1, ite_eq_right (near.mp h1)]
    exact ⟨_, rfl, by simp only [stateOf, n0]⟩
  · rw [ite_eq_right h1, ite_eq_left (Classical.not_not.mp fun h => h1 (near.mpr h))]
    simp only [e1, e2, e3, e4, bind_ok, lift]
    have mode : s.increase_mode = (stateOf s).increaseMode := rfl
    by_cases h2 : n > s.cwnd
    · rw [ite_eq_left h2, ite_eq_left (Or.inl (more.mp h2))]
      refine ⟨_, rfl, ?_⟩
      rw [← value]
      simp only [stateOf, min64, v1]
    · rw [ite_eq_right h2]
      by_cases h3 : s.increase_mode = true
      · rw [ite_eq_left h3, ite_eq_left (Or.inr (mode ▸ h3))]
        refine ⟨_, rfl, ?_⟩
        rw [← value]
        simp only [stateOf, min64, v1, h3]
      · rw [ite_eq_right h3, ite_eq_right (by rintro (h | h); exacts [h2 (more.mpr h), h3 h])]
        refine ⟨_, rfl, ?_⟩
        have off : s.increase_mode = false := by simpa using h3
        simp only [stateOf, v1, off]

theorem proportional_increase_refines (g : Good c bytes) (room : Room (configOf c) bytes budget fresh (stateOf s))
    (newly delay : U64) (all : newly.val = fresh) (below : delay.val < c.target_ns.val) :
    ∃ r, nscc.proportional_increase c s newly delay = ok r ∧
      stateOf r = NsccSpec.proportionalIncrease (configOf c) newly.val delay.val (stateOf s) := by
  obtain ⟨f, e1, v1⟩ := fast_increase_refines g room newly delay all
  have fast := room_fastIncrease room delay.val
  rw [← all, ← v1] at fast
  obtain ⟨fast, inc⟩ := fast
  have received : f.received_bytes.val ≤ 256 * f.prev_rcvd_units.val := fast.received
  have units : 256 * f.prev_rcvd_units.val ≤ bytes := fast.units
  have top := g.admitted.most
  have whole : most (configOf c) * f.received_bytes.val ≤ 9223372036854775807 :=
    Nat.le_trans (Nat.mul_le_mul_left _ (by omega)) top
  have inc' : f.inc_bytes.val + most (configOf c) * newly.val ≤ most (configOf c) * f.received_bytes.val := inc
  have slopeTop : c.proportional_q16.val * c.target_ns.val ≤ 18446744073709551615 := by
    have := g.admitted.slope; rw [g.alpha]; exact this
  have q := proportional_le (configOf c) newly.val delay.val
  obtain ⟨left, e2, v2⟩ := sub64 (x := c.target_ns) (y := delay) (by omega)
  have slopeLe : c.proportional_q16.val * left.val ≤ c.proportional_q16.val * c.target_ns.val :=
    Nat.mul_le_mul_left _ (by omega)
  obtain ⟨sl, e3, v3⟩ := mul64 (x := c.proportional_q16) (y := left) (by omega)
  have newTop := u64_lt newly
  have slTop := u64_lt sl
  obtain ⟨p, e4, v4⟩ := mul128 (x := UScalar.cast .U128 sl) (y := UScalar.cast .U128 newly) (by
    rw [wide, wide]
    exact Nat.lt_of_le_of_lt (Nat.mul_le_mul (Nat.le_of_lt_succ slTop) (Nat.le_of_lt_succ newTop)) (by decide))
  obtain ⟨d, e5, v5⟩ := div128 p (y := UScalar.cast .U128 nscc.Q16) (by rw [wide, q16_val]; omega)
  rw [wide, wide] at v4
  rw [wide, q16_val] at v5
  have value : d.val = (configOf c).alphaQ16 * newly.val * ((configOf c).targetNs - delay.val) / NsccSpec.Q16 := by
    rw [v5, v4, v3, v2, g.alpha, Nat.mul_right_comm]; rfl
  obtain ⟨i, e6, v6⟩ := add64 (x := f.inc_bytes) (y := UScalar.cast .U64 d) (by rw [narrow (by omega)]; omega)
  rw [narrow (by omega)] at v6
  unfold nscc.proportional_increase NsccSpec.proportionalIncrease
  simp only [e1, e2, e3, e4, e5, e6, bind_ok, lift, ← v1]
  by_cases h : f.increase_mode = true
  · rw [ite_eq_left h, ite_eq_left (show (stateOf f).increaseMode = true from h)]
    exact ⟨_, rfl, rfl⟩
  · rw [ite_eq_right h, ite_eq_right (show ¬ (stateOf f).increaseMode = true from h)]
    exact ⟨_, rfl, by simp only [stateOf, v6, value]⟩

theorem fair_increase_refines (g : Good c bytes) (room : Room (configOf c) bytes budget fresh (stateOf s)) (newly : U64)
    (all : newly.val = fresh) :
    ∃ r, nscc.fair_increase c s newly = ok r ∧ stateOf r = NsccSpec.fairIncrease (configOf c) newly.val (stateOf s) := by
  have received : s.received_bytes.val ≤ 256 * s.prev_rcvd_units.val := room.received
  have units : 256 * s.prev_rcvd_units.val ≤ bytes := room.units
  have whole : most (configOf c) * s.received_bytes.val ≤ 9223372036854775807 :=
    Nat.le_trans (Nat.mul_le_mul_left _ (by omega)) g.admitted.most
  have inc : s.inc_bytes.val + most (configOf c) * fresh ≤ most (configOf c) * s.received_bytes.val := room.inc
  have fair := fair_le (configOf c) newly.val
  rw [all] at fair
  obtain ⟨p, e1, v1⟩ := mul64 (x := c.fair_increase) (y := newly) (by rw [g.fi, all]; omega)
  rw [g.fi] at v1
  obtain ⟨i, e2, v2⟩ := add64 (x := s.inc_bytes) (y := p) (by rw [v1, all]; omega)
  unfold nscc.fair_increase NsccSpec.fairIncrease
  exact ⟨_, by simp only [e1, e2, bind_ok]; rfl, by simp only [stateOf, v2, v1]⟩

theorem decreased_far (cwnd avg target : Nat) (far : 8 * target ≤ 3 * avg) :
    NsccSpec.decreased cwnd avg target = cwnd / 2 := by
  unfold NsccSpec.decreased
  refine Nat.max_eq_right ?_
  rcases Nat.eq_zero_or_pos avg with zero | pos
  · subst zero; simp
  · have h1 : cwnd * (2 * (avg + 4 * target)) ≤ cwnd * (5 * avg) := Nat.mul_le_mul_left _ (by omega)
    have h2 : cwnd * (2 * (avg + 4 * target)) = cwnd * (avg + 4 * target) * 2 := by ring
    refine (Nat.le_div_iff_mul_le (by decide)).mpr (Nat.le_of_mul_le_mul_right ?_ (show 0 < 5 * avg by omega))
    have h3 := Nat.div_mul_le_self (cwnd * (avg + 4 * target)) (5 * avg)
    have h4 : cwnd * (avg + 4 * target) / (5 * avg) * 2 * (5 * avg) = cwnd * (avg + 4 * target) / (5 * avg) * (5 * avg) * 2 := by ring
    omega

theorem decreased_near (cwnd avg target : Nat) (pos : 0 < avg) (near : 3 * avg < 8 * target) :
    NsccSpec.decreased cwnd avg target = cwnd * (avg + 4 * target) / (5 * avg) := by
  unfold NsccSpec.decreased
  refine Nat.max_eq_left ((Nat.le_div_iff_mul_le (by omega)).mpr ?_)
  have h1 : cwnd * (5 * avg) ≤ cwnd * (2 * (avg + 4 * target)) := Nat.mul_le_mul_left _ (by omega)
  have h2 : cwnd * (2 * (avg + 4 * target)) = 2 * (cwnd * (avg + 4 * target)) := by ring
  have h3 : cwnd / 2 * 2 * (5 * avg) ≤ cwnd * (5 * avg) := Nat.mul_le_mul_right _ (Nat.div_mul_le_self _ _)
  have h4 : cwnd / 2 * 2 * (5 * avg) = 2 * (cwnd / 2 * (5 * avg)) := by ring
  omega

theorem decreased_refines (cwnd avg target : U64) (pos : 0 < avg.val) (average : avg.val ≤ maxTimeNs)
    (targetTop : target.val ≤ 4294967295) (room : 7 * cwnd.val * target.val ≤ 18446744073709551615) :
    ∃ r, nscc.decreased cwnd avg target = ok r ∧ r.val = NsccSpec.decreased cwnd.val avg.val target.val := by
  unfold maxTimeNs at average
  have n2 : (2#u64).val = 2 := by simp
  have n3 : (3#u64).val = 3 := by simp
  have n4 : (4#u64).val = 4 := by simp
  have n5 : (5#u64).val = 5 := by simp
  have n8 : (8#u64).val = 8 := by simp
  obtain ⟨a, e1, v1⟩ := mul64 (x := 3#u64) (y := avg) (by rw [n3]; omega)
  obtain ⟨b, e2, v2⟩ := mul64 (x := 8#u64) (y := target) (by rw [n8]; omega)
  rw [n3] at v1
  rw [n8] at v2
  unfold nscc.decreased
  simp only [e1, e2, bind_ok]
  by_cases far : a >= b
  · obtain ⟨h, e3, v3⟩ := div64 cwnd (y := 2#u64) (by rw [n2]; omega)
    have := (UScalar.le_equiv _ _).mp far
    exact ⟨h, by rw [ite_eq_left far, e3], by rw [v3, n2, decreased_far _ _ _ (by omega)]⟩
  · have near : 3 * avg.val < 8 * target.val := by
      have := lt_of_not_ge far
      omega
    obtain ⟨t, e4, v4⟩ := mul64 (x := 4#u64) (y := target) (by rw [n4]; omega)
    rw [n4] at v4
    obtain ⟨u, e5, v5⟩ := add64 (x := avg) (y := t) (by omega)
    have fits : cwnd.val * u.val ≤ 7 * cwnd.val * target.val := by
      rw [show 7 * cwnd.val * target.val = cwnd.val * (7 * target.val) by ring]
      exact Nat.mul_le_mul_left _ (by omega)
    obtain ⟨p, e6, v6⟩ := mul64 (x := cwnd) (y := u) (by omega)
    obtain ⟨f, e7, v7⟩ := mul64 (x := 5#u64) (y := avg) (by rw [n5]; omega)
    rw [n5] at v7
    obtain ⟨q, e8, v8⟩ := div64 p (y := f) (by omega)
    refine ⟨q, by rw [ite_eq_right far]; simp only [e4, e5, e6, e7, e8, bind_ok], ?_⟩
    rw [v8, v6, v5, v4, v7, decreased_near _ _ _ pos near]

theorem multiplicative_decrease_refines (g : Good c bytes) (room : Room (configOf c) bytes budget fresh (stateOf s)) (now : U64) :
    ∃ r, nscc.multiplicative_decrease c s now = ok r ∧
      stateOf r = NsccSpec.multiplicativeDecrease (configOf c) now.val (stateOf s) := by
  have k := g.small
  have targetPos := k.target
  have average : s.avg_delay_q16.val ≤ 65536 * maxTimeNs := room.average
  have cwnd : s.cwnd.val ≤ limit (configOf c) := room.cwnd
  have n0 : (0#u64).val = 0 := by simp
  obtain ⟨a, e1, v1⟩ := div64 s.avg_delay_q16 (y := nscc.Q16) (by rw [q16_val]; omega)
  rw [q16_val] at v1
  have avg : a.val = NsccSpec.avgDelayNs (stateOf s) := v1
  have aTop : a.val ≤ maxTimeNs := by unfold maxTimeNs at average ⊢; omega
  have fits : 7 * s.cwnd.val * c.target_ns.val ≤ 18446744073709551615 :=
    Nat.le_trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ cwnd)) g.admitted.window
  have h1 : (a > c.target_ns) ↔ NsccSpec.avgDelayNs (stateOf s) > (configOf c).targetNs := by
    simp only [gt_iff_lt, UScalar.lt_equiv, avg]; exact Iff.rfl
  have h2 : (core.num.U64.saturating_sub now s.last_dec_ns > s.base_rtt_ns) ↔
      now.val - (stateOf s).lastDecNs > (stateOf s).baseRttNs := by
    simp only [gt_iff_lt, UScalar.lt_equiv, sat64]; exact Iff.rfl
  have kept : stateOf { s with fi_count := 0#u64, increase_mode := false } =
      { stateOf s with increaseMode := false, fiCount := 0 } := by simp only [stateOf, n0]
  unfold nscc.multiplicative_decrease NsccSpec.multiplicativeDecrease
  dsimp only
  rw [show NsccSpec.avgDelayNs { stateOf s with increaseMode := false, fiCount := 0 } = NsccSpec.avgDelayNs (stateOf s) from rfl]
  simp only [e1, bind_ok, lift]
  by_cases c1 : a > c.target_ns
  · by_cases c2 : core.num.U64.saturating_sub now s.last_dec_ns > s.base_rtt_ns
    · have above := (UScalar.lt_equiv _ _).mp c1
      obtain ⟨d, e2, v2⟩ := decreased_refines s.cwnd a c.target_ns (by omega) aTop k.targetTop fits
      rw [ite_eq_left c1, ite_eq_left c2, ite_eq_left ⟨h1.mp c1, h2.mp c2⟩]
      refine ⟨_, by simp only [e2, bind_ok]; rfl, ?_⟩
      simp only [stateOf, n0, max64, v2]
      rw [avg]
      rfl
    · rw [ite_eq_left c1, ite_eq_right c2, ite_eq_right (fun h => c2 (h2.mpr h.2))]
      exact ⟨_, rfl, kept⟩
  · rw [ite_eq_right c1, ite_eq_right (fun h => c1 (h1.mpr h.1))]
    exact ⟨_, rfl, kept⟩

theorem react_refines (g : Good c bytes) (room : Room (configOf c) bytes budget fresh (stateOf s)) (now newly delay : U64)
    (all : newly.val = fresh) (marked : Bool) :
    ∃ r, nscc.react c s now newly marked delay = ok r ∧
      stateOf r = react (configOf c) now.val newly.val delay.val marked (stateOf s) := by
  have high : (delay >= c.target_ns) ↔ (configOf c).targetNs ≤ delay.val := by
    simp only [ge_iff_le, UScalar.le_equiv]; exact Iff.rfl
  unfold nscc.react react
  by_cases h : delay >= c.target_ns
  · rw [ite_eq_left h, decide_eq_true (high.mp h)]
    cases marked with
    | true => exact multiplicative_decrease_refines g room now
    | false => exact fair_increase_refines g room newly all
  · rw [ite_eq_right h, decide_eq_false (fun x => h (high.mpr x))]
    cases marked with
    | true => exact ⟨s, rfl, rfl⟩
    | false =>
      exact proportional_increase_refines g room newly delay all
        (Nat.lt_of_not_le fun x => h (high.mpr x))

/-! ## The increase is applied -/

theorem fulfill_refines (g : Good c bytes) (room : Room (configOf c) bytes budget fresh (stateOf s)) (now : U64) (late : Bool)
    (is : late = decide ((configOf c).adjustPeriodNs ≤ now.val - (stateOf s).lastAdjustNs)) :
    ∃ r, nscc.fulfill c s now late = ok r ∧ stateOf r = NsccSpec.fulfill (configOf c) now.val (stateOf s) := by
  have k := g.small
  have windowTop := k.window
  have mtu := k.mtu
  have etaTop := k.eta
  have cwnd : s.cwnd.val ≤ limit (configOf c) := room.cwnd
  have pos : c.mtu_bytes.val ≤ s.cwnd.val := room.roomy.1
  have received : s.received_bytes.val ≤ 256 * s.prev_rcvd_units.val := room.received
  have units : 256 * s.prev_rcvd_units.val ≤ bytes := room.units
  have whole : most (configOf c) * s.received_bytes.val ≤ 9223372036854775807 :=
    Nat.le_trans (Nat.mul_le_mul_left _ (by omega)) g.admitted.most
  have inc : s.inc_bytes.val + most (configOf c) * fresh ≤ most (configOf c) * s.received_bytes.val := room.inc
  have n0 : (0#u64).val = 0 := by simp
  obtain ⟨q, e1, v1⟩ := div64 s.inc_bytes (y := s.cwnd) (by omega)
  have qTop : q.val ≤ s.inc_bytes.val := by rw [v1]; exact Nat.div_le_self _ _
  obtain ⟨w, e2, v2⟩ := add64 (x := s.cwnd) (y := q) (by omega)
  obtain ⟨w', e3, v3⟩ := add64 (x := w) (y := c.eta_bytes) (by omega)
  have value : w.val = (stateOf s).cwnd + (stateOf s).incBytes / (stateOf s).cwnd := by rw [v2, v1]; rfl
  unfold nscc.fulfill NsccSpec.fulfill
  dsimp only
  rw [← is, ← value]
  cases late with
  | true =>
    refine ⟨_, by simp only [e1, e2, e3, bind_ok, lift, ite_true]; rfl, ?_⟩
    simp only [stateOf, n0, min64, v3, g.eta, ite_true]
  | false =>
    refine ⟨_, by simp only [e1, e2, bind_ok, lift, Bool.false_eq_true, ite_false]; rfl, ?_⟩
    simp only [stateOf, n0, min64, Bool.false_eq_true, ite_false]

theorem fulfill_due_refines (g : Good c bytes) (room : Room (configOf c) bytes budget fresh (stateOf s)) (now : U64) :
    ∃ r, nscc.fulfill_due c s now = ok r ∧ stateOf r = fulfillDue (configOf c) now.val (stateOf s) := by
  have k := g.small
  have mtuTop := k.mtuTop
  have n8 : (8#u64).val = 8 := by simp
  obtain ⟨e, e1, v1⟩ := mul64 (x := 8#u64) (y := c.mtu_bytes) (by rw [n8]; omega)
  rw [n8] at v1
  have late : (core.num.U64.saturating_sub now s.last_adjust_ns >= c.base_rtt_ns) ↔
      (configOf c).adjustPeriodNs ≤ now.val - (stateOf s).lastAdjustNs := by
    simp only [ge_iff_le, UScalar.le_equiv, sat64]; exact Iff.rfl
  have many : (s.received_bytes > e) ↔ (configOf c).adjustBytes < (stateOf s).receivedBytes := by
    simp only [gt_iff_lt, UScalar.lt_equiv, v1]; exact Iff.rfl
  unfold nscc.fulfill_due fulfillDue
  simp only [lift, bind_ok, e1]
  by_cases h1 : core.num.U64.saturating_sub now s.last_adjust_ns >= c.base_rtt_ns
  · obtain ⟨r, run, eq⟩ := fulfill_refines g room now true (decide_eq_true (late.mp h1)).symm
    rw [ite_eq_left (Or.inl (late.mp h1))]
    exact ⟨r, by simp [h1, run], eq⟩
  · by_cases h2 : s.received_bytes > e
    · obtain ⟨r, run, eq⟩ := fulfill_refines g room now false (decide_eq_false (fun h => h1 (late.mpr h))).symm
      rw [ite_eq_left (Or.inr (many.mp h2))]
      exact ⟨r, by simp [h1, h2, run], eq⟩
    · rw [ite_eq_right (show ¬ ((configOf c).adjustPeriodNs ≤ now.val - (stateOf s).lastAdjustNs ∨
        (configOf c).adjustBytes < (stateOf s).receivedBytes) from
        fun h => h.elim (fun h => h1 (late.mpr h)) (fun h => h2 (many.mpr h)))]
      exact ⟨s, by simp [h1, h2], rfl⟩

/-! ## The steps -/

/-- **`on_ack` is `onAck`.** `sample` is the round trip of the specification, and `known` says that the receiver has not counted
more than the flow has. -/
theorem on_ack_refines (g : Good c bytes) (room : Room (configOf c) bytes budget 0 (stateOf s)) (now units : U64) (marked : Bool)
    (trip : Option U64) (a : NsccSpec.Ack) (few : budget + NsccSpec.newlyRcvd units.val s.prev_rcvd_units.val < mostEvents)
    (early : now.val ≤ maxTimeNs) (known : 256 * units.val ≤ bytes) (short : ∀ t ∈ trip, t.val ≤ maxTimeNs) (count : a.rcvdUnits = units.val)
    (mark : a.marked = marked)
    (sample : (a.record.bind fun r => NsccSpec.calculateRtt r now.val a.serviceNs a.retx) = trip.map (·.val)) :
    ∃ r, nscc.on_ack c s now units marked trip = ok r ∧ stateOf r = NsccSpec.onAck (configOf c) now.val a (stateOf s) ∧
      Room (configOf c) bytes (budget + NsccSpec.newlyRcvd units.val s.prev_rcvd_units.val) 0 (stateOf r) := by
  have size := g.admitted.size
  unfold mostEvents at few
  obtain ⟨n, e1, v1⟩ := newly_received_refines units s.prev_rcvd_units (by omega)
  have first := room_counted room (units := units.val) known
  have nLe : NsccSpec.newlyRcvd units.val (stateOf s).prevRcvdUnits ≤ bytes := by unfold NsccSpec.newlyRcvd; omega
  rw [show (stateOf s).prevRcvdUnits = s.prev_rcvd_units.val from rfl, ← v1] at first nLe
  rw [← v1] at few ⊢
  have low : -(budget : Int) ≤ s.inflight.val := room.low
  have high : s.inflight.val ≤ budget := room.high
  have ignored : s.bytes_ignored.val ≤ budget := room.ignored
  have received : s.received_bytes.val ≤ 256 * s.prev_rcvd_units.val := room.received
  have achieved : s.achieved_bytes.val ≤ 256 * s.prev_rcvd_units.val := room.achieved
  have all : 256 * s.prev_rcvd_units.val ≤ bytes := room.units
  have vi := signed (x := n) (by omega)
  obtain ⟨i2, e2, v2⟩ := subI (x := s.inflight) (y := UScalar.hcast .I64 n) (by rw [vi]; omega) (by rw [vi]; omega)
  rw [vi] at v2
  obtain ⟨i3, e3, v3⟩ := add64 (x := s.bytes_ignored) (y := n) (by omega)
  obtain ⟨i4, e4, v4⟩ := add64 (x := s.received_bytes) (y := n) (by omega)
  obtain ⟨i5, e5, v5⟩ := add64 (x := s.achieved_bytes) (y := n) (by omega)
  rw [onAck_eq, sample, count, mark]
  unfold nscc.on_ack
  simp only [e1, e2, e3, e4, e5, bind_ok, lift]
  generalize seen : ({ s with
      inflight := i2, achieved_bytes := i5, received_bytes := i4, bytes_ignored := i3,
      prev_rcvd_units := core.cmp.impls.OrdU64.max s.prev_rcvd_units units } : nscc.NsccState) = t
  have now_ : stateOf t = counted units.val (stateOf s) := by
    rw [← seen]
    simp only [stateOf, counted, max64, v2, v3, v4, v5, v1]
  rw [← now_] at first ⊢
  cases trip with
  | none => exact ⟨t, rfl, rfl, first.settled⟩
  | some rtt =>
    have rttTop := short rtt rfl
    have k := g.small
    dsimp only [Option.map]
    obtain ⟨t1, r1, q1⟩ := update_base_rtt_refines (s := t) k first.base rtt
    have room1 := room_updateBaseRtt first rtt.val
    rw [← q1] at room1
    have baseLe : t1.base_rtt_ns.val ≤ rtt.val := by
      have : (stateOf t1).baseRttNs ≤ rtt.val := by
        rw [q1]; unfold NsccSpec.updateBaseRtt; split <;> (try simp only) <;> omega
      exact this
    obtain ⟨d, r2, q2⟩ := sub64 (x := rtt) (y := t1.base_rtt_ns) baseLe
    obtain ⟨t2, r3, q3⟩ := update_delay_refines (s := t1) d room1.average (by omega)
    have room2 := room_updateDelay room1 (delay := d.val) (by omega)
    rw [← q3] at room2
    obtain ⟨⟨done, t3⟩, r4, q4⟩ := quick_adapt_refines g room2 now d early false marked
    have room3 := room_quickAdapt room2 now.val false marked d.val
    rw [← q4] at room3
    unfold answer
    dsimp only
    rw [show NsccSpec.newlyRcvd units.val (stateOf s).prevRcvdUnits = n.val from v1.symm, show rtt.val - (NsccSpec.updateBaseRtt (configOf c) rtt.val (stateOf t)).baseRttNs = d.val by rw [q2, ← q1]; rfl,
      ← q1, ← q3, ← q4]
    simp only [r1, r2, r3, r4, bind_ok]
    cases done with
    | true => exact ⟨t3, by simp, by simp, by simpa using room3⟩
    | false =>
      simp only [Bool.false_eq_true, ite_false] at room3 ⊢
      obtain ⟨t4, r5, q5⟩ := react_refines g room3 now n d rfl marked
      have room4 := room_react room3 now.val d.val marked
      rw [← q5] at room4 ⊢
      obtain ⟨t5, r6, q6⟩ := fulfill_due_refines g room4 now
      have room5 := room_fulfillDue room4 now.val
      rw [← q6] at room5 ⊢
      exact ⟨t5, by simp [r5, r6], rfl, room5⟩

theorem less_refines (cwnd size : U64) :
    ∃ r, nscc.less c cwnd size = ok r ∧ r.val = NsccSpec.lessOne (configOf c) size.val cwnd.val :=
  ⟨_, by unfold nscc.less; simp only [lift, bind_ok]; rfl, by rw [max64, sat64]; rfl⟩

/-- **`on_nack` is `onNack`.** -/
theorem on_nack_refines (g : Good c bytes) (room : Room (configOf c) bytes budget 0 (stateOf s)) (now size : U64)
    (trip : Option U64) (n : NsccSpec.Nack) (few : budget + size.val < mostEvents) (early : now.val ≤ maxTimeNs)
    (is : n.bytes = size.val) (sample : NsccSpec.calculateRtt n.record now.val 0 n.retx = trip.map (·.val)) :
    ∃ r, nscc.on_nack c s now size trip = ok r ∧ stateOf r = NsccSpec.onNack (configOf c) now.val n (stateOf s) ∧
      Room (configOf c) bytes (budget + size.val) 0 (stateOf r) := by
  have valid := g.admitted.valid
  have k := g.small
  have baseTop := k.baseTop
  have after := room_onNack valid room now.val n
  rw [is] at after
  unfold mostEvents at few
  have low : -(budget : Int) ≤ s.inflight.val := room.low
  have high : s.inflight.val ≤ budget := room.high
  have ignored : s.bytes_ignored.val ≤ budget := room.ignored
  have vi := signed (x := size) (by omega)
  obtain ⟨i1, e1, v1⟩ := subI (x := s.inflight) (y := UScalar.hcast .I64 size) (by rw [vi]; omega) (by rw [vi]; omega)
  rw [vi] at v1
  have start : stateOf { s with inflight := i1 } = { stateOf s with inflight := (stateOf s).inflight - size.val } := by
    simp only [stateOf, v1]
  -- The round trip can lower the base.
  have based : ∃ t, (match trip with
        | none => ok { s with inflight := i1 }
        | some rtt => nscc.update_base_rtt c { s with inflight := i1 } rtt) = ok t ∧
      stateOf t = (trip.map (·.val)).elim { stateOf s with inflight := (stateOf s).inflight - size.val }
        (fun r => NsccSpec.updateBaseRtt (configOf c) r { stateOf s with inflight := (stateOf s).inflight - size.val }) := by
    cases trip with
    | none => exact ⟨_, rfl, start⟩
    | some rtt =>
      obtain ⟨t, run, eq⟩ := update_base_rtt_refines (s := { s with inflight := i1 }) k room.base rtt
      exact ⟨t, run, by rw [eq, start]; rfl⟩
  obtain ⟨t, e2, v2⟩ := based
  have average : t.avg_delay_q16 = s.avg_delay_q16 ∧ t.bytes_ignored = s.bytes_ignored := by
    constructor <;> apply UScalar.eq_of_val_eq
    · have := congrArg NsccSpec.State.avgDelayQ16 v2
      cases trip with
      | none => exact this
      | some rtt =>
        simp only [Option.map, Option.elim, NsccSpec.updateBaseRtt] at this
        split at this <;> exact this
    · have := congrArg NsccSpec.State.bytesIgnored v2
      cases trip with
      | none => exact this
      | some rtt =>
        simp only [Option.map, Option.elim, NsccSpec.updateBaseRtt] at this
        split at this <;> exact this
  obtain ⟨u, e3, v3⟩ := update_delay_refines (s := t) c.base_rtt_ns (by rw [average.1]; exact room.average)
    (by unfold maxTimeNs; omega)
  have same : u.bytes_ignored.val = s.bytes_ignored.val := by
    have := congrArg NsccSpec.State.bytesIgnored v3
    rw [← average.2]; exact this
  obtain ⟨i2, e4, v4⟩ := add64 (x := u.bytes_ignored) (y := size) (by omega)
  have ready : stateOf { u with bytes_ignored := i2, trigger_qa := true } =
      nacked (configOf c) size.val (trip.map (·.val)) (stateOf s) := by
    unfold nacked
    dsimp only
    rw [← v2, show (configOf c).baseRttNs = c.base_rtt_ns.val from rfl, ← v3]
    simp only [stateOf, v4]
  have room1 := room_nacked valid room size.val (trip.map (·.val))
  rw [← ready] at room1
  obtain ⟨⟨done, w⟩, e5, v5⟩ := quick_adapt_refines g room1 now 0#u64 early true true
  rw [show (0#u64).val = 0 by simp, ready] at v5
  obtain ⟨l, e6, v6⟩ := less_refines (c := c) w.cwnd size
  have eq := onNack_eq (configOf c) now.val n (stateOf s)
  rw [is, sample] at eq
  dsimp only at eq
  rw [← v5] at eq
  have run : nscc.on_nack c s now size trip = if done = true then ok w else ok { w with cwnd := l } := by
    unfold nscc.on_nack
    cases trip with
    | none =>
      obtain rfl := CardProof.same e2
      simp only [lift, bind_ok, e1, e3, e4, e5]
      cases done <;> simp [e6]
    | some rtt =>
      dsimp only at e2
      simp only [lift, bind_ok, e1, e2, e3, e4, e5]
      cases done <;> simp [e6]
  rw [run]
  cases done with
  | true =>
    simp only [ite_true] at eq ⊢
    rw [eq] at after ⊢
    exact ⟨w, rfl, rfl, after⟩
  | false =>
    simp only [Bool.false_eq_true, ite_false] at eq ⊢
    have last : stateOf { w with cwnd := l } = NsccSpec.onNack (configOf c) now.val n (stateOf s) := by
      rw [eq]; simp only [stateOf, v6]
    exact ⟨_, rfl, last, last ▸ after⟩

/-- **`on_inferred_loss` is `onInferredLoss`**, for the bytes of all lost packets at once. -/
theorem on_inferred_loss_refines (room : Room (configOf c) bytes budget 0 (stateOf s)) (size : U64)
    (few : budget + size.val < mostEvents) :
    ∃ r, nscc.on_inferred_loss c s size = ok r ∧ stateOf r = NsccSpec.onInferredLoss (configOf c) size.val (stateOf s) ∧
      Room (configOf c) bytes (budget + size.val) 0 (stateOf r) := by
  unfold mostEvents at few
  have low : -(budget : Int) ≤ s.inflight.val := room.low
  have high : s.inflight.val ≤ budget := room.high
  have ignored : s.bytes_ignored.val ≤ budget := room.ignored
  have vi := signed (x := size) (by omega)
  obtain ⟨l, e1, v1⟩ := less_refines (c := c) s.cwnd size
  obtain ⟨i, e2, v2⟩ := add64 (x := s.bytes_ignored) (y := size) (by omega)
  obtain ⟨j, e3, v3⟩ := subI (x := s.inflight) (y := UScalar.hcast .I64 size) (by rw [vi]; omega) (by rw [vi]; omega)
  rw [vi] at v3
  have eq : stateOf { s with cwnd := l, inflight := j, bytes_ignored := i } =
      NsccSpec.onInferredLoss (configOf c) size.val (stateOf s) := by
    simp only [stateOf, NsccSpec.onInferredLoss, v1, v2, v3]
  unfold nscc.on_inferred_loss
  exact ⟨_, by simp only [e1, e2, e3, bind_ok, lift], eq, eq ▸ room_lost room size.val⟩

/-- **`on_send` is `onSend`.** -/
theorem on_send_refines (room : Room (configOf c) bytes budget 0 (stateOf s)) (size : U64) (few : budget + size.val < mostEvents) :
    ∃ r, nscc.on_send s size = ok r ∧ stateOf r = NsccSpec.onSend size.val (stateOf s) ∧
      Room (configOf c) bytes (budget + size.val) 0 (stateOf r) := by
  unfold mostEvents at few
  have low : -(budget : Int) ≤ s.inflight.val := room.low
  have high : s.inflight.val ≤ budget := room.high
  have vi := signed (x := size) (by omega)
  obtain ⟨j, e, v⟩ := addI (x := s.inflight) (y := UScalar.hcast .I64 size) (by rw [vi]; omega) (by rw [vi]; omega)
  rw [vi] at v
  have eq : stateOf { s with inflight := j } = NsccSpec.onSend size.val (stateOf s) := by
    simp only [stateOf, NsccSpec.onSend, v]
  unfold nscc.on_send
  exact ⟨_, by simp only [e, bind_ok, lift], eq, eq ▸ room_onSend room size.val⟩

/-- **`on_unmark` is `onUnmark`.** -/
theorem on_unmark_refines (room : Room (configOf c) bytes budget 0 (stateOf s)) (size : U64)
    (few : budget + size.val < mostEvents) :
    ∃ r, nscc.on_unmark s size = ok r ∧ stateOf r = NsccSpec.onUnmark size.val (stateOf s) ∧
      Room (configOf c) bytes (budget + size.val) 0 (stateOf r) := on_send_refines room size few

/-- **`can_send` is `canSend`.** -/
theorem can_send_refines (g : Good c bytes) (room : Room (configOf c) bytes budget fresh (stateOf s)) (few : budget < mostEvents) :
    nscc.can_send c s = ok (NsccSpec.canSend (configOf c) (stateOf s)) := by
  have k := g.small
  have mtuTop := k.mtuTop
  have windowTop := k.window
  unfold mostEvents at few
  have low : -(budget : Int) ≤ s.inflight.val := room.low
  have high : s.inflight.val ≤ budget := room.high
  have cwnd : s.cwnd.val ≤ limit (configOf c) := room.cwnd
  have vm := signed (x := c.mtu_bytes) (by omega)
  have vw := signed (x := s.cwnd) (by omega)
  obtain ⟨j, e, v⟩ := addI (x := s.inflight) (y := UScalar.hcast .I64 c.mtu_bytes) (by rw [vm]; omega) (by rw [vm]; omega)
  rw [vm] at v
  unfold nscc.can_send NsccSpec.canSend
  simp only [lift, bind_ok, e, IScalar.le_equiv, v, vw]
  rfl

end NsccProof
