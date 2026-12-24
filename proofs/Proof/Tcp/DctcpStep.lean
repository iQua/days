import Proof.Tcp.Dctcp
import Proof.Tcp.Reno

/-! RFC 8257. The Q1 marking step, the immediate ACK specialization of
Figure 1, the observation invariant and the shipped fixed-point sender. -/

namespace TcpProof

open Aeneas Aeneas.Std Result Protocols RustTime TcpSpec

set_option maxHeartbeats 600000

theorem dctcp_threshold (capacity k depth : ℕ) :
    (Dctcp.stepPort capacity k).probability depth = if depth < k then 0 else 1 := by
  by_cases h : depth < k
  · simp [Dctcp.stepPort, QueueSpec.Ramp.probability, h]
  · simp [Dctcp.stepPort, QueueSpec.Ramp.probability, h, le_of_not_gt h]

theorem dctcp_immediate (previous ce : Bool) :
    Dctcp.receiver previous ce true = (ce, some ce) := by
  cases previous <;> cases ce <;> rfl

theorem dctcp_initial_window : Dctcp.Window.initial.Valid 0 0 :=
  ⟨le_rfl, le_rfl, le_rfl, le_rfl, le_rfl⟩

theorem dctcp_nxt {una ack nxt : ℕ} (advance : una < ack) (sent : ack ≤ nxt)
    (bound : nxt ≤ word) : sat (ack + (nxt - una - (ack - una))) = nxt := by
  unfold sat
  omega

/-- Even the crossing ACK contributes in full. Neither counter saturates,
and the numerator represents a fraction of the observed bytes. -/
theorem dctcp_counted {w : Dctcp.Window} {una ack nxt : ℕ}
    (h : w.Valid una nxt) (advance : una < ack) (sent : ack ≤ nxt)
    (bound : nxt ≤ word) (ece : Bool) :
    let n := ack - una
    let m := if ece then n else 0
    sat (w.acked + n) = w.acked + n ∧ sat (w.marked + m) = w.marked + m ∧
      0 < w.acked + n ∧ w.marked + m ≤ w.acked + n ∧ w.acked + n ≤ ack := by
  unfold Dctcp.Window.Valid at h
  cases ece <;> simp only [sat, ↓reduceIte, Bool.false_eq_true] <;> omega

/-- No clamp or zero-denominator repair is used on a valid observation. -/
theorem dctcp_fraction {marked total : ℕ} (portion : marked ≤ total) (pos : 0 < total) :
    sat (Dctcp.scale * marked / max 1 total) = Dctcp.scale * marked / total ∧
    Dctcp.scale * marked / total ≤ Dctcp.scale := by
  have upper : Dctcp.scale * marked / total ≤ Dctcp.scale :=
    Nat.div_le_of_le_mul (by rw [Nat.mul_comm total]; exact Nat.mul_le_mul_left _ portion)
  rw [max_eq_right pos]
  exact ⟨min_eq_left (le_trans upper (by decide)), upper⟩

theorem dctcp_progress_window (s : Dctcp.State) (n ack nxt : ℕ) (ece : Bool) :
    (Dctcp.progress s n ack nxt ece).window = (Dctcp.observe s.window n ack nxt ece).1 := by
  simp only [Dctcp.progress]
  split_ifs <;> rfl

theorem dctcp_reduced_le (cwnd smss alpha : ℕ) : Dctcp.reduced cwnd smss alpha ≤ max smss cwnd :=
  max_le_max le_rfl (Nat.div_le_of_le_mul (by
    rw [Nat.mul_comm (2 * Dctcp.scale)]; exact Nat.mul_le_mul_left _ (Nat.sub_le _ _)))

/-- **An ACK with ECE never grows the window outside loss recovery** (RFC 3168 §6.1.2). Only a window below one segment
rises, to one segment, when the observation ends with a cut. -/
theorem dctcp_ece_window (s : Dctcp.State) (n ack nxt : ℕ) (none : s.reno.recover = 0)
    (calm : s.reno.phase ≠ .recovery) :
    (Dctcp.progress s n ack nxt true).reno.cwnd ≤ max s.reno.smss s.reno.cwnd := by
  simp only [Dctcp.progress, none, calm, ne_eq, not_false_eq_true, and_self, and_true, ↓reduceIte]
  split_ifs
  · exact dctcp_reduced_le ..
  · exact le_max_right ..

theorem dctcp_alpha {w : Dctcp.Window} (h : w.alpha ≤ Dctcp.scale)
    (n ack nxt : ℕ) (ece : Bool) :
    (Dctcp.observe w n ack nxt ece).1.alpha ≤ Dctcp.scale := by
  simp only [Dctcp.observe]
  split
  · exact min_le_left _ _
  · exact h

theorem dctcp_progress_valid {s : Dctcp.State} {una ack nxt : ℕ}
    (h : s.window.Valid una nxt) (advance : una < ack) (sent : ack ≤ nxt)
    (bound : nxt ≤ word) (ece : Bool) :
    (Dctcp.progress s (ack - una) ack nxt ece).window.Valid ack nxt := by
  obtain ⟨a, m, _, le, hi⟩ := dctcp_counted h advance sent bound ece
  rw [dctcp_progress_window]
  simp only [Dctcp.observe, a, m]
  split
  · exact ⟨min_le_left _ _, le_rfl, Nat.zero_le _, sent, le_rfl⟩
  · rename_i early
    exact ⟨h.1, le, hi, le_of_not_gt early, h.2.2.2.2⟩

def windowOf (w : tcp.DctcpWindow) : Dctcp.Window :=
  ⟨w.alpha.val, w.window_end.val, w.bytes_acked.val, w.bytes_marked.val⟩

theorem dctcp_scale : tcp.DCTCP_SCALE.val = Dctcp.scale := by
  simp [tcp.DCTCP_SCALE, Dctcp.scale]

/-- Each term rounds down independently. The intermediate sum fits even
for the saturated fraction used to totalize a malformed observation. -/
theorem dctcp_estimate (a m n : U64) (ha : a.val ≤ Dctcp.scale) :
    ∃ r, tcp.DctcpWindow.estimate a m n = ok r ∧
      r.val = Dctcp.estimate a.val m.val n.val := by
  have one : (1#u64).val = 1 := rfl
  have sixteen : (16#u64).val = 16 := rfl
  let base := if a < 16#u64 then 0#u64 else a
  have bv : base.val = if a.val < 16 then 0 else a.val := by
    simp only [base, UScalar.lt_equiv, sixteen]
    split_ifs <;> rfl
  let denominator := core.cmp.impls.OrdU64.max n 1#u64
  have den : denominator.val = max 1 n.val := by
    unfold denominator
    rw [core.cmp.impls.OrdU64.max_val, one, max_comm]
  obtain ⟨f, ratio, fv⟩ := mul_ratio_eq tcp.DCTCP_SCALE m denominator (by rw [den]; omega)
  obtain ⟨d, div, dv⟩ := success (U64.div_spec base (y := 16#u64) (by decide))
  obtain ⟨b, sub, bval, _⟩ := success (U64.sub_spec (x := base) (y := d)
    (by rw [dv]; exact Nat.div_le_self _ _))
  obtain ⟨g, gain, gv⟩ := success (U64.div_spec f (y := 16#u64) (by decide))
  obtain ⟨x, add, xv⟩ := success (U64.add_spec (x := b) (y := g) (by
    have hf := u64_le f
    rw [word_eq] at hf
    rw [bval, gv, sixteen, U64.max_eq]
    unfold Dctcp.scale at ha
    split_ifs at bv <;> omega))
  refine ⟨core.cmp.impls.OrdU64.min x tcp.DCTCP_SCALE, ?_, ?_⟩
  · have initial : (if a < 16#u64 then ok 0#u64 else ok a) = ok base := by
      unfold base
      split_ifs <;> rfl
    unfold denominator at ratio
    simp only [tcp.DctcpWindow.estimate, lift, bind_ok, initial, ratio, div, sub, gain, add]
  · rw [core.cmp.impls.OrdU64.min_val, min_comm, xv, bval, dv, gv, bv, fv, den, sixteen,
      dctcp_scale]
    rfl

/-- The entire new observation and its one-shot response bit, in both
branches of the strict WindowEnd test. -/
theorem dctcp_observe (w : tcp.DctcpWindow) (bytes ack nxt : U64) (ece : Bool)
    (h : w.alpha.val ≤ Dctcp.scale) :
    ∃ b v, w.observe bytes ack nxt ece = ok (b, v) ∧
      (windowOf v, b) = Dctcp.observe (windowOf w) bytes.val ack.val nxt.val ece := by
  let count := if ece then bytes else 0#u64
  let total := core.num.U64.saturating_add w.bytes_acked bytes
  let marked := core.num.U64.saturating_add w.bytes_marked count
  have input : (if ece then ok bytes else ok 0#u64) = ok count := by
    cases ece <;> rfl
  have cv : count.val = if ece then bytes.val else 0 := by cases ece <;> rfl
  obtain ⟨a, run, av⟩ := dctcp_estimate w.alpha marked total h
  have bit : (marked != 0#u64) = decide (0 < marked.val) := by
    rw [Bool.eq_iff_iff]
    simp only [bne_iff_ne, ne_eq, UScalar.eq_equiv, zero_val, decide_eq_true_eq]
    omega
  by_cases early : ack.val ≤ w.window_end.val
  · refine ⟨false, _, by
      simp only [tcp.DctcpWindow.observe, lift, bind_ok, input, UScalar.le_equiv, early, ite_true]
      rfl, ?_⟩
    simp only [Dctcp.observe, windowOf, not_lt.mpr early, ↓reduceIte, sat_add_val, cv]
  · unfold marked total at run
    refine ⟨marked != 0#u64, _, by
      simp only [tcp.DctcpWindow.observe, lift, bind_ok, input, UScalar.le_equiv, early, ite_false, run]
      rfl, ?_⟩
    rw [bit]
    simp only [Dctcp.observe, windowOf, lt_of_not_ge early, ↓reduceIte, av, total, marked,
      sat_add_val, cv, zero_val]
    rfl

private theorem different_phase (p : tcp.TcpPhase) :
    core.cmp.PartialEq.ne.trait_default tcp.TcpPhase.Insts.CoreCmpPartialEqTcpPhase
        p tcp.TcpPhase.FastRecovery = ok (decide (phaseOf p ≠ .recovery)) := by
  cases p <;> simp [core.cmp.PartialEq.ne.trait_default, core.cmp.PartialEq.ne.default,
    tcp.TcpPhase.Insts.CoreCmpPartialEqTcpPhase.eq, phaseOf] <;> decide

/-- The scaled multiplier fits a word and never exceeds one. The shared
wide multiply-divide therefore cannot saturate, even at a maximal cwnd. -/
private theorem scaled_reduction (a w m : U64) (h : a.val ≤ Dctcp.scale) :
    ∃ d f q : U64, 2#u64 * tcp.DCTCP_SCALE = ok d ∧ d - a = ok f ∧
      tcp.mul_ratio w f d = ok q ∧
      (core.cmp.impls.OrdU64.max q m).val = Dctcp.reduced w.val m.val a.val := by
  have two : (2#u64).val = 2 := rfl
  obtain ⟨d, mul, dv⟩ := success (U64.mul_spec (x := 2#u64) (y := tcp.DCTCP_SCALE)
    (by rw [two, dctcp_scale, U64.max_eq]; decide))
  rw [two, dctcp_scale] at dv
  obtain ⟨f, sub, fv, _⟩ := success (U64.sub_spec (x := d) (y := a) (by omega))
  obtain ⟨q, ratio, qv⟩ := mul_ratio_eq w f d (by rw [dv]; decide)
  have bound : w.val * f.val / d.val ≤ word := by
    apply Nat.div_le_of_le_mul
    rw [Nat.mul_comm d.val]
    exact Nat.mul_le_mul (u64_le _) (by rw [fv]; exact Nat.sub_le _ _)
  refine ⟨d, f, q, mul, sub, ratio, ?_⟩
  rw [core.cmp.impls.OrdU64.max_val, max_comm, qv, min_eq_left bound, fv, dv]
  rfl

/-- Reno's recovery point is cleared by the caller, after this helper. -/
theorem dctcp_on_ack (w : tcp.DctcpWindow) (r : tcp.TcpReno) (bytes ack flight : U64)
    (ece : Bool) (h : w.alpha.val ≤ Dctcp.scale) :
    let next := Dctcp.progress ⟨renoOf r, windowOf w⟩ bytes.val ack.val
      (sat (ack.val + (flight.val - bytes.val))) ece
    ∃ v s, w.on_ack r bytes ack flight ece = ok (v, s) ∧ windowOf v = next.window ∧
      renoOf s = { next.reno with recover := r.recovery_high_sequence.val } := by
  intro next
  let nxt := core.num.U64.saturating_add ack (core.num.U64.saturating_sub flight bytes)
  obtain ⟨bit, v, run, sem⟩ := dctcp_observe w bytes ack nxt ece h
  have hv := dctcp_alpha (w := windowOf w) h bytes.val ack.val nxt.val ece
  rw [← sem] at hv
  have nv : nxt.val = sat (ack.val + (flight.val - bytes.val)) := by
    simp only [nxt, sat_add_val, sat_sub_val]
  rw [nv] at sem
  have vv : windowOf v = next.window := by
    unfold next
    rw [dctcp_progress_window, ← sem]
  obtain ⟨s, reno, eq⟩ := reno_new_ack r bytes ack
  have raw : (r.recovery_high_sequence = 0#u64) ↔ r.recovery_high_sequence.val = 0 := by
    rw [UScalar.eq_equiv, zero_val]
  unfold nxt at run
  simp only [tcp.DctcpWindow.on_ack, lift, bind_ok, run, uncurry_apply_pair, different_phase,
    raw, decide_eq_true_eq]
  by_cases calm : r.recovery_high_sequence.val = 0 ∧ phaseOf r.phase ≠ .recovery
  swap
  · have off (b : Bool) : ¬(b = true ∧ r.recovery_high_sequence.val = 0 ∧ phaseOf r.phase ≠ .recovery) :=
      fun h => calm h.2
    refine ⟨v, s, ?_, vv, ?_⟩
    · simp only [reno, bind_ok]
      split_ifs <;> first | rfl | exact (calm ⟨by assumption, by assumption⟩).elim
    · simp only [next, Dctcp.progress, ← sem, renoOf, off, ↓reduceIte]
      exact eq
  have out : (r.recovery_high_sequence.val = 0 ∧ phaseOf r.phase ≠ .recovery) = True := eq_true calm
  obtain ⟨z, p⟩ := calm
  cases bit
  · cases ece
    · refine ⟨v, s, by simp only [reno, bind_ok, Bool.false_eq_true, ↓reduceIte], vv, ?_⟩
      simp only [next, Dctcp.progress, ← sem, renoOf, Bool.false_eq_true, false_and, ↓reduceIte]
      exact eq
    · refine ⟨v, { r with duplicate_acks := 0#u64 }, by
        simp only [z, ite_eq_left p, Bool.false_eq_true, ↓reduceIte], vv, ?_⟩
      simp only [next, Dctcp.progress, ← sem, renoOf, Bool.false_eq_true, false_and, true_and, out, ↓reduceIte]
      rfl
  · obtain ⟨d, f, q, mul, sub, ratio, val⟩ := scaled_reduction v.alpha r.cwnd_bytes r.mss_bytes hv
    refine ⟨v, _, by
      simp only [z, ite_eq_left p, ↓reduceIte, mul, sub, ratio, bind_ok]
      rfl, vv, ?_⟩
    simp only [next, Dctcp.progress, ← sem, renoOf, true_and, out, ↓reduceIte]
    simp only [windowOf, val, zero_val]
    rfl

/-- `dctcp_ece_window` for the code. -/
theorem dctcp_on_ack_ece {w v : tcp.DctcpWindow} {r s : tcp.TcpReno} {bytes ack flight : U64}
    (h : w.alpha.val ≤ Dctcp.scale) (none : r.recovery_high_sequence.val = 0)
    (calm : phaseOf r.phase ≠ .recovery) (run : w.on_ack r bytes ack flight true = ok (v, s)) :
    s.cwnd_bytes.val ≤ max r.mss_bytes.val r.cwnd_bytes.val := by
  obtain ⟨v', s', eq, -, rs⟩ := dctcp_on_ack w r bytes ack flight true h
  simp only [eq, ok.injEq, Prod.mk.injEq] at run
  obtain ⟨rfl, rfl⟩ := run
  have win := dctcp_ece_window ⟨renoOf r, windowOf w⟩ bytes.val ack.val
    (sat (ack.val + (flight.val - bytes.val))) none calm
  have same := congrArg Reno.cwnd rs
  exact same.trans_le win

def EchoValid (s : image.TcpGenerator) (echo : Bool) : Prop :=
  match s.control with
  | .Dctcp _ w => echo ∧ (windowOf w).Valid s.highest_ack.val s.next_sequence.val
  | _ => echo = false

theorem dctcp_admission (s : image.TcpGenerator) (echo : Bool) :
    ∃ b, validate.tcp.dctcp s echo = ok b ∧ (b = true ↔ EchoValid s echo) := by
  cases h : s.control with
  | Reno _ | Cubic _ =>
    cases echo <;> simp [validate.tcp.dctcp, EchoValid, h]
  | Dctcp r w =>
    cases echo <;>
      simp only [validate.tcp.dctcp, EchoValid, h, tcp.DctcpWindow.valid, windowOf,
        Dctcp.Window.Valid, UScalar.le_equiv, dctcp_scale, Bool.false_eq_true, ↓reduceIte]
    all_goals try split_ifs
    all_goals simp_all

end TcpProof
