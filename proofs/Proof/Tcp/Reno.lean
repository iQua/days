import Proof.Tcp.Arith

/-! Reno and NewReno: every shipped `TcpReno` step computes the specification's transition on
every state (RFC 5681 §§3.1–3.2, RFC 6582 §3.2). -/

namespace TcpProof

open Aeneas Aeneas.Std Result Protocols RustTime TcpSpec

set_option maxHeartbeats 400000

/-- The specification's phase. -/
def phaseOf : tcp.TcpPhase → Phase
  | .SlowStart => .slowStart
  | .CongestionAvoidance => .avoidance
  | .FastRecovery => .recovery

/-- The specification's view of a Reno state: every field, so the view is injective. -/
def renoOf (s : tcp.TcpReno) : Reno :=
  { smss := s.mss_bytes.val, cwnd := s.cwnd_bytes.val, ssthresh := s.ssthresh_bytes.val,
    phase := phaseOf s.phase, dupacks := s.duplicate_acks.val,
    recover := s.recovery_high_sequence.val, counted := s.ca_credit.val }

theorem phase_eq_iff (a b : tcp.TcpPhase) : phaseOf a = phaseOf b ↔ a = b := by
  cases a <;> cases b <;> simp [phaseOf]

theorem phase_eq_ok (p q : tcp.TcpPhase) :
    tcp.TcpPhase.Insts.CoreCmpPartialEqTcpPhase.eq p q = ok (decide (phaseOf p = phaseOf q)) := by
  cases p <;> cases q <;> rfl

@[simp] theorem zero_val : (0#u64).val = 0 := rfl

/-- RFC 6582 step 3, partial window deflation, in any unit. -/
theorem deflate_eq (w a g : U64) :
    ∃ r, tcp.partial_window w a g = ok r ∧ r.val = deflate w.val a.val g.val := by
  unfold tcp.partial_window
  by_cases h : a ≥ g
  · have h' : g.val ≤ a.val := h
    obtain ⟨d, hd, dv, _⟩ := success (U64.sub_spec (x := a) (y := g) h')
    refine ⟨_, by simp only [h, ite_true, hd, bind_ok, lift]; rfl, ?_⟩
    rw [core.cmp.impls.OrdU64.max_val, sat_sub_val, dv, deflate, if_pos h']
    omega
  · have h' : ¬ g.val ≤ a.val := h
    refine ⟨_, by simp only [h, ite_false, bind_ok, lift]; rfl, ?_⟩
    rw [core.cmp.impls.OrdU64.max_val, sat_sub_val, deflate, if_neg h']
    omega

/-- RFC 5681 §3.1 byte counting: the shipped loop is `count`. -/
theorem count_loop (mss : U64) :
    ∀ n (cwnd credit : U64), credit.val = n →
      ∃ w c, tcp.TcpReno.on_new_ack_loop mss cwnd credit = ok (w, c) ∧
        (w.val, c.val) = count mss.val cwnd.val credit.val := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro cwnd credit hn
  rw [tcp.TcpReno.on_new_ack_loop.eq_1, count]
  have one : (1#u64).val = 1 := rfl
  have mx : (core.cmp.impls.OrdU64.max cwnd 1#u64).val = max cwnd.val 1 := by
    rw [core.cmp.impls.OrdU64.max_val, one]
  by_cases c : credit ≥ core.cmp.impls.OrdU64.max cwnd 1#u64
  · have c' : max cwnd.val 1 ≤ credit.val := by have := c; rw [ge_iff_le, UScalar.le_equiv, mx] at this; exact this
    obtain ⟨d, hd, dv, _⟩ := success (U64.sub_spec (x := credit)
      (y := core.cmp.impls.OrdU64.max cwnd 1#u64) (by rw [mx]; exact c'))
    rw [mx] at dv
    obtain ⟨w, k, hl, hv⟩ := ih (credit.val - max cwnd.val 1) (by omega)
      (core.num.U64.saturating_add cwnd mss) d (by rw [dv])
    refine ⟨w, k, ?_, ?_⟩
    · simp only [lift, bind_ok, c, ite_true, hd, hl]
    · rw [hv, sat_add_val, dv, if_neg (by omega)]
  · have c' : ¬ max cwnd.val 1 ≤ credit.val := by
      have := c; rw [ge_iff_le, UScalar.le_equiv, mx] at this; exact this
    refine ⟨cwnd, credit, by simp only [lift, bind_ok, c, ite_false], ?_⟩
    rw [if_pos (by omega)]

/-- The inner Reno step on a new ACK; `TcpCongestionControl::on_new_ack` then clears recover. -/
theorem reno_new_ack (s : tcp.TcpReno) (a ack : U64) :
    ∃ r, tcp.TcpReno.on_new_ack s a ack = ok r ∧
      renoOf r = { (renoOf s).newAck a.val ack.val with recover := s.recovery_high_sequence.val } := by
  unfold tcp.TcpReno.on_new_ack
  cases hp : s.phase with
  | SlowStart =>
    simp only [lift, bind_ok]
    by_cases c : core.num.U64.saturating_add s.cwnd_bytes
        (core.cmp.impls.OrdU64.min s.mss_bytes a) ≥ s.ssthresh_bytes
    · have c' : s.ssthresh_bytes.val ≤ sat (s.cwnd_bytes.val + min s.mss_bytes.val a.val) := by
        have := c; rw [ge_iff_le, UScalar.le_equiv, sat_add_val,
          core.cmp.impls.OrdU64.min_val] at this; exact this
      refine ⟨_, by simp only [c, ite_true]; rfl, ?_⟩
      simp [renoOf, Reno.newAck, hp, phaseOf, c', passed]
    · have c' : ¬ s.ssthresh_bytes.val ≤ sat (s.cwnd_bytes.val + min s.mss_bytes.val a.val) := by
        have := c; rw [ge_iff_le, UScalar.le_equiv, sat_add_val,
          core.cmp.impls.OrdU64.min_val] at this; exact this
      refine ⟨_, by simp only [c, ite_false]; rfl, ?_⟩
      simp [renoOf, Reno.newAck, hp, phaseOf, c', passed]
  | CongestionAvoidance =>
    obtain ⟨w, k, hl, hv⟩ := count_loop s.mss_bytes _ s.cwnd_bytes
      (core.num.U64.saturating_add s.ca_credit a) rfl
    rw [sat_add_val] at hv
    refine ⟨_, by simp only [lift, bind_ok, hl]; rfl, ?_⟩
    simp only [renoOf, Reno.newAck, hp, phaseOf, ← hv, zero_val]
  | FastRecovery =>
    by_cases z : s.recovery_high_sequence != 0#u64
    · have z' : s.recovery_high_sequence.val ≠ 0 := by
        intro e; simp only [bne_iff_ne, ne_eq] at z; exact z (UScalar.eq_of_val_eq (by rw [e]; rfl))
      by_cases f : ack ≥ s.recovery_high_sequence
      · have f' : s.recovery_high_sequence.val ≤ ack.val := f
        refine ⟨_, by simp only [z, ite_true, f, tcp.TcpReno.on_recovery_exit, lift, bind_ok]; rfl, ?_⟩
        simp [renoOf, Reno.newAck, hp, phaseOf, full, z', f']
      · have f' : ¬ s.recovery_high_sequence.val ≤ ack.val := f
        obtain ⟨d, hd, dv⟩ := deflate_eq s.cwnd_bytes a s.mss_bytes
        refine ⟨_, by simp only [z, ite_true, f, ite_false, hd, bind_ok]; rfl, ?_⟩
        simp [renoOf, Reno.newAck, hp, phaseOf, full, f', dv]
    · have z' : s.recovery_high_sequence.val = 0 := by
        simp only [bne_iff_ne, ne_eq, not_not] at z; rw [z]; rfl
      obtain ⟨d, hd, dv⟩ := deflate_eq s.cwnd_bytes a s.mss_bytes
      refine ⟨_, by simp only [z, hd, bind_ok]; rfl, ?_⟩
      simp [renoOf, Reno.newAck, hp, phaseOf, full, z', dv]

theorem reno_more_dup (s : tcp.TcpReno) :
    ∃ r, tcp.TcpReno.on_more_duplicate_ack s = ok r ∧
      renoOf r = if phaseOf s.phase = .recovery
        then { (renoOf s) with cwnd := sat (s.cwnd_bytes.val + s.mss_bytes.val) } else renoOf s := by
  unfold tcp.TcpReno.on_more_duplicate_ack
  rw [phase_eq_ok]
  cases hp : s.phase <;> simp [lift, renoOf, hp, phaseOf]

theorem reno_fast_retransmit (s : tcp.TcpReno) (flight : U64) :
    ∃ r, tcp.TcpReno.on_fast_retransmit s flight = ok r ∧
      renoOf r = { (renoOf s) with
        ssthresh := lossThreshold flight.val s.mss_bytes.val
        cwnd := sat (lossThreshold flight.val s.mss_bytes.val + sat (3 * s.mss_bytes.val))
        phase := .recovery
        counted := 0 } := by
  obtain ⟨m2, h2, v2⟩ := product_eq s.mss_bytes 2#u64
  obtain ⟨m3, h3, v3⟩ := product_eq s.mss_bytes 3#u64
  obtain ⟨q, hq, qv⟩ := success (U64.div_spec flight (y := 2#u64) (by decide))
  have two : (2#u64).val = 2 := rfl
  have three : (3#u64).val = 3 := rfl
  rw [two] at qv v2; rw [three] at v3
  refine ⟨_, by simp only [tcp.TcpReno.on_fast_retransmit, h2, hq, h3, lift, bind_ok]; rfl, ?_⟩
  simp only [renoOf, sat_add_val, core.cmp.impls.OrdU64.max_val, qv, v2, v3, lossThreshold,
    phaseOf, zero_val, mul_comm]

theorem reno_timeout (s : tcp.TcpReno) (flight : U64) :
    ∃ r, tcp.TcpReno.on_timeout s flight = ok r ∧
      renoOf r = { (renoOf s) with
        ssthresh := lossThreshold flight.val s.mss_bytes.val
        cwnd := s.mss_bytes.val
        phase := .slowStart
        dupacks := 0
        counted := 0 } := by
  obtain ⟨m2, h2, v2⟩ := product_eq s.mss_bytes 2#u64
  obtain ⟨q, hq, qv⟩ := success (U64.div_spec flight (y := 2#u64) (by decide))
  have two : (2#u64).val = 2 := rfl
  rw [two] at qv v2
  refine ⟨_, by simp only [tcp.TcpReno.on_timeout, h2, hq, lift, bind_ok]; rfl, ?_⟩
  simp only [renoOf, core.cmp.impls.OrdU64.max_val, qv, v2, lossThreshold, phaseOf, zero_val,
    mul_comm]

end TcpProof
