import Proof.Tcp.DctcpStep
import Proof.Tcp.Loss
import Proof.Tcp.Rto

/-! The shipped congestion controller `TcpCongestionControl` computes the specification's
Reno/NewReno, CUBIC and DCTCP transitions for every admitted state and input: its constructors, a new
cumulative ACK, a duplicate ACK followed by the sender's recovery-point write on fast
retransmit, and a timeout followed by that write. Every event keeps the state admitted. -/

namespace TcpProof

open Aeneas Aeneas.Std Result Protocols RustTime TcpSpec

set_option maxHeartbeats 1000000

/-- The specification's controller. -/
inductive Control
  | reno (s : Reno)
  | cubic (s : Cubic)
  | dctcp (s : Dctcp.State)
deriving DecidableEq, Repr

def controlOf : tcp.TcpCongestionControl → Control
  | .Reno s => .reno (renoOf s)
  | .Cubic s => .cubic (cubicOf s)
  | .Dctcp r w => .dctcp ⟨renoOf r, windowOf w⟩

/-- The specialization selected for an admitted TCP flow by its controller. -/
def mode : tcp.TcpCongestionControl → Bool
  | .Dctcp _ _ => true
  | _ => false

/-- The image flag used by host dispatch agrees with the sender on admitted flows. -/
theorem mode_of_admission (s : image.TcpGenerator) (echo : Bool)
    (h : validate.tcp.dctcp s echo = ok true) : mode s.control = echo := by
  obtain ⟨b, run, accepted⟩ := dctcp_admission s echo
  rw [run, ok.injEq, accepted] at h
  cases hc : s.control with
  | Reno _ | Cubic _ =>
    rw [EchoValid, hc] at h
    exact h.symm
  | Dctcp _ _ =>
    rw [EchoValid, hc] at h
    exact h.1.symm

def Control.newAck : Control → ℕ → ℕ → ℕ → ℕ → ℕ → Bool → Control
  | .reno s, acked, _, _, _, ack, _ => .reno (s.newAck acked ack)
  | .cubic s, acked, now, rtt, _, ack, _ => .cubic (s.newAck acked now rtt ack)
  | .dctcp s, acked, _, _, flight, ack, ece =>
      .dctcp (Dctcp.progress s acked ack (sat (ack + (flight - acked))) ece)

def Control.dupAck : Control → ℕ → ℕ → Control × Bool
  | .reno s, flight, high => ((.reno (s.dupAck flight high).1), (s.dupAck flight high).2)
  | .cubic s, flight, high => ((.cubic (s.dupAck flight high).1), (s.dupAck flight high).2)
  | .dctcp s, flight, high =>
      let (next, fast) := Dctcp.duplicate s flight high
      (.dctcp next, fast)

def Control.timeout : Control → ℕ → ℕ → Control
  | .reno s, flight, high => .reno (s.timeout flight high)
  | .cubic s, flight, high => .cubic (s.timeout flight high)
  | .dctcp s, flight, high => .dctcp (Dctcp.expiry s flight high)

/-- A positive MSS, bounded CUBIC windows or a bounded DCTCP estimate.
The sender interval indexes the separate DCTCP observation invariant. -/
def Control.Admitted : Control → Prop
  | .reno s => 0 < s.smss
  | .cubic s => TcpProof.Admitted s
  | .dctcp s => 0 < s.reno.smss ∧ s.window.alpha ≤ Dctcp.scale

/-! ### Clearing the recovery point after a new ACK -/

theorem reno_ack_recover (x : Reno) (a k : ℕ) : (x.newAck a k).recover = passed x.recover k := by
  unfold Reno.newAck
  cases x.phase <;> simp only <;> split_ifs <;> rfl

theorem dctcp_progress_recover (s : Dctcp.State) (a k n : ℕ) (ece : Bool) :
    (Dctcp.progress s a k n ece).reno.recover = passed s.reno.recover k := by
  simp only [Dctcp.progress]
  split_ifs with h h
  iterate 2 simp only [h.2.1, passed, ne_eq, not_true_eq_false, false_and, ↓reduceIte]
  exact reno_ack_recover _ _ _

theorem cubic_ack_recover (x : Cubic) (a n r k : ℕ) :
    (x.newAck a n r k).recover = passed x.recover k := by
  unfold Cubic.newAck
  cases x.phase
  · simp only
    split_ifs
    · exact congrArg (passed · k) (start_recover _ _)
    · rfl
  · simp only
    exact congrArg (passed · k) (grow_recover _ _ _)
  · simp only
    split_ifs
    · exact congrArg (passed · k) (start_recover _ _)
    · rfl

private theorem clear_reno (r : tcp.TcpReno) (ack : U64) :
    ∃ q, (do
      let high ← tcp.TcpCongestionControl.recovery_high_sequence (tcp.TcpCongestionControl.Reno r)
      if high != 0#u64 then
        if ack > high then tcp.TcpCongestionControl.set_recovery_high_sequence (tcp.TcpCongestionControl.Reno r) 0#u64
        else ok (tcp.TcpCongestionControl.Reno r)
      else ok (tcp.TcpCongestionControl.Reno r)) = ok q ∧
      controlOf q = .reno { renoOf r with recover := passed r.recovery_high_sequence.val ack.val } := by
  by_cases z : r.recovery_high_sequence = 0#u64
  · have z' : r.recovery_high_sequence.val = 0 := by rw [z]; rfl
    refine ⟨tcp.TcpCongestionControl.Reno r, by simp [tcp.TcpCongestionControl.recovery_high_sequence, z], ?_⟩
    simp [controlOf, renoOf, passed, z']
  · have z' : r.recovery_high_sequence.val ≠ 0 := fun e => z (UScalar.eq_of_val_eq (by rw [e]; rfl))
    by_cases g : ack > r.recovery_high_sequence
    · have g' : r.recovery_high_sequence.val < ack.val := g
      refine ⟨_, by simp [tcp.TcpCongestionControl.recovery_high_sequence,
        tcp.TcpCongestionControl.set_recovery_high_sequence, z', g']; rfl, ?_⟩
      simp [controlOf, renoOf, passed, z', g']
    · have g' : ¬ r.recovery_high_sequence.val < ack.val := g
      refine ⟨tcp.TcpCongestionControl.Reno r, by simp [tcp.TcpCongestionControl.recovery_high_sequence, z', g'], ?_⟩
      simp [controlOf, renoOf, passed, z', g']

private theorem clear_dctcp (r : tcp.TcpReno) (w : tcp.DctcpWindow) (ack : U64) :
    ∃ q, (do
      let high ← tcp.TcpCongestionControl.recovery_high_sequence (tcp.TcpCongestionControl.Dctcp r w)
      if high != 0#u64 then
        if ack > high then tcp.TcpCongestionControl.set_recovery_high_sequence (tcp.TcpCongestionControl.Dctcp r w) 0#u64
        else ok (tcp.TcpCongestionControl.Dctcp r w)
      else ok (tcp.TcpCongestionControl.Dctcp r w)) = ok q ∧
      controlOf q = .dctcp ⟨{ renoOf r with recover := passed r.recovery_high_sequence.val ack.val }, windowOf w⟩ := by
  by_cases z : r.recovery_high_sequence = 0#u64
  · have z' : r.recovery_high_sequence.val = 0 := by rw [z]; rfl
    refine ⟨tcp.TcpCongestionControl.Dctcp r w, by simp [tcp.TcpCongestionControl.recovery_high_sequence, z], ?_⟩
    simp [controlOf, renoOf, passed, z']
  · have z' : r.recovery_high_sequence.val ≠ 0 := fun e => z (UScalar.eq_of_val_eq (by rw [e]; rfl))
    by_cases g : ack > r.recovery_high_sequence
    · have g' : r.recovery_high_sequence.val < ack.val := g
      refine ⟨_, by simp [tcp.TcpCongestionControl.recovery_high_sequence,
        tcp.TcpCongestionControl.set_recovery_high_sequence, z', g']; rfl, ?_⟩
      simp [controlOf, renoOf, passed, z', g']
    · have g' : ¬ r.recovery_high_sequence.val < ack.val := g
      refine ⟨tcp.TcpCongestionControl.Dctcp r w, by simp [tcp.TcpCongestionControl.recovery_high_sequence, z', g'], ?_⟩
      simp [controlOf, renoOf, passed, z', g']

private theorem clear_cubic (r : tcp.TcpCubic) (ack : U64) :
    ∃ q, (do
      let high ← tcp.TcpCongestionControl.recovery_high_sequence (tcp.TcpCongestionControl.Cubic r)
      if high != 0#u64 then
        if ack > high then tcp.TcpCongestionControl.set_recovery_high_sequence (tcp.TcpCongestionControl.Cubic r) 0#u64
        else ok (tcp.TcpCongestionControl.Cubic r)
      else ok (tcp.TcpCongestionControl.Cubic r)) = ok q ∧
      controlOf q = .cubic { cubicOf r with recover := passed r.recovery_high_sequence.val ack.val } := by
  by_cases z : r.recovery_high_sequence = 0#u64
  · have z' : r.recovery_high_sequence.val = 0 := by rw [z]; rfl
    refine ⟨tcp.TcpCongestionControl.Cubic r, by simp [tcp.TcpCongestionControl.recovery_high_sequence, z], ?_⟩
    simp [controlOf, cubicOf, passed, z']
  · have z' : r.recovery_high_sequence.val ≠ 0 := fun e => z (UScalar.eq_of_val_eq (by rw [e]; rfl))
    by_cases g : ack > r.recovery_high_sequence
    · have g' : r.recovery_high_sequence.val < ack.val := g
      refine ⟨_, by simp [tcp.TcpCongestionControl.recovery_high_sequence,
        tcp.TcpCongestionControl.set_recovery_high_sequence, z', g']; rfl, ?_⟩
      simp [controlOf, cubicOf, passed, z', g']
    · have g' : ¬ r.recovery_high_sequence.val < ack.val := g
      refine ⟨tcp.TcpCongestionControl.Cubic r, by simp [tcp.TcpCongestionControl.recovery_high_sequence, z', g'], ?_⟩
      simp [controlOf, cubicOf, passed, z', g']

/-- Selecting the per-flow handler preserves the full extracted result, including
the recovery point, for every controller and either value of the wire echo. -/
theorem on_ack_mode_eq (c : tcp.TcpCongestionControl) (acked now rtt flight ack : U64)
    (ece : Bool) :
    tcp.TcpCongestionControl.on_ack_mode (mode c) c acked now rtt flight ack ece =
      c.on_ack acked now rtt flight ack ece := by
  cases c <;> simp [mode, tcp.TcpCongestionControl.on_ack, bind_ok]

/-- Both advancing-ACK specializations implement RFC 5681 §3.1, RFC 6582 §3.2 step 3,
RFC 9438 §§4.2–4.5 and RFC 8257 §3.3 for the corresponding controller. -/
theorem new_ack_mode_refines (c : tcp.TcpCongestionControl) (acked now rtt flight ack : U64)
    (ece : Bool) (h : (controlOf c).Admitted) :
    ∃ r, tcp.TcpCongestionControl.on_ack_mode (mode c) c acked now rtt flight ack ece = ok r ∧
      controlOf r = (controlOf c).newAck acked.val now.val rtt.val flight.val ack.val ece := by
  cases c with
  | Reno s =>
    obtain ⟨r, hr, rv⟩ := reno_new_ack s acked ack
    obtain ⟨q, hq, qv⟩ := clear_reno r ack
    refine ⟨q, ?_, ?_⟩
    · simp only [mode, tcp.TcpCongestionControl.on_ack_mode, Bool.false_eq_true,
        ite_false, hr, bind_ok]
      exact hq
    · have hrec : r.recovery_high_sequence.val = s.recovery_high_sequence.val := by
        have := congrArg Reno.recover rv; simpa [renoOf] using this
      rw [qv, rv, hrec]
      show Control.reno _ = Control.reno ((renoOf s).newAck _ _)
      congr 1
      rw [show passed s.recovery_high_sequence.val ack.val =
        ((renoOf s).newAck acked.val ack.val).recover from (reno_ack_recover (renoOf s) acked.val ack.val).symm]
  | Cubic s =>
    obtain ⟨r, hr, rv⟩ := cubic_new_ack s acked now rtt ack h
    obtain ⟨q, hq, qv⟩ := clear_cubic r ack
    refine ⟨q, ?_, ?_⟩
    · simp only [mode, tcp.TcpCongestionControl.on_ack_mode, Bool.false_eq_true,
        ite_false, hr, bind_ok]
      exact hq
    · have hrec : r.recovery_high_sequence.val = s.recovery_high_sequence.val := by
        have := congrArg Cubic.recover rv; simpa [cubicOf] using this
      rw [qv, rv, hrec]
      show Control.cubic _ = Control.cubic ((cubicOf s).newAck _ _ _ _)
      congr 1
      rw [show passed s.recovery_high_sequence.val ack.val =
        ((cubicOf s).newAck acked.val now.val rtt.val ack.val).recover from
        (cubic_ack_recover (cubicOf s) acked.val now.val rtt.val ack.val).symm]
  | Dctcp s w =>
    obtain ⟨w', r, run, wr, rr⟩ := dctcp_on_ack w s acked ack flight ece h.2
    obtain ⟨q, hq, qv⟩ := clear_dctcp r w' ack
    refine ⟨q, ?_, ?_⟩
    · simp only [mode, tcp.TcpCongestionControl.on_ack_mode, ite_true, run, bind_ok,
        uncurry_apply_pair]
      exact hq
    · have high : r.recovery_high_sequence.val = s.recovery_high_sequence.val :=
        congrArg Reno.recover rr
      rw [qv, rr, high, wr]
      let d := Dctcp.progress ⟨renoOf s, windowOf w⟩ acked.val ack.val
        (sat (ack.val + (flight.val - acked.val))) ece
      have clear : passed s.recovery_high_sequence.val ack.val = d.reno.recover :=
        (dctcp_progress_recover ⟨renoOf s, windowOf w⟩ acked.val ack.val
          (sat (ack.val + (flight.val - acked.val))) ece).symm
      rw [clear]
      rfl

/-- The standalone entry point selects the same handler as the admitted flow. -/
theorem new_ack_refines (c : tcp.TcpCongestionControl) (acked now rtt flight ack : U64) (ece : Bool)
    (h : (controlOf c).Admitted) :
    ∃ r, c.on_ack acked now rtt flight ack ece = ok r ∧
      controlOf r = (controlOf c).newAck acked.val now.val rtt.val flight.val ack.val ece := by
  simpa only [on_ack_mode_eq] using new_ack_mode_refines c acked now rtt flight ack ece h

/-- The original public entry point supplies an ACK without ECE. -/
theorem unechoed_ack_refines (c : tcp.TcpCongestionControl) (acked now rtt flight ack : U64)
    (h : (controlOf c).Admitted) :
    ∃ r, c.on_new_ack acked now rtt flight ack = ok r ∧
      controlOf r = (controlOf c).newAck acked.val now.val rtt.val flight.val ack.val false :=
  new_ack_refines c acked now rtt flight ack false h

/-! ### Duplicate ACK, timeout and the constructors -/

@[simp] theorem phase_fr : phaseOf tcp.TcpPhase.FastRecovery = Phase.recovery := rfl

private theorem eq3 (d : U64) : d = 3#u64 ↔ d.val = 3 := by
  constructor
  · intro h; rw [h]; rfl
  · intro h; exact UScalar.eq_of_val_eq (by rw [h]; rfl)

private theorem eq0 (d : U64) : d = 0#u64 ↔ d.val = 0 := by
  constructor
  · intro h; rw [h]; rfl
  · intro h; exact UScalar.eq_of_val_eq (by rw [h]; rfl)

private theorem fast_guard (d high : U64) :
    (decide (d = 3#u64) && decide (high = 0#u64)) = true ↔
      d.val = 3 ∧ high.val = 0 := by
  simp only [Bool.and_eq_true, decide_eq_true_eq, eq3, eq0]

/-- RFC 5681 §3.2 steps 2–4 with RFC 6582 step 2: a duplicate ACK, then the sender's write of
the recovery point `high` (its next sequence) when fast retransmit starts. -/
theorem dup_ack_refines (c : tcp.TcpCongestionControl) (flight now high : U64)
    (h : (controlOf c).Admitted) :
    ∃ b r r', c.on_duplicate_ack flight now = ok (b, r) ∧
      (if b then r.set_recovery_high_sequence high else ok r) = ok r' ∧
      (controlOf r', b) = (controlOf c).dupAck flight.val high.val := by
  have one : (1#u64).val = 1 := rfl
  cases c with
  | Reno s | Dctcp s _ =>
    have dv : (core.num.U64.saturating_add s.duplicate_acks 1#u64).val =
        sat (s.duplicate_acks.val + 1) := by rw [sat_add_val, one]
    generalize hd : core.num.U64.saturating_add s.duplicate_acks 1#u64 = d at dv
    by_cases fr : phaseOf s.phase = .recovery
    · obtain ⟨r, hr, rv⟩ := reno_more_dup { s with duplicate_acks := d }
      refine ⟨false, _, _, by
        simp only [tcp.TcpCongestionControl.on_duplicate_ack, lift, bind_ok, uncurry_apply_pair, hd,
          tcp.TcpCongestionControl.phase, phase_eq_ok, phase_fr, fr, decide_true, ite_true,
          tcp.TcpCongestionControl.on_more_duplicate_ack, hr]; rfl,
        rfl, ?_⟩
      simp only [renoOf, fr, ite_true, Reno.mk.injEq] at rv
      obtain ⟨e1, e2, e3, e4, e5, e6, e7⟩ := rv
      simp only [controlOf, Control.dupAck, Dctcp.duplicate, Reno.dupAck, renoOf, fr, ite_true, Prod.mk.injEq,
        Control.reno.injEq, Control.dctcp.injEq, Dctcp.State.mk.injEq, Reno.mk.injEq, and_true]
      exact ⟨e1, e2, e3, e4, by rw [e5, dv], e6, e7⟩
    · by_cases three : d.val = 3
      · by_cases z : s.recovery_high_sequence.val = 0
        · obtain ⟨r, hr, rv⟩ := reno_fast_retransmit { s with duplicate_acks := d } flight
          refine ⟨true, _, _, by
            simp only [tcp.TcpCongestionControl.on_duplicate_ack, lift, bind_ok, uncurry_apply_pair, hd,
              tcp.TcpCongestionControl.phase, phase_eq_ok, phase_fr, fr, decide_false, Bool.false_eq_true,
              tcp.TcpCongestionControl.recovery_high_sequence, fast_guard, three, z, and_self, ite_true, ite_false,
              tcp.TcpCongestionControl.on_fast_retransmit, hr]; rfl,
            by simp only [ite_true, tcp.TcpCongestionControl.set_recovery_high_sequence]; rfl, ?_⟩
          have dd : sat (s.duplicate_acks.val + 1) = 3 := by rw [← dv]; exact three
          simp only [renoOf, Reno.mk.injEq] at rv
          obtain ⟨e1, e2, e3, e4, e5, -, e7⟩ := rv
          simp only [controlOf, Control.dupAck, Dctcp.duplicate, Reno.dupAck, renoOf, fr, dd, z, and_self, ite_true,
            ite_false, Prod.mk.injEq, Control.reno.injEq, Control.dctcp.injEq, Dctcp.State.mk.injEq, Reno.mk.injEq, and_true]
          exact ⟨e1, e2, e3, e4, by rw [e5, dv, dd], trivial, e7⟩
        · refine ⟨false, _, _, by
            simp only [tcp.TcpCongestionControl.on_duplicate_ack, lift, bind_ok, uncurry_apply_pair, hd,
              tcp.TcpCongestionControl.phase, phase_eq_ok, phase_fr, fr, decide_false, Bool.false_eq_true,
              tcp.TcpCongestionControl.recovery_high_sequence, fast_guard, z, and_false, ite_false]; rfl,
            rfl, ?_⟩
          simp only [controlOf, Control.dupAck, Dctcp.duplicate, Reno.dupAck, renoOf, fr, z, and_false, ite_false, dv]
      · refine ⟨false, _, _, by
          simp only [tcp.TcpCongestionControl.on_duplicate_ack, lift, bind_ok, uncurry_apply_pair, hd,
            tcp.TcpCongestionControl.phase, phase_eq_ok, phase_fr, fr, decide_false,
            Bool.false_eq_true, tcp.TcpCongestionControl.recovery_high_sequence,
            fast_guard, three, false_and, ite_false]; rfl,
          rfl, ?_⟩
        have dd : ¬ sat (s.duplicate_acks.val + 1) = 3 := by rw [← dv]; exact three
        simp only [controlOf, Control.dupAck, Dctcp.duplicate, Reno.dupAck, renoOf, fr, dd, false_and, ite_false, dv]
  | Cubic s =>
    have dv : (core.num.U64.saturating_add s.duplicate_acks 1#u64).val =
        sat (s.duplicate_acks.val + 1) := by rw [sat_add_val, one]
    generalize hd : core.num.U64.saturating_add s.duplicate_acks 1#u64 = d at dv
    have h1 : Admitted (cubicOf { s with duplicate_acks := d }) := by
      obtain ⟨m, f, c, t, w, x, p⟩ := h; exact ⟨m, f, c, t, w, x, p⟩
    by_cases fr : phaseOf s.phase = .recovery
    · obtain ⟨r, hr, rv⟩ := more_dup_eq { s with duplicate_acks := d } h1
      have e : tcp.TcpCongestionControl.on_duplicate_ack (tcp.TcpCongestionControl.Cubic s) flight now =
          ok (false, tcp.TcpCongestionControl.Cubic r) := by
        simp only [tcp.TcpCongestionControl.on_duplicate_ack, lift, bind_ok, uncurry_apply_pair, hd,
          tcp.TcpCongestionControl.phase, phase_eq_ok, phase_fr, fr, decide_true, ite_true,
          tcp.TcpCongestionControl.on_more_duplicate_ack, hr]
      refine ⟨false, _, _, e, rfl, ?_⟩
      simp only [cubicOf, fr, ite_true, Cubic.mk.injEq] at rv
      obtain ⟨e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12⟩ := rv
      simp only [controlOf, Control.dupAck, Cubic.dupAck, cubicOf, fr, ite_true, Prod.mk.injEq,
        Control.cubic.injEq, Cubic.mk.injEq, and_true]
      exact ⟨e1, e2, e3, e4, by rw [e5, dv], e6, e7, e8, e9, e10, e11, e12⟩
    · by_cases three : d.val = 3
      · by_cases z : s.recovery_high_sequence.val = 0
        · obtain ⟨r, hr, rv⟩ := fast_retransmit_eq { s with duplicate_acks := d } flight h1
          have e : tcp.TcpCongestionControl.on_duplicate_ack (tcp.TcpCongestionControl.Cubic s) flight
              now = ok (true, tcp.TcpCongestionControl.Cubic r) := by
            simp only [tcp.TcpCongestionControl.on_duplicate_ack, lift, bind_ok, uncurry_apply_pair, hd,
              tcp.TcpCongestionControl.phase, phase_eq_ok, phase_fr, fr, decide_false,
              Bool.false_eq_true, tcp.TcpCongestionControl.recovery_high_sequence,
              fast_guard, three, z, and_self, ite_true,
              ite_false, tcp.TcpCongestionControl.on_fast_retransmit, hr]
          refine ⟨true, _, _, e, by simp only [ite_true, tcp.TcpCongestionControl.set_recovery_high_sequence]; rfl, ?_⟩
          have dd : sat (s.duplicate_acks.val + 1) = 3 := by rw [← dv]; exact three
          simp only [cubicOf, Cubic.reduce, Cubic.mk.injEq] at rv
          obtain ⟨e1, e2, e3, e4, e5, -, e7, e8, e9, e10, e11, e12⟩ := rv
          simp only [controlOf, Control.dupAck, Cubic.dupAck, Cubic.reduce, cubicOf, fr, dd, z,
            and_self, ite_true, ite_false, Prod.mk.injEq, Control.cubic.injEq, Cubic.mk.injEq, and_true]
          exact ⟨e1, e2, e3, e4, by rw [e5, dv, dd], trivial, e7, e8, e9, e10, e11, e12⟩
        · have e : tcp.TcpCongestionControl.on_duplicate_ack (tcp.TcpCongestionControl.Cubic s) flight
              now = ok (false, tcp.TcpCongestionControl.Cubic { s with duplicate_acks := d }) := by
            simp only [tcp.TcpCongestionControl.on_duplicate_ack, lift, bind_ok, uncurry_apply_pair, hd,
              tcp.TcpCongestionControl.phase, phase_eq_ok, phase_fr, fr, decide_false,
              Bool.false_eq_true, tcp.TcpCongestionControl.recovery_high_sequence,
              fast_guard, z, and_false, ite_false]
          refine ⟨false, _, _, e, rfl, ?_⟩
          simp only [controlOf, Control.dupAck, Cubic.dupAck, cubicOf, fr, z, and_false, ite_false, dv]
      · have e : tcp.TcpCongestionControl.on_duplicate_ack (tcp.TcpCongestionControl.Cubic s) flight
            now = ok (false, tcp.TcpCongestionControl.Cubic { s with duplicate_acks := d }) := by
          simp only [tcp.TcpCongestionControl.on_duplicate_ack, lift, bind_ok, uncurry_apply_pair, hd,
            tcp.TcpCongestionControl.phase, phase_eq_ok, phase_fr, fr, decide_false,
            Bool.false_eq_true, tcp.TcpCongestionControl.recovery_high_sequence,
            fast_guard, three, false_and, ite_false]
        refine ⟨false, _, _, e, rfl, ?_⟩
        have dd : ¬ sat (s.duplicate_acks.val + 1) = 3 := by rw [← dv]; exact three
        simp only [controlOf, Control.dupAck, Cubic.dupAck, cubicOf, fr, dd, false_and, ite_false, dv]

/-- RFC 5681 §3.1 equation (4) and the loss window, RFC 9438 §4.8 and RFC 6582 step 4: a
timeout, then the sender's write of the recovery point `high`. -/
theorem timeout_refines (c : tcp.TcpCongestionControl) (flight now high : U64)
    (h : (controlOf c).Admitted) :
    ∃ r r', c.on_timeout flight now high = ok r ∧ r.set_recovery_high_sequence high = ok r' ∧
      controlOf r' = (controlOf c).timeout flight.val high.val := by
  cases c with
  | Reno s | Dctcp s _ =>
    obtain ⟨r, hr, rv⟩ := reno_timeout s flight high
    refine ⟨_, _, by simp only [tcp.TcpCongestionControl.on_timeout, lift, hr, bind_ok]; rfl,
      by simp only [tcp.TcpCongestionControl.set_recovery_high_sequence]; rfl, ?_⟩
    simp only [renoOf, Reno.timeout, Reno.mk.injEq] at rv
    obtain ⟨e1, e2, e3, e4, e5, -, e7⟩ := rv
    simp only [controlOf, Control.timeout, Dctcp.expiry, Reno.timeout, renoOf, Control.reno.injEq, Control.dctcp.injEq, Dctcp.State.mk.injEq, Reno.mk.injEq, and_true]
    exact ⟨e1, e2, e3, e4, e5, trivial, e7⟩
  | Cubic s =>
    obtain ⟨r, hr, rv⟩ := timeout_eq s flight high h
    refine ⟨_, _, by simp only [tcp.TcpCongestionControl.on_timeout, lift, hr, bind_ok]; rfl,
      by simp only [tcp.TcpCongestionControl.set_recovery_high_sequence]; rfl, ?_⟩
    simp only [cubicOf, Cubic.timeout, Cubic.mk.injEq] at rv
    obtain ⟨e1, e2, e3, e4, e5, -, e7, e8, e9, e10, e11, e12⟩ := rv
    simp only [controlOf, Control.timeout, Cubic.timeout, cubicOf, Control.cubic.injEq,
      Cubic.mk.injEq]
    exact ⟨e1, e2, e3, e4, e5, trivial, e7, e8, e9, e10, e11, e12⟩

/-- RFC 5681 §3.1: the Reno constructor. -/
private theorem initial_reno_refines (m : U64) (hm : 0 < m.val) :
    ∃ r, tcp.TcpCongestionControl.initial_reno m = ok r ∧ renoOf r = Reno.initial m.val := by
  obtain ⟨w, hw, wv⟩ := product_eq m 2#u64
  have two : (2#u64).val = 2 := rfl
  rw [two, Nat.mul_comm] at wv
  have ss : (tcp.INITIAL_SSTHRESH_BYTES).val = initialSsthresh := by
    simp [tcp.INITIAL_SSTHRESH_BYTES, initialSsthresh]
  by_cases lt : w < tcp.INITIAL_SSTHRESH_BYTES
  · have lt' : sat (2 * m.val) < initialSsthresh := by rw [← wv, ← ss]; exact lt
    refine ⟨_, by simp only [tcp.TcpCongestionControl.initial_reno, nonzero_eq m hm, hw, tcp.initial_phase,
      lt, ite_true, bind_ok]; rfl, ?_⟩
    simp only [Reno.initial, entry, renoOf, wv, ss, lt', ite_true, phaseOf, zero_val]
  · have ge' : ¬ sat (2 * m.val) < initialSsthresh := by rw [← wv, ← ss]; exact lt
    refine ⟨_, by simp only [tcp.TcpCongestionControl.initial_reno, nonzero_eq m hm, hw, tcp.initial_phase,
      lt, ite_false, bind_ok]; rfl, ?_⟩
    simp only [Reno.initial, entry, renoOf, wv, ss, ge', ite_false, phaseOf, zero_val]


theorem reno_refines (m : U64) (hm : 0 < m.val) :
    ∃ r, tcp.TcpCongestionControl.reno m = ok r ∧ controlOf r = .reno (Reno.initial m.val) := by
  obtain ⟨r, run, view⟩ := initial_reno_refines m hm
  refine ⟨.Reno r, ?_, congrArg Control.reno view⟩
  simp only [tcp.TcpCongestionControl.reno, run, bind_ok]

theorem dctcp_refines (m : U64) (hm : 0 < m.val) :
    ∃ r, tcp.TcpCongestionControl.dctcp m = ok r ∧ controlOf r = .dctcp (Dctcp.initial m.val) := by
  obtain ⟨r, run, view⟩ := initial_reno_refines m hm
  refine ⟨_, by simp only [tcp.TcpCongestionControl.dctcp, run, bind_ok]; rfl, ?_⟩
  simp only [controlOf, view, Dctcp.initial, windowOf, Dctcp.Window.initial, dctcp_scale, zero_val]

/-- RFC 9438 §4.10 with RFC 5681 §3.1: the CUBIC constructor. -/
theorem cubic_refines (m : U64) (hm : 0 < m.val) :
    ∃ r, tcp.TcpCongestionControl.cubic m = ok r ∧ controlOf r = .cubic (Cubic.initial m.val) := by
  obtain ⟨t, ht, tv⟩ := to_seg_eq tcp.INITIAL_SSTHRESH_BYTES m hm
  have ss : (tcp.INITIAL_SSTHRESH_BYTES).val = initialSsthresh := by
    simp [tcp.INITIAL_SSTHRESH_BYTES, initialSsthresh]
  rw [ss] at tv
  by_cases lt : tcp.CUBIC_WINDOW_SCALE < t
  · have lt' : seg < toSeg initialSsthresh m.val := by rw [← tv, ← scale_val]; exact lt
    refine ⟨_, by simp only [tcp.TcpCongestionControl.cubic, nonzero_eq m hm, ht, tcp.initial_phase,
      lt, ite_true, bind_ok]; rfl, ?_⟩
    simp only [controlOf, Cubic.initial, entry, cubicOf, tv, scale_val, lt', ite_true, phaseOf,
      zero_val, u64_max_val]
  · have ge' : ¬ seg < toSeg initialSsthresh m.val := by rw [← tv, ← scale_val]; exact lt
    refine ⟨_, by simp only [tcp.TcpCongestionControl.cubic, nonzero_eq m hm, ht, tcp.initial_phase,
      lt, ite_false, bind_ok]; rfl, ?_⟩
    simp only [controlOf, Cubic.initial, entry, cubicOf, tv, scale_val, ge', ite_false, phaseOf,
      zero_val, u64_max_val]

end TcpProof
