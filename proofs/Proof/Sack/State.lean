import Proof.Sack.Look
import Proof.Sack.Controller

/-!
# The controller and the state of the sender

`senderOf` reads a `TcpGenerator` with its `SackSender` as a sender of the specification.

The controller lemmas in `Controller` use the TCP proofs for the same Rust functions.
-/

namespace SackProof

open Aeneas Aeneas.Std Result Protocols RustTime SackSpec TcpSpec

theorem seg_val : seg = 1000000000 := rfl
theorem maxWindow_val : maxWindow = 2000000 * seg := rfl

-- A comparison of whole states must not evaluate the window limit.
attribute [local irreducible] maxWindow seg word

abbrev Gen := image.TcpGenerator
open TcpProof (phaseOf renoOf cubicOf windowOf)

theorem max_window : ∃ w, tcp.CUBIC_MAX_WINDOW_SCALED = ok w ∧ w.val = maxWindow := by
  have a : tcp.CUBIC_MAX_SEGMENTS.val = 2000000 := by simp only [tcp.CUBIC_MAX_SEGMENTS]; rfl
  have b : tcp.CUBIC_WINDOW_SCALE.val = seg := by simp only [tcp.CUBIC_WINDOW_SCALE]; exact seg_val.symm
  obtain ⟨w, hw, wv⟩ := success (U64.mul_spec (x := tcp.CUBIC_MAX_SEGMENTS) (y := tcp.CUBIC_WINDOW_SCALE) (by
    rw [a, b, seg_val, U64.max_eq]; norm_num))
  exact ⟨w, by rw [tcp.CUBIC_MAX_WINDOW_SCALED]; exact hw, by rw [wv, a, b]; exact maxWindow_val.symm⟩

theorem recovery_iff (p : tcp.TcpPhase) :
    (match p with | .SlowStart => ok false | .CongestionAvoidance => ok false | .FastRecovery => ok true : Result Bool) =
      ok (decide (phaseOf p = .recovery)) := by cases p <;> rfl

theorem recover_spec (c : Ctl) : ∃ r, tcp.TcpCongestionControl.recovery_high_sequence c = ok r ∧ r.val = (controlOf c).recover := by
  cases c <;> exact ⟨_, rfl, rfl⟩

theorem dup_spec (c : Ctl) : ∃ r, tcp.TcpCongestionControl.duplicate_acks c = ok r ∧ r.val = (controlOf c).dupAcks := by
  cases c <;> exact ⟨_, rfl, rfl⟩

theorem phase_spec (c : Ctl) : ∃ p, tcp.TcpCongestionControl.phase c = ok p ∧ phaseOf p = (controlOf c).phase := by
  cases c <;> exact ⟨_, rfl, rfl⟩

theorem sat_add_val (x y : U64) : (core.num.U64.saturating_add x y).val = sat (x.val + y.val) := by
  have m : UScalar.max .U64 = 2 ^ 64 - 1 := by simp [U64.max_eq]
  simp only [core.num.U64.saturating_add, UScalar.saturating_add, UScalar.val, BitVec.toNat_ofNat, UScalarTy.U64_numBits_eq, sat, word]
  rw [m, Nat.mod_eq_of_lt (by omega), Nat.min_comm]

theorem count_duplicate_spec (c : Ctl) : ∃ r, sack.count_duplicate c = ok r ∧ controlOf r = (controlOf c).countDup := by
  have one : (1#u64).val = 1 := rfl
  cases c <;> refine ⟨_, by simp only [sack.count_duplicate, lift, bind_ok]; rfl, ?_⟩ <;>
    simp [controlOf, Control.countDup, renoOf, cubicOf, one]

theorem countDup_ready {c : Control} (h : Ready c) : Ready c.countDup := by
  cases c with
  | reno s => exact h
  | dctcp s => exact h
  | cubic s =>
    have h : TcpProof.Admitted s := h
    exact { mss := h.mss, floor := h.floor, cwnd := h.cwnd, ssthresh := h.ssthresh, west := h.west, wmax := h.wmax, prior := h.prior }

theorem cuts_at_marks_spec (c : Ctl) (bytes edge : U64) (nxt : ℕ) (ece : Bool) :
    sack.cuts_at_marks c bytes edge ece = ok ((controlOf c).cutsAtMarks bytes.val edge.val nxt ece) := by
  cases c with
  | Reno s => rfl
  | Cubic s => rfl
  | Dctcp s w =>
    have zero : (0#u64).val = 0 := rfl
    simp only [sack.cuts_at_marks, controlOf, Control.cutsAtMarks, Dctcp.observe, windowOf, renoOf]
    by_cases a : w.window_end < edge
    · have a' : w.window_end.val < edge.val := a
      simp only [a, a', ↓reduceIte]
      by_cases r : s.recovery_high_sequence = 0#u64
      · have r' : s.recovery_high_sequence.val = 0 := by rw [r]; rfl
        by_cases m : w.bytes_marked > 0#u64
        · have m' : 0 < w.bytes_marked.val := m
          have t : 0 < sat (w.bytes_marked.val + if ece = true then bytes.val else 0) := by simp only [sat, word]; omega
          simp only [m, r, ↓reduceIte, t, decide_true, Bool.true_and, zero]
          cases s.phase <;> simp [phaseOf]
        · have m' : w.bytes_marked.val = 0 := by have : ¬ 0 < w.bytes_marked.val := m; omega
          cases ece with
          | false =>
            simp [m, m', sat]
          | true =>
            by_cases b : bytes > 0#u64
            · have b' : 0 < bytes.val := b
              have t : 0 < sat (w.bytes_marked.val + bytes.val) := by simp only [sat, word]; omega
              simp only [m, r, b, ↓reduceIte, t, decide_true, Bool.true_and, zero]
              cases s.phase <;> simp [phaseOf]
            · have b' : bytes.val = 0 := by have : ¬ 0 < bytes.val := b; omega
              simp [m, b, m', b', sat]
      · have r' : s.recovery_high_sequence.val ≠ 0 := fun e => r (UScalar.eq_of_val_eq (by rw [e]; rfl))
        simp only [r, ↓reduceIte]
        split_ifs <;> simp [r']
    · have a' : ¬ w.window_end.val < edge.val := a
      simp [a, a']

/-- The cut looks at no more than a window of octets. -/
theorem enter_min (c : Control) (flight high : ℕ) (cut : Bool) : c.enter (min flight c.window) high cut = c.enter flight high cut := by
  cases c <;> simp only [Control.enter, Control.enterReno, Control.enterCubic, Control.window, min_assoc, min_self]

/-- **Steps (4.1) and (4.2).** -/
theorem enter_recovery_spec (c : Ctl) (flight high : U64) (cut : Bool) (h : Ready (controlOf c)) :
    ∃ r, sack.enter_recovery c flight high cut = ok r ∧ controlOf r = (controlOf c).enter flight.val high.val cut := by
  obtain ⟨r, w, hr, rv⟩ := Controller.cut c flight 0#u64 h
  obtain ⟨W, hW, Wv⟩ := max_window
  cases c with
  | Reno s =>
    cases r with
    | Cubic _ => simp [controlOf, Control.enter, withWindow] at rv
    | Dctcp _ _ => simp [controlOf, Control.enter, withWindow] at rv
    | Reno q =>
      refine ⟨_, by simp only [sack.enter_recovery, hr, bind_ok, sack.own_threshold, sack.set_window,
        tcp.TcpCongestionControl.set_recovery_high_sequence]; rfl, ?_⟩
      simp only [controlOf, Control.enter, withWindow, Control.enterReno, renoOf, Control.reno.injEq, Reno.mk.injEq] at rv
      simp only [controlOf, Control.enter, Control.enterReno, renoOf, Control.reno.injEq, Reno.mk.injEq]
      simp only [rv, and_self]
  | Cubic s =>
    cases r with
    | Reno _ => simp [controlOf, Control.enter, withWindow] at rv
    | Dctcp _ _ => simp [controlOf, Control.enter, withWindow] at rv
    | Cubic q =>
      refine ⟨_, by simp only [sack.enter_recovery, hr, bind_ok, sack.own_threshold, sack.set_window, hW,
        tcp.TcpCongestionControl.set_recovery_high_sequence]; rfl, ?_⟩
      simp only [controlOf, Control.enter, withWindow, Control.enterCubic, Control.cubic.injEq] at rv
      simp only [controlOf, Control.enter, Control.enterCubic, Control.cubic.injEq]
      -- whatever the cut does to the other fields
      generalize (cubicOf s).reduce _ = t at rv ⊢
      simp only [cubicOf, Cubic.mk.injEq] at rv
      simp only [cubicOf, Cubic.mk.injEq, core.cmp.impls.OrdU64.min_val, Wv]
      simp only [rv, and_self]
  | Dctcp s w' =>
    cases cut with
    | true =>
      refine ⟨_, by simp only [sack.enter_recovery, ↓reduceIte]; rfl, ?_⟩
      simp [controlOf, Control.enter, renoOf, phaseOf]
    | false =>
      cases r with
      | Reno _ => simp [controlOf, Control.enter, withWindow] at rv
      | Cubic _ => simp [controlOf, Control.enter, withWindow] at rv
      | Dctcp q v =>
        refine ⟨_, by simp only [sack.enter_recovery, Bool.false_eq_true, ↓reduceIte, hr, bind_ok, sack.own_threshold, sack.set_window,
          tcp.TcpCongestionControl.set_recovery_high_sequence]; rfl, ?_⟩
        simp only [controlOf, Control.enter, withWindow, Control.enterReno, renoOf, Bool.false_eq_true, ↓reduceIte, Control.dctcp.injEq,
          Dctcp.State.mk.injEq, Reno.mk.injEq] at rv
        simp only [controlOf, Control.enter, Control.enterReno, renoOf, Bool.false_eq_true, ↓reduceIte, Control.dctcp.injEq,
          Dctcp.State.mk.injEq, Reno.mk.injEq]
        simp only [rv, and_self]

/-- **What this group knows about the threshold of CUBIC**, for any number of bytes. -/
theorem threshold_bounds (x : ℕ) : 2 * seg ≤ max (min x maxWindow * 7 / 10) (2 * seg) ∧ max (min x maxWindow * 7 / 10) (2 * seg) ≤ maxWindow := by
  have a := seg_val
  have b : maxWindow = 2000000000000000 := by rw [maxWindow_val, seg_val]
  rw [a, b]
  constructor
  · exact le_max_right _ _
  · exact max_le (by omega) (by norm_num)

theorem enter_ready {c : Control} (h : Ready c) (flight high : ℕ) (cut : Bool) : Ready (c.enter flight high cut) := by
  cases c with
  | reno s => exact h
  | dctcp s => cases cut <;> exact h
  | cubic s =>
    -- With the fields as variables, no comparison of whole states evaluates the window limit.
    obtain ⟨smss, cwnd, ssthresh, phase, dupacks, recover, wmax, prior, west, epoch, srtt, k⟩ := s
    have h : TcpProof.Admitted _ := h
    have h1 : 0 < smss := h.mss
    have h2 : seg ≤ cwnd := h.floor
    have h3 : cwnd ≤ maxWindow := h.cwnd
    have t := threshold_bounds (toSeg (min flight (Control.cubic ⟨smss, cwnd, ssthresh, phase, dupacks, recover, wmax, prior, west, epoch, srtt, k⟩).window) smss)
    have two : seg ≤ 2 * seg := Nat.le_mul_of_pos_left _ (by norm_num)
    have low := le_min (two.trans t.1) (h2.trans h3)
    have cut' : (if cwnd < wmax then cwnd * 17 / 20 else cwnd) ≤ maxWindow := by
      split
      · exact (Nat.div_le_of_le_mul (by omega)).trans h3
      · exact h3
    exact TcpProof.Admitted.mk h1 low (min_le_right _ _) t.2 (Nat.zero_le _) cut' h3

/-- How a timeout chooses the threshold. -/
def choice : sack.Threshold → ℕ → ℕ → ℕ
  | .Set => fun _ new => new
  | .Lower => fun present new => min present new
  | .Hold => fun present _ => present

theorem own_threshold_spec (c : Ctl) : ∃ t, sack.own_threshold c = ok t ∧ t.val = (controlOf c).limit := by
  cases c <;> exact ⟨_, rfl, rfl⟩

theorem set_threshold_spec (c : Ctl) (t : U64) : ∃ r, sack.set_threshold c t = ok r ∧ controlOf r = (controlOf c).withLimit t.val := by
  cases c <;> exact ⟨_, rfl, rfl⟩

/-- A threshold of the old or of the new state is accepted. -/
theorem withLimit_ready (c : Control) (f k : ℕ) {t : ℕ} (old : Ready c) (new : Ready (c.timeout f k fun _ new => new))
    (le : t ≤ max c.limit (c.timeout f k fun _ new => new).limit) : Ready ((c.timeout f k fun _ new => new).withLimit t) := by
  cases c with
  | reno s => exact new
  | dctcp s => exact new
  | cubic s =>
    have o : TcpProof.Admitted s := old
    simp only [Control.timeout] at new le ⊢
    generalize ({ s with phase := Control.leaveRecovery s.phase } : Cubic).timeout f k = r at new le ⊢
    obtain ⟨a, b, c, d, e, g, h, i, j, l, m, n⟩ := r
    have n : TcpProof.Admitted _ := new
    exact TcpProof.Admitted.mk n.mss n.floor n.cwnd (le.trans (max_le o.ssthresh n.ssthresh)) n.west n.wmax n.prior

/-- **The controller at a timeout.** Apply the SACK threshold selector to the shared TCP timeout. -/
theorem expire_spec (c : Ctl) (flight high : U64) (t : sack.Threshold) (h : Ready (controlOf c)) :
    ∃ r, sack.expire c flight high t = ok r ∧ controlOf r = (controlOf c).timeout flight.val high.val (choice t) ∧ Ready (controlOf r) := by
  obtain ⟨left, r, r', hl, hr, hr', rv, ready⟩ := Controller.expire c flight 0#u64 high h
  obtain ⟨old, ho, ov⟩ := own_threshold_spec c
  obtain ⟨new, hn, nv⟩ := own_threshold_spec r'
  have accepted : ∀ x : ℕ, x ≤ max old.val new.val → Ready ((controlOf r').withLimit x) := by
    intro x le
    rw [ov, nv, rv] at le
    rw [rv] at ready ⊢
    exact withLimit_ready _ _ _ h ready le
  cases t with
  | Set =>
    obtain ⟨q, hq, qv⟩ := set_threshold_spec r' new
    refine ⟨q, by simp only [sack.expire, ho, hl, hr, hr', hn, bind_ok]; exact hq, ?_, qv ▸ accepted _ (by simp)⟩
    rw [Sender.timeout_choice, ← rv, qv, nv]; rfl
  | Lower =>
    obtain ⟨q, hq, qv⟩ := set_threshold_spec r' (core.cmp.impls.OrdU64.min old new)
    refine ⟨q, by simp only [sack.expire, ho, hl, hr, hr', hn, bind_ok]; exact hq, ?_, qv ▸ accepted _ (by simp [core.cmp.impls.OrdU64.min_val])⟩
    rw [Sender.timeout_choice, ← rv, qv, core.cmp.impls.OrdU64.min_val, ov, nv]; rfl
  | Hold =>
    obtain ⟨q, hq, qv⟩ := set_threshold_spec r' old
    refine ⟨q, by simp only [sack.expire, ho, hl, hr, hr', hn, bind_ok]; exact hq, ?_, qv ▸ accepted _ (by simp)⟩
    rw [Sender.timeout_choice, ← rv, qv, ov]; rfl

/-- **A partial ACK:** the controller takes the ACK, and the window is put back. -/
theorem partial_spec (c : Ctl) (acked now sample flight ack : U64) (ece : Bool) (h : Ready (controlOf c))
    (rec : (controlOf c).phase = .recovery) (below : ack.val < (controlOf c).recover) (sent : ack.val + (flight.val - acked.val) ≤ word) :
    ∃ r q w, tcp.TcpCongestionControl.on_ack c acked now sample flight ack ece = ok r ∧ sack.own_window c = ok w ∧
      sack.set_window r w = ok q ∧
      controlOf q = (controlOf c).partialAck acked.val ack.val (ack.val + (flight.val - acked.val)) sample.val ece ∧ Ready (controlOf q) := by
  obtain ⟨r, hr, rv, ready⟩ := Controller.grow c acked now sample flight ack ece h
  have st : sat (ack.val + (flight.val - acked.val)) = ack.val + (flight.val - acked.val) := by simp only [sat]; omega
  rw [st] at rv
  cases c with
  | Reno s =>
    have full' : ¬ full (renoOf s).recover ack.val := fun f => by have := f.2; simp only [controlOf, Control.recover] at below; omega
    have pass : passed (renoOf s).recover ack.val = (renoOf s).recover := by
      simp only [controlOf, Control.recover] at below; unfold passed; rw [ite_eq_right (by omega)]
    simp only [controlOf, Control.phase] at rec
    cases r with
    | Cubic _ => simp [controlOf, Control.newAck] at rv
    | Dctcp _ _ => simp [controlOf, Control.newAck] at rv
    | Reno q =>
      refine ⟨_, _, _, hr, rfl, rfl, ?_, ready⟩
      simp only [controlOf, Control.newAck, Reno.newAck, rec, full', ↓reduceIte, pass, Control.reno.injEq] at rv
      simp only [renoOf, Reno.mk.injEq] at rv rec
      simp only [controlOf, Control.partialAck, renoOf, Control.reno.injEq, Reno.mk.injEq]
      simp only [rv, rec, and_self]
  | Cubic s =>
    have full' : ¬ full (cubicOf s).recover ack.val := fun f => by have := f.2; simp only [controlOf, Control.recover] at below; omega
    have pass : passed (cubicOf s).recover ack.val = (cubicOf s).recover := by
      simp only [controlOf, Control.recover] at below; unfold passed; rw [ite_eq_right (by omega)]
    simp only [controlOf, Control.phase] at rec
    cases r with
    | Reno _ => simp [controlOf, Control.newAck] at rv
    | Dctcp _ _ => simp [controlOf, Control.newAck] at rv
    | Cubic q =>
      refine ⟨_, _, _, hr, rfl, rfl, ?_, ?_⟩
      · simp only [controlOf, Control.newAck, Cubic.newAck, rec, full', ↓reduceIte, pass, Control.cubic.injEq] at rv
        simp only [cubicOf, Cubic.mk.injEq] at rv rec
        simp only [controlOf, Control.partialAck, cubicOf, Control.cubic.injEq, Cubic.mk.injEq]
        simp only [rv, rec, and_self]
      · have h : TcpProof.Admitted (cubicOf s) := h
        have ready : TcpProof.Admitted (cubicOf q) := ready
        exact { ready with floor := h.floor, cwnd := h.cwnd }
  | Dctcp s w =>
    have full' : ¬ full (renoOf s).recover ack.val := fun f => by have := f.2; simp only [controlOf, Control.recover] at below; omega
    have pass : passed (renoOf s).recover ack.val = (renoOf s).recover := by
      simp only [controlOf, Control.recover] at below; unfold passed; rw [ite_eq_right (by omega)]
    simp only [controlOf, Control.phase] at rec
    cases r with
    | Reno _ => simp [controlOf, Control.newAck] at rv
    | Cubic _ => simp [controlOf, Control.newAck] at rv
    | Dctcp q v =>
      refine ⟨_, _, _, hr, rfl, rfl, ?_, ready⟩
      simp only [controlOf, Control.newAck, Dctcp.progress, rec, ne_eq, not_true_eq_false, and_false, ↓reduceIte, Reno.newAck, full', pass,
        Control.dctcp.injEq, Dctcp.State.mk.injEq] at rv
      obtain ⟨rv, vv⟩ := rv
      simp only [renoOf, Reno.mk.injEq] at rv rec
      simp only [controlOf, Control.partialAck, renoOf, Control.dctcp.injEq, Dctcp.State.mk.injEq, Reno.mk.injEq, vv, and_true]
      simp only [rv, rec, and_self]

end SackProof
