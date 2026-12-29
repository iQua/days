import Proof.Tcp.Control

/-! Every controller event keeps the state inside validation's admitted domain, so the
refinement theorems apply to every event of a run, not only the first after validation. -/

namespace TcpProof

open TcpSpec


theorem growAt_admitted {e : Cubic} (h : Admitted e) (now a : ℕ) :
    Admitted (growAt e now a) := by
  obtain ⟨m, f, c, t, w, x, p⟩ := h
  have win := seg_le_max
  refine ⟨m, ?_, ?_, t, min_le_left _ _, x, p⟩ <;> dsimp only [growAt] <;> split_ifs
  all_goals first
    | exact le_trans f (le_max_left _ _)
    | exact le_min win (le_trans f (Nat.le_add_right _ _))
    | exact max_le c (min_le_left _ _)
    | exact min_le_left _ _

theorem grow_admitted {s : Cubic} (h : Admitted s) (now a : ℕ) : Admitted (s.grow now a) := by
  rw [grow_at]
  apply growAt_admitted
  split_ifs
  · exact start_admitted h now
  · exact h

theorem admitted_recover {y : Cubic} (h : Admitted y) (v : ℕ) :
    Admitted { y with recover := v } := by
  obtain ⟨m, f, c, t, w, x, p⟩ := h; exact ⟨m, f, c, t, w, x, p⟩

/-- `Cubic.newAck` before its recovery-point update. -/
def ackCore (s : Cubic) (acked now rtt ack : ℕ) : Cubic :=
  let s0 := { s with dupacks := 0, srtt := smooth s.srtt rtt }
  let a := toSeg acked s.smss
  match s.phase with
  | .slowStart =>
      let w := min (s.cwnd + min a seg) maxWindow
      if s.ssthresh ≤ w then ({ s0 with cwnd := w, phase := .avoidance }).start now
      else { s0 with cwnd := w }
  | .avoidance => s0.grow now a
  | .recovery =>
      if full s.recover ack then
        ({ s0 with cwnd := max seg (min s.ssthresh maxWindow), phase := .avoidance }).start now
      else { s0 with cwnd := deflate s.cwnd a seg }

theorem newAck_core (s : Cubic) (acked now rtt ack : ℕ) :
    s.newAck acked now rtt ack =
      { ackCore s acked now rtt ack with
        recover := passed (ackCore s acked now rtt ack).recover ack } := rfl

private theorem deflate_bounds {w a g : ℕ} (hw : w ≤ maxWindow) (hg : g ≤ maxWindow) :
    g ≤ deflate w a g ∧ deflate w a g ≤ maxWindow := by
  unfold deflate
  refine ⟨le_max_left _ _, max_le hg ?_⟩
  split_ifs <;> exact le_trans (Nat.sub_le _ _) hw

theorem ackCore_admitted {s : Cubic} (h : Admitted s) (a n r k : ℕ) :
    Admitted (ackCore s a n r k) := by
  have win := seg_le_max
  obtain ⟨m, f, c, t, w, x, p⟩ := h
  have base : Admitted { s with dupacks := 0, srtt := smooth s.srtt r } := ⟨m, f, c, t, w, x, p⟩
  unfold ackCore
  split
  · dsimp only
    have lo : seg ≤ min (s.cwnd + min (toSeg a s.smss) seg) maxWindow :=
      le_min (le_trans f (Nat.le_add_right _ _)) win
    have hi : min (s.cwnd + min (toSeg a s.smss) seg) maxWindow ≤ maxWindow := min_le_right _ _
    split_ifs
    · apply start_admitted; exact ⟨m, lo, hi, t, w, x, p⟩
    · exact ⟨m, lo, hi, t, w, x, p⟩
  · exact grow_admitted base n _
  · dsimp only
    split_ifs
    · apply start_admitted; exact ⟨m, le_max_left _ _, max_le win (min_le_right _ _), t, w, x, p⟩
    · obtain ⟨lo, hi⟩ := deflate_bounds (a := toSeg a s.smss) c win
      exact ⟨m, lo, hi, t, w, x, p⟩

theorem cubic_newAck_admitted {s : Cubic} (h : Admitted s) (a n r k : ℕ) :
    Admitted (s.newAck a n r k) := by
  rw [newAck_core]; exact admitted_recover (ackCore_admitted h a n r k) _

private theorem threshold_bounds (s : Cubic) (f : ℕ) :
    2 * seg ≤ s.threshold f ∧ s.threshold f ≤ maxWindow := by
  unfold Cubic.threshold
  refine ⟨le_max_right _ _, max_le ?_ (by simp [seg, maxWindow])⟩
  calc min (toSeg f s.smss) maxWindow * 7 / 10 ≤ min (toSeg f s.smss) maxWindow :=
        Nat.div_le_of_le_mul (by omega)
    _ ≤ maxWindow := min_le_right _ _

private theorem peak_le {c w : ℕ} (hc : c ≤ maxWindow) :
    (if c < w then c * 17 / 20 else c) ≤ maxWindow := by
  split_ifs
  · exact le_trans (Nat.div_le_of_le_mul (by omega)) hc
  · exact hc

/-- The kernel evaluates `2 ^ 64 - 1` slowly; proofs about states with no epoch rewrite it. -/
private theorem word_lit : word = 18446744073709551615 := by unfold word; norm_num

theorem cubic_dupAck_admitted {s : Cubic} (h : Admitted s) (f hi : ℕ) :
    Admitted (s.dupAck f hi).1 := by
  have win := seg_le_max
  obtain ⟨m, fl, c, t, w, x, p⟩ := h
  obtain ⟨tlo, thi⟩ := threshold_bounds s (lossFlight f s.cwnd s.windowBytes)
  by_cases hr : s.phase = .recovery
  · simp only [Cubic.dupAck, hr, ↓reduceIte]
    exact ⟨m, le_min (le_trans fl (Nat.le_add_right _ _)) win, min_le_right _ _, t, w, x, p⟩
  · by_cases g : sat (s.dupacks + 1) = 3 ∧ s.recover = 0
    · simp only [Cubic.dupAck, hr, g, ↓reduceIte, Cubic.reduce, and_self, word_lit]
      exact ⟨m, le_min (by omega) win, min_le_right _ _, thi, Nat.zero_le _, peak_le c, c⟩
    · simp only [Cubic.dupAck, hr, g, ↓reduceIte]
      exact ⟨m, fl, c, t, w, x, p⟩

theorem cubic_timeout_admitted {s : Cubic} (h : Admitted s) (f hi : ℕ) :
    Admitted (s.timeout f hi) := by
  obtain ⟨m, fl, c, t, w, x, p⟩ := h
  refine ⟨m, Nat.le_refl _, seg_le_max, ?_, Nat.zero_le _, Nat.zero_le _, ?_⟩
  · simp only [Cubic.timeout, timeoutWindows]
    split_ifs <;> first | exact le_trans (min_le_left _ _) t | exact t | exact (threshold_bounds s _).2
  · simp only [Cubic.timeout, timeoutWindows]
    split_ifs <;> assumption

/-! ### The fields validation checks beside the windows -/

theorem passed_le (r k : ℕ) : passed r k ≤ r := by unfold passed; split_ifs <;> omega

/-- `Reno.newAck` before its recovery-point update. -/
def renoCore (s : Reno) (acked ack : ℕ) : Reno :=
  let s0 := { s with dupacks := 0 }
  match s.phase with
  | .slowStart =>
      let w := sat (s.cwnd + min s.smss acked)
      if s.ssthresh ≤ w then { s0 with cwnd := s.ssthresh, phase := .avoidance, counted := 0 }
      else { s0 with cwnd := w }
  | .avoidance =>
      let r := count s.smss s.cwnd (sat (s.counted + acked))
      { s0 with cwnd := r.1, counted := r.2 }
  | .recovery =>
      if full s.recover ack then
        { s0 with cwnd := max s.ssthresh s.smss, phase := .avoidance, counted := 0 }
      else { s0 with cwnd := deflate s.cwnd acked s.smss }

theorem reno_newAck_core (s : Reno) (acked ack : ℕ) :
    s.newAck acked ack =
      { renoCore s acked ack with recover := passed (renoCore s acked ack).recover ack } := rfl

theorem renoCore_fields (s : Reno) (a k : ℕ) :
    (renoCore s a k).smss = s.smss ∧ (renoCore s a k).recover = s.recover ∧
      ((renoCore s a k).phase = .recovery → s.phase = .recovery) := by
  unfold renoCore
  split <;> dsimp only <;> (try split_ifs) <;> simp_all

theorem ackCore_fields (s : Cubic) (a n r k : ℕ) :
    (ackCore s a n r k).smss = s.smss ∧ (ackCore s a n r k).recover = s.recover ∧
      ((ackCore s a n r k).phase = .recovery → s.phase = .recovery) := by
  unfold ackCore
  split <;> dsimp only <;> (try split_ifs) <;> simp_all [Cubic.start, Cubic.grow]
  split_ifs <;> simp_all

/-- The controller's SMSS, phase and recovery point. -/
def Control.smss : Control → ℕ
  | .reno s => s.smss
  | .cubic s => s.smss
  | .dctcp s => s.reno.smss

def Control.phase : Control → Phase
  | .reno s => s.phase
  | .cubic s => s.phase
  | .dctcp s => s.reno.phase

def Control.recover : Control → ℕ
  | .reno s => s.recover
  | .cubic s => s.recover
  | .dctcp s => s.reno.recover

/-- **A new ACK clears the recovery point if it is beyond it, and leaves it otherwise.** The rule for sending again
(`TcpHost.again`) reads the point after the controller took the ACK. -/
theorem Control.newAck_recover (c : Control) (a n r f k : ℕ) (ece : Bool) :
    (c.newAck a n r f k ece).recover = passed c.recover k := by
  cases c with
  | reno s => exact reno_ack_recover ..
  | cubic s => exact cubic_ack_recover ..
  | dctcp s => exact dctcp_progress_recover ..

/-- Validation's whole controller domain for a sender with MSS `mss` whose next sequence to
send is `nxt` (`validate.rs`, the TCP generator checks): the admitted windows, the sender's
MSS, and a recovery point within the sent bytes, in every phase. -/
def Control.Valid (c : Control) (mss nxt : ℕ) : Prop :=
  c.Admitted ∧ c.smss = mss ∧ c.recover ≤ nxt

theorem Control.valid_mono {c : Control} {mss n n' : ℕ} (h : c.Valid mss n) (le : n ≤ n') :
    c.Valid mss n' :=
  ⟨h.1, h.2.1, le_trans h.2.2 le⟩

/-- A new cumulative ACK keeps the controller valid. -/
theorem Control.newAck_valid {c : Control} {mss nxt : ℕ} (h : c.Valid mss nxt)
    (a n r f k : ℕ) (ece : Bool) : (c.newAck a n r f k ece).Valid mss nxt := by
  obtain ⟨adm, hm, hr⟩ := h
  suffices part : (c.newAck a n r f k ece).Admitted ∧ (c.newAck a n r f k ece).smss = c.smss from
    ⟨part.1, part.2.trans hm, by rw [Control.newAck_recover]; exact (passed_le _ _).trans hr⟩
  cases c with
  | reno s =>
    have sm := (renoCore_fields s a k).1
    simp only [Control.newAck, Control.Admitted, Control.smss, reno_newAck_core] at *
    exact ⟨by rw [sm]; exact adm, sm⟩
  | cubic s =>
    refine ⟨cubic_newAck_admitted adm a n r k, ?_⟩
    simp only [Control.newAck, Control.smss, newAck_core]
    exact (ackCore_fields s a n r k).1
  | dctcp s =>
    have sm := (renoCore_fields s.reno a k).1
    have alpha := dctcp_alpha (w := s.window) adm.2 a k (sat (k + (f - a))) ece
    simp only [Control.newAck, Control.Admitted, Control.smss, Dctcp.progress, reno_newAck_core] at *
    split_ifs
    iterate 2 exact ⟨⟨adm.1, alpha⟩, rfl⟩
    exact ⟨⟨by rw [sm]; exact adm.1, alpha⟩, sm⟩

/-- A duplicate ACK, with the sender's next sequence as the recovery point, keeps it valid. -/
theorem Control.dupAck_valid {c : Control} {mss nxt : ℕ} (h : c.Valid mss nxt)
    (f hi : ℕ) (hh : hi ≤ nxt) : (c.dupAck f hi).1.Valid mss nxt := by
  obtain ⟨adm, hm, hr⟩ := h
  cases c with
  | reno s =>
    simp only [Control.dupAck, Control.Valid, Control.Admitted, Control.smss, Control.recover,
      Reno.dupAck] at *
    split_ifs
    exacts [⟨adm, hm, hr⟩, ⟨adm, hm, hh⟩, ⟨adm, hm, hr⟩]
  | cubic s =>
    refine ⟨cubic_dupAck_admitted adm f hi, ?_⟩
    simp only [Control.dupAck, Control.smss, Control.recover, Cubic.dupAck, Cubic.reduce, word_lit] at *
    split_ifs <;> first | exact ⟨hm, hr⟩ | exact ⟨hm, hh⟩
  | dctcp s =>
    simp only [Control.dupAck, Control.Valid, Control.Admitted, Control.smss, Control.recover,
      Dctcp.duplicate, Reno.dupAck] at *
    split_ifs
    exacts [⟨adm, hm, hr⟩, ⟨adm, hm, hh⟩, ⟨adm, hm, hr⟩]

/-- A timeout, with the sender's next sequence as the recovery point, keeps it valid. -/
theorem Control.timeout_valid {c : Control} {mss nxt : ℕ} (h : c.Valid mss nxt)
    (f hi : ℕ) (hh : hi ≤ nxt) : (c.timeout f hi).Valid mss nxt := by
  obtain ⟨adm, hm, -⟩ := h
  cases c with
  | reno s => exact ⟨adm, hm, hh⟩
  | cubic s =>
    refine ⟨cubic_timeout_admitted adm f hi, ?_⟩
    simp only [Control.timeout, Control.smss, Control.recover, Cubic.timeout, word_lit] at *
    exact ⟨hm, hh⟩
  | dctcp s => exact ⟨adm, hm, hh⟩

theorem dctcp_initial_valid (m nxt : ℕ) (hm : 0 < m) :
    (Control.dctcp (Dctcp.initial m)).Valid m nxt :=
  ⟨⟨hm, le_rfl⟩, rfl, Nat.zero_le _⟩

/-- Both loss-based constructors are valid for every positive MSS. -/
theorem initial_valid (m nxt : ℕ) (hm : 0 < m) :
    (Control.reno (Reno.initial m)).Valid m nxt ∧ (Control.cubic (Cubic.initial m)).Valid m nxt := by
  refine ⟨⟨hm, rfl, Nat.zero_le _⟩, ⟨⟨hm, le_refl _, seg_le_max, ?_, Nat.zero_le _, Nat.zero_le _,
    Nat.zero_le _⟩, rfl, Nat.zero_le _⟩⟩
  show toSeg initialSsthresh m ≤ maxWindow
  unfold toSeg sat
  calc min (initialSsthresh * seg / m) word ≤ initialSsthresh * seg / m := min_le_left _ _
    _ ≤ initialSsthresh * seg := Nat.div_le_self _ _
    _ ≤ maxWindow := by simp [initialSsthresh, seg, maxWindow]

/-! ### The shipped controller stays valid -/

open Aeneas Aeneas.Std Result RustTime in
/-- Every new ACK the shipped controller takes from a valid state leaves it valid. -/
theorem new_ack_valid {mss nxt : ℕ} (c : tcp.TcpCongestionControl) (acked now rtt flight ack : U64) (ece : Bool)
    (h : (controlOf c).Valid mss nxt) :
    ∃ r, c.on_ack acked now rtt flight ack ece = ok r ∧ (controlOf r).Valid mss nxt := by
  obtain ⟨r, hr, rv⟩ := new_ack_refines c acked now rtt flight ack ece h.1
  exact ⟨r, hr, rv ▸ Control.newAck_valid h _ _ _ _ _ _⟩

open Aeneas Aeneas.Std Result RustTime in
/-- A duplicate ACK with the sender's next sequence as `high`, as the handler supplies it. -/
theorem dup_ack_valid {mss nxt : ℕ} (c : tcp.TcpCongestionControl) (flight now high : U64)
    (h : (controlOf c).Valid mss nxt) (hh : high.val ≤ nxt) :
    ∃ b r r', c.on_duplicate_ack flight now = ok (b, r) ∧
      (if b then r.set_recovery_high_sequence high else ok r) = ok r' ∧
      (controlOf r').Valid mss nxt := by
  obtain ⟨b, r, r', hr, hr', rv⟩ := dup_ack_refines c flight now high h.1
  refine ⟨b, r, r', hr, hr', ?_⟩
  have := Control.dupAck_valid h flight.val high.val hh
  rw [← rv] at this; exact this

open Aeneas Aeneas.Std Result RustTime in
/-- A timeout followed by the recovery-point write. -/
theorem timeout_valid {mss nxt : ℕ} (c : tcp.TcpCongestionControl) (flight now high : U64)
    (h : (controlOf c).Valid mss nxt) (hh : high.val ≤ nxt) :
    ∃ r r', c.on_timeout flight now high = ok r ∧ r.set_recovery_high_sequence high = ok r' ∧
      (controlOf r').Valid mss nxt := by
  obtain ⟨r, r', hr, hr', rv⟩ := timeout_refines c flight now high h.1
  exact ⟨r, r', hr, hr', rv ▸ Control.timeout_valid h _ _ hh⟩

end TcpProof
