import Proof.Tcp.Replay

namespace TcpProof

open Aeneas Aeneas.Std Result RustTcp RustTcp.tcp LeanGuard.Shared
open LeanGuard.Days.TcpEventLog

/-- The timestamp-free public method at tcp.rs:313–318. The record
    updates specify every field, including inputs outside recovery. -/
theorem recovery_exit_reno (s : TcpReno) :
    ∃ w, (TcpCongestionControl.Reno s).on_recovery_exit = ok (.Reno {s with
      cwnd_bytes := w, phase := .CongestionAvoidance, duplicate_acks := 0#u64,
      ca_credit := 0#u64}) ∧ w.val = max s.ssthresh_bytes.val s.mss_bytes.val := by
  refine ⟨core.cmp.impls.OrdU64.max s.ssthresh_bytes s.mss_bytes, ?_, ?_⟩
  · simp only [TcpCongestionControl.on_recovery_exit, TcpReno.on_recovery_exit, lift, bind_ok]
  · rw [core.cmp.impls.OrdU64.max_val]

theorem recovery_exit_cubic (s : TcpCubic) :
    ∃ w, (TcpCongestionControl.Cubic s).on_recovery_exit = ok (.Cubic {s with
      cwnd_scaled := w, phase := .CongestionAvoidance, duplicate_acks := 0#u64}) ∧
      w.val = min maxCubicWindow (max scale s.ssthresh_scaled.val) := by
  obtain ⟨w, run, value⟩ := cubic_exit s
  exact ⟨w, by simp only [TcpCongestionControl.on_recovery_exit, run, bind_ok], value⟩

theorem recovery_exit_idempotent (s : TcpCongestionControl) :
    ∃ x, s.on_recovery_exit = ok x ∧ x.on_recovery_exit = ok x ∧
      mss x = mss s ∧ algorithm x = algorithm s ∧
      (view x).phase = .congestionAvoidance ∧ (view x).duplicateAcks = 0 ∧
      (view x).recoveryHigh = (view s).recoveryHigh := by
  cases s with
  | Reno s =>
    obtain ⟨w, run, value⟩ := recovery_exit_reno s
    refine ⟨_, run, ?_, rfl, rfl, rfl, rfl, rfl⟩
    obtain ⟨v, again, value'⟩ := recovery_exit_reno {s with
      cwnd_bytes := w, phase := .CongestionAvoidance, duplicate_acks := 0#u64,
      ca_credit := 0#u64}
    have eq : v = w := by rw [UScalar.eq_equiv]; exact value'.trans value.symm
    subst v
    exact again
  | Cubic s =>
    obtain ⟨w, run, value⟩ := recovery_exit_cubic s
    refine ⟨_, run, ?_, rfl, rfl, rfl, rfl, rfl⟩
    obtain ⟨v, again, value'⟩ := recovery_exit_cubic {s with
      cwnd_scaled := w, phase := .CongestionAvoidance, duplicate_acks := 0#u64}
    have eq : v = w := by rw [UScalar.eq_equiv]; exact value'.trans value.symm
    subst v
    exact again

theorem recovery_exit_preserves (s : TcpCongestionControl) (h : Valid s) :
    ∃ x, s.on_recovery_exit = ok x ∧ Valid x ∧
      ((view s).phase = .fastRecovery →
        (view x).cwndBytes = (view s).ssthreshBytes ∧
        (view x).cwndScaled = (view s).ssthreshScaled) := by
  cases s with
  | Reno s =>
    obtain ⟨pos, bound⟩ := h
    obtain ⟨w, run, value⟩ := recovery_exit_reno s
    refine ⟨_, run, ⟨pos, by simp [RenoBound]⟩, ?_⟩
    intro recovery
    have fast : s.phase = .FastRecovery := by
      cases hs : s.phase <;> simp [view, reno, hs, phase] at recovery ⊢
    rw [max_eq_left (bound fast)] at value
    simp only [view, reno, value, and_self]
  | Cubic s =>
    obtain ⟨pos, profile⟩ := h
    obtain ⟨w, run, value⟩ := recovery_exit_cubic s
    have lo : scale ≤ w.val := by rw [value]; exact le_min (by decide) (le_max_left _ _)
    have hi : w.val ≤ maxCubicWindow := by rw [value]; exact min_le_left _ _
    refine ⟨_, run, ⟨pos, lo, hi, profile.threshold, profile.peak, profile.last,
      profile.estimate, by simp [cubic, phase]⟩, ?_⟩
    intro recovery
    have lower : scale ≤ s.ssthresh_scaled.val := profile.recovery recovery
    have upper : s.ssthresh_scaled.val ≤ maxCubicWindow := profile.threshold
    rw [max_eq_right lower, min_eq_right upper] at value
    simp only [view, cubic, value, and_self]

/-- LeanGuard models the exit inside a full ACK. For Reno the remaining
    operation is onProgress, which may also clear the recovery high. -/
theorem recovery_exit_reno_iff (r : Row) (s : TcpReno) (n now sample flight ack : U64)
    (fast : s.phase = .FastRecovery) (full : fullAck (reno s) ack.val = true) :
    ∃ x, (TcpCongestionControl.Reno s).on_recovery_exit = ok (.Reno x) ∧
      (renoExpected (newRow r (.Reno s) n now sample flight ack) =
        .ok (onProgress (reno x) ack.val) ↔ s.mss_bytes.val ≤ s.ssthresh_bytes.val) := by
  obtain ⟨w, run, value⟩ := recovery_exit_reno s
  refine ⟨_, run, ?_⟩
  have tag : (reno s).phase = .fastRecovery := by simp [reno, fast, phase]
  simp only [renoExpected, newRow, requireSome, pure_bind, mss, view, tag, full, ite_true]
  constructor
  · intro fit
    have equal : s.ssthresh_bytes.val = w.val := congrArg Snapshot.cwndBytes (Except.ok.inj fit)
    omega
  · intro bound
    rw [max_eq_left bound] at value
    simp only [onProgress, reno, value]
    rfl

private theorem accept_epoch (line : Nat) (run : Except String Snapshot)
    (after : Snapshot) (message : String) :
    (do let out ← run
        require line (after = out) message) = .ok () ↔ run = .ok after := by
  cases run with
  | error err => exact iff_of_false (fun h => by cases h) (fun h => by cases h)
  | ok out =>
    change require line (after = out) message = .ok () ↔ Except.ok out = Except.ok after
    rw [RoceProof.require_last_iff, decide_eq_true_eq, Except.ok.injEq, eq_comm]

/-- The CUBIC full-ACK branch also updates RTT and starts a timestamped
    epoch. The iff isolates exactly when the clamp leaves its window alone. -/
theorem recovery_exit_cubic_iff (r : Row) (s : TcpCubic) (n now sample flight ack : U64)
    (fast : s.phase = .FastRecovery) (full : fullAck (cubic s) ack.val = true) :
    let row := newRow r (.Cubic s) n now sample flight ack
    ∃ x, (TcpCongestionControl.Cubic s).on_recovery_exit = ok (.Cubic x) ∧
      (x.cwnd_scaled = s.ssthresh_scaled ↔
        scale ≤ s.ssthresh_scaled.val ∧ s.ssthresh_scaled.val ≤ maxCubicWindow) ∧
      (x.cwnd_scaled = s.ssthresh_scaled →
        (checkCubic row = .ok () ↔ 0 < n.val ∧ 0 < sample.val ∧
          startCubicEpoch row {(onProgress (cubic x) ack.val) with
            srttNs := updatedSrtt (cubic x).srttNs sample.val} = .ok r.after)) := by
  intro row
  obtain ⟨w, run, value⟩ := recovery_exit_cubic s
  refine ⟨_, run, ?_, ?_⟩
  · change w = s.ssthresh_scaled ↔ _
    rw [UScalar.eq_equiv, value]
    have : scale ≤ maxCubicWindow := by decide
    omega
  · intro same
    change w = s.ssthresh_scaled at same
    subst w
    have tag : (cubic s).phase = .fastRecovery := by simp [cubic, fast, phase]
    simp only [row, checkCubic, newRow, requireSome, pure_bind, view, mss, tag, full, ite_true,
      RoceProof.require_iff, Bool.and_eq_true, decide_eq_true_eq, and_assoc, accept_epoch]
    rfl

/-- The ACK work left after the explicit exit. The original CUBIC epoch
    check reads the proposed K and checks both cube-root inequalities. -/
def finishRecovery (row : Row) (sample ack : U64) (x : TcpCongestionControl) :
    Except String Snapshot :=
  let b := onProgress (view x) ack.val
  match algorithm x with
  | .reno => .ok b
  | .cubic => startCubicEpoch row {b with srttNs := updatedSrtt b.srttNs sample.val}

private theorem finish_iff (r : Row) (s x : TcpCongestionControl) (n now sample flight ack : U64)
    (valid : Valid s) (fast : (view s).phase = .fastRecovery)
    (full : fullAck (view s) ack.val = true) (exit : s.on_recovery_exit = ok x)
    (positive : 0 < n.val ∧ 0 < sample.val) :
    let row := newRow r s n now sample flight ack
    transition row ↔ finishRecovery row sample ack x = .ok row.after := by
  cases s with
  | Reno s =>
    have tag : s.phase = .FastRecovery := by
      cases hs : s.phase <;> simp [view, reno, hs, phase] at fast ⊢
    obtain ⟨y, run, result⟩ := recovery_exit_reno_iff r s n now sample flight ack tag full
    rw [run, ok.injEq] at exit
    subst x
    have eq := result.mpr (valid.2 tag)
    intro row
    change renoExpected row = .ok r.after ↔ _
    rw [show renoExpected row = _ from eq]
    rfl
  | Cubic s =>
    have tag : s.phase = .FastRecovery := by
      cases hs : s.phase <;> simp [view, cubic, hs, phase] at fast ⊢
    obtain ⟨y, run, bound, result⟩ := recovery_exit_cubic_iff r s n now sample flight ack tag full
    rw [run, ok.injEq] at exit
    subst x
    have eq := result (bound.mpr ⟨valid.2.recovery fast, valid.2.threshold⟩)
    exact eq.trans ((and_iff_right positive.1).trans (and_iff_right positive.2))

/-- For a full ACK in a valid recovery state, the public exit followed
    by the remaining ACK work checks the entire original replay step.
    The row domain supplies the positive byte count and RTT sample. -/
theorem recovery_exit_row_iff (r : Row) (s : TcpCongestionControl) (n now sample flight ack : U64)
    (valid : Valid s) (fast : (view s).phase = .fastRecovery)
    (full : fullAck (view s) ack.val = true) :
    let row := newRow r s n now sample flight ack
    ∃ x, s.on_recovery_exit = ok x ∧
      ∀ prior out : ReplayState, (stepRow prior row = .ok out ↔ ready prior row ∧
        finishRecovery row sample ack x = .ok row.after ∧ advance prior row = out) := by
  intro row
  obtain ⟨x, exit, _⟩ := recovery_exit_preserves s valid
  refine ⟨x, exit, ?_⟩
  intro prior out
  rw [row_iff]
  apply and_congr_right
  intro domain
  have positive : 0 < n.val ∧ 0 < sample.val := by
    have check := domain.2.1
    simp only [row, newRow, checkRowDomain, beq_self_eq_true, ite_true, requireSome, pure_bind,
      RoceProof.require_iff, Bool.and_eq_true, decide_eq_true_eq] at check
    obtain ⟨_, _, ⟨⟨⟨⟨⟨rtt, _⟩, bytes⟩, _⟩, _⟩, _⟩, _⟩ := check
    exact ⟨bytes, rtt⟩
  have direct : Direct row := by
    intro _
    exact .inr (by simp [row, newRow, fast])
  have agrees : transition row ↔ finishRecovery row sample ack x = .ok row.after :=
    finish_iff r s x n now sample flight ack valid fast full exit positive
  rw [← agrees]
  constructor
  · exact fun ⟨_, _, step, next⟩ => ⟨step, next⟩
  · rintro ⟨step, next⟩
    obtain ⟨y, _, good, width, same, matched⟩ :=
      local_step (.ack n now sample flight ack) r s valid positive
    have after : row.after = view y := matched.mp ((direct_iff _ direct).mp step)
    refine ⟨valid_shape s _ valid, ?_, step, next⟩
    rw [after]
    change checkSnapshotShape _ (algorithm s) (mss s) (view y) = .ok ()
    rw [← width, ← same]
    exact valid_shape y _ good

end TcpProof
