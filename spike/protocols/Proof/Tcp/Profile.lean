import Proof.Tcp.CubicAck

namespace TcpProof

open Aeneas Aeneas.Std Result RustTcp RustTcp.tcp LeanGuard.Shared
open LeanGuard.Days.TcpEventLog

/-- The fixed-point bounds of validate.rs, plus the recovery threshold
    established when entering fast recovery. -/
structure Profile (s : Snapshot) : Prop where
  lo : scale ≤ s.cwndScaled
  hi : s.cwndScaled ≤ maxCubicWindow
  threshold : s.ssthreshScaled ≤ maxCubicWindow
  peak : s.wMaxScaled ≤ maxCubicWindow
  last : s.wLastMaxScaled ≤ maxCubicWindow
  estimate : s.caCredit ≤ maxCubicWindow
  recovery : s.phase = .fastRecovery → scale ≤ s.ssthreshScaled

theorem initial_profile (m : Nat) : Profile (initialSnapshot .cubic m) := by
  have threshold : bytesToScaled 65535 m ≤ maxCubicWindow := by
    exact (min_le_left _ _).trans ((Nat.div_le_self _ m).trans
      (by unfold maxCubicWindow scale; decide))
  refine ⟨le_rfl, ?_, threshold, Nat.zero_le _, Nat.zero_le _, Nat.zero_le _, ?_⟩
  · change scale ≤ maxCubicWindow
    decide
  · simp only [initialSnapshot]
    split <;> simp

theorem ack_domain (s : TcpCubic) (n ack : U64) (h : Profile (cubic s)) : AckDomain s n ack := by
  have hi : s.cwnd_scaled.val ≤ maxCubicWindow := h.hi
  cases hp : s.phase <;> simp only [AckDomain, hp]
  · refine ⟨?_, fun _ => h.peak⟩
    exact (Nat.add_le_add hi (min_le_left _ _)).trans (by unfold maxCubicWindow scale maxU64; decide)
  · exact ⟨h.lo, hi, fun _ => h.peak⟩
  · exact fun _ => ⟨h.recovery (by simp [cubic, hp, phase]), h.threshold, h.peak⟩

theorem profile_duplicate_fit (s : TcpCubic) (h : Profile (cubic s)) :
    s.cwnd_scaled.val + scale ≤ maxU64 := by
  exact (Nat.add_le_add_right h.hi scale).trans (by unfold maxCubicWindow scale maxU64; decide)

private theorem start_profile (s x : Snapshot) (r : Row) (h : Profile s)
    (run : startCubicEpoch r s = .ok x) :
    Profile x ∧ x.cwndScaled = s.cwndScaled ∧ x.ssthreshScaled = s.ssthreshScaled := by
  simp only [startCubicEpoch, RoceProof.require_iff] at run
  have eq := (Except.ok.inj run.2).symm
  rw [eq]
  refine ⟨?_, rfl, rfl⟩
  refine ⟨h.lo, h.hi, h.threshold, ?_, ?_, h.hi, fun e => by contradiction⟩
  · dsimp only
    split
    · exact h.hi
    · exact h.peak
  · dsimp only
    split
    · exact h.hi
    · exact h.last

private theorem friendly_bound (s : Snapshot) (n : Nat) :
    tcpFriendlyWindow s n ≤ maxCubicWindow := by
  unfold tcpFriendlyWindow
  split; exact min_le_left _ _

private theorem selected_profile (s : Snapshot) (h : Profile s)
    (m current target friendly : Nat) (fit : friendly ≤ maxCubicWindow) :
    Profile (setCubicWindow {s with caCredit := friendly} m
      (if current < friendly then max s.cwndScaled friendly
        else cubicAckStep s.cwndScaled target) s.ssthreshScaled) := by
  have lo := h.lo
  have hi := h.hi
  apply Profile.mk <;> dsimp only [setCubicWindow]
  · split
    · exact lo.trans (le_max_left _ _)
    · unfold cubicAckStep
      exact le_min (lo.trans hi) (lo.trans (Nat.le_add_right _ _))
  · split
    · exact max_le hi fit
    · unfold cubicAckStep
      exact min_le_left _ _
  · exact h.threshold
  · exact h.peak
  · exact h.last
  · exact fit
  · exact h.recovery

private theorem update_profile (s : Snapshot) (h : Profile s) (m now acked : Nat) :
    Profile (nextWindow s.cwndScaled s.ssthreshScaled m now acked s) := by
  unfold nextWindow
  exact selected_profile s h m _ _ _ (friendly_bound s acked)

private theorem check_eq {x y : Snapshot} {l : Nat} {msg : String}
    (run : require l (decide (x = y)) msg = .ok ()) : x = y :=
  of_decide_eq_true ((RoceProof.require_last_iff ..).mp run)

private theorem read_eq {α : Type} {read : Except String α} {f : α → Except String Unit}
    (run : (read >>= f) = .ok ()) : ∃ x, read = .ok x ∧ f x = .ok () := by
  cases h : read with
  | error e => rw [h] at run; contradiction
  | ok x => rw [h] at run; exact ⟨x, rfl, run⟩

private theorem ca_profile (r : Row) (b : Snapshot) (h : Profile b)
    (n m : Nat) (msg : String)
    (run : (do
      let e ← if b.epochStartNs.isNone then startCubicEpoch r b else pure b
      let expected := nextWindow b.cwndScaled b.ssthreshScaled m r.timeNs n e
      require r.srcLine (r.after = expected) msg) = .ok ()) :
    Profile r.after := by
  dsimp only at run
  split at run
  · obtain ⟨e, start, checked⟩ := read_eq run
    obtain ⟨good, w, t⟩ := start_profile b e r h start
    have eq := check_eq checked
    rw [eq]
    rw [← w, ← t]
    exact update_profile e good m r.timeNs n
  · rw [pure_bind] at run
    rw [check_eq run]
    exact update_profile b h m r.timeNs n

private theorem start_checked (r : Row) (b : Snapshot) (h : Profile b)
    (msg : String)
    (run : (do
      let x ← startCubicEpoch r b
      require r.srcLine (r.after = x) msg) = .ok ()) :
    Profile r.after := by
  obtain ⟨x, start, checked⟩ := read_eq run
  rw [check_eq checked]
  exact (start_profile b x r h start).1

private theorem progress_profile (b : Snapshot) (h : Profile b) (ack rtt : Nat) :
    Profile {(onProgress b ack) with srttNs := updatedSrtt b.srttNs rtt} :=
  ⟨h.lo, h.hi, h.threshold, h.peak, h.last, h.estimate, h.recovery⟩

private theorem replace_window (s : Snapshot) (h : Profile s) (m w : Nat)
    (lo : scale ≤ w) (hi : w ≤ maxCubicWindow) :
    Profile (setCubicWindow s m w s.ssthreshScaled) :=
  ⟨lo, hi, h.threshold, h.peak, h.last, h.estimate, h.recovery⟩

private theorem threshold_bound (r : Row) :
    2 * scale ≤ cubicThreshold r ∧ cubicThreshold r ≤ maxCubicWindow :=
  threshold_bounds _ _

private theorem slow_profile (s : Snapshot) (h : Profile s) (m n : Nat) :
    Profile (setCubicWindow s m
      (min (s.cwndScaled + min scale n) maxCubicWindow) s.ssthreshScaled) :=
  replace_window s h _ _ (le_min (h.lo.trans (Nat.le_add_right _ _)) (h.lo.trans h.hi))
    (min_le_right _ _)

private theorem recovery_profile (s : Snapshot) (h : Profile s) (m n : Nat)
    (phase : s.phase = .fastRecovery) (full : Bool) :
    Profile (setCubicWindow s m (if full then s.ssthreshScaled else
      partialWindow s.cwndScaled n scale) s.ssthreshScaled) := by
  split
  · exact replace_window s h _ _ (h.recovery phase) h.threshold
  · apply replace_window s h
    · exact le_max_left _ _
    · exact max_le (h.lo.trans h.hi) ((Nat.sub_le _ _).trans h.hi)

private theorem inflate_bounds (w extra : Nat) (lo : scale ≤ w) :
    scale ≤ min (w + extra) maxCubicWindow ∧
      min (w + extra) maxCubicWindow ≤ maxCubicWindow :=
  ⟨le_min (lo.trans (Nat.le_add_right _ _)) (by decide), min_le_right _ _⟩

private theorem converge_bound (w peak : Nat) (hi : w ≤ maxCubicWindow) :
    (if w < peak then w * 17 / 20 else w) ≤ maxCubicWindow := by
  split <;> omega

private theorem more_duplicate (s : Snapshot) (h : Profile s) (m extra : Nat) :
    Profile (setCubicWindow {s with duplicateAcks := saturatingSucc s.duplicateAcks}
      m (min (s.cwndScaled + extra) maxCubicWindow) s.ssthreshScaled) := by
  obtain ⟨lo, hi⟩ := inflate_bounds _ extra h.lo
  exact ⟨lo, hi, h.threshold, h.peak, h.last, h.estimate, h.recovery⟩

/-- Accepted CUBIC rows preserve the validation envelope. This uses the
    checker directly, independently of the extracted transition theorem. -/
theorem check_preserves_profile (r : Row) (h : Profile r.before)
    (run : checkCubic r = .ok ()) : Profile r.after := by
  cases kind : r.kind with
  | timeout =>
    cases high : r.recoveryHighInput with
    | none => simp only [checkCubic, kind, high, requireSome] at run; contradiction
    | some value =>
      simp only [checkCubic, kind, high, requireSome, pure_bind] at run
      rw [check_eq run]
      exact ⟨le_rfl, h.lo.trans h.hi, (threshold_bound r).2, Nat.zero_le _, h.hi, Nat.zero_le _,
        fun e => by contradiction⟩
  | duplicateAck =>
    cases high : r.recoveryHighInput with
    | none => simp only [checkCubic, kind, high, requireSome] at run; contradiction
    | some value =>
      simp only [checkCubic, kind, high, requireSome, pure_bind] at run
      split at run
      · rw [check_eq run]
        obtain ⟨low, cap⟩ := threshold_bound r
        have threshold := (show scale ≤ 2 * scale by decide).trans low
        obtain ⟨lo, hi⟩ := inflate_bounds _ (3 * scale) threshold
        apply Profile.mk <;> dsimp only [setCubicWindow]
        · exact lo
        · exact hi
        · exact cap
        · exact converge_bound _ _ h.hi
        · exact h.hi
        · exact Nat.zero_le _
        · exact fun _ => threshold
      · split at run
        · rw [check_eq run]
          exact more_duplicate r.before h r.mssBytes scale
        · rw [check_eq run]
          exact ⟨h.lo, h.hi, h.threshold, h.peak, h.last, h.estimate, h.recovery⟩
  | newAck =>
    cases bytes : r.ackedBytes with
    | none => simp only [checkCubic, kind, bytes, requireSome] at run; contradiction
    | some n =>
    cases time : r.rttNs with
    | none => simp only [checkCubic, kind, bytes, time, requireSome, pure_bind] at run; contradiction
    | some t =>
    cases sequence : r.acknowledgment with
    | none =>
      simp only [checkCubic, kind, bytes, time, sequence, requireSome, pure_bind] at run
      contradiction
    | some ack =>
      simp only [checkCubic, kind, bytes, time, sequence, requireSome, pure_bind,
        RoceProof.require_iff] at run
      have checked := run.2
      have next := progress_profile r.before h ack t
      let a := bytesToScaled n r.mssBytes
      cases ph : r.before.phase <;> simp only [ph] at checked
      case slowStart =>
        have fit := slow_profile _ next r.mssBytes a
        split at checked
        · exact start_checked _ _ fit _ checked
        · rw [check_eq checked]
          exact fit
      case congestionAvoidance =>
        exact ca_profile r _ next a r.mssBytes _ checked
      case fastRecovery =>
        have fit := recovery_profile _ next r.mssBytes a ph (fullAck r.before ack)
        split at checked
        · rename_i full
          rw [ite_eq_left full] at fit
          exact start_checked _ _ fit _ checked
        · rename_i part
          rw [ite_eq_right part] at fit
          rw [check_eq checked]
          exact fit

end TcpProof
