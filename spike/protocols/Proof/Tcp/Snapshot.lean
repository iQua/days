import Proof.Tcp.Basic

namespace TcpProof

open Aeneas Aeneas.Std Result RustTcp RustTcp.tcp LeanGuard.Days.TcpEventLog

def phase : TcpPhase → Phase
  | .SlowStart => .slowStart
  | .CongestionAvoidance => .congestionAvoidance
  | .FastRecovery => .fastRecovery

def reno (s : TcpReno) : Snapshot :=
  ⟨phase s.phase, s.cwnd_bytes.val, s.ssthresh_bytes.val, s.duplicate_acks.val,
    s.recovery_high_sequence.val, s.ca_credit.val,
    bytesToScaled s.cwnd_bytes.val s.mss_bytes.val,
    bytesToScaled s.ssthresh_bytes.val s.mss_bytes.val, 0, 0, none, 0, 0⟩

def cubic (s : TcpCubic) : Snapshot :=
  ⟨phase s.phase, scaledToBytes s.cwnd_scaled.val s.mss_bytes.val,
    scaledToBytes s.ssthresh_scaled.val s.mss_bytes.val, s.duplicate_acks.val,
    s.recovery_high_sequence.val, s.w_est_scaled.val, s.cwnd_scaled.val,
    s.ssthresh_scaled.val, s.w_max_scaled.val, s.w_last_max_scaled.val,
    encodedEpoch s.epoch_start_ns.val, s.srtt_ns.val, s.k_ns.val⟩

def view : TcpCongestionControl → Snapshot
  | .Reno s => reno s
  | .Cubic s => cubic s

def mss : TcpCongestionControl → Nat
  | .Reno s => s.mss_bytes.val
  | .Cubic s => s.mss_bytes.val

def algorithm : TcpCongestionControl → Algorithm
  | .Reno _ => .reno
  | .Cubic _ => .cubic

def readsAs {α : Type} (run : Result Str) (parse : String → Except String α) (expected : α) : Prop :=
  ∃ (s : String) (h : s.toByteArray.size ≤ U32.max),
    run = ok (toStr s h) ∧ parse s = .ok expected

theorem algorithm_label (s : TcpCongestionControl) :
    readsAs s.label parseAlgorithm (algorithm s) := by
  cases s
  · exact ⟨"Reno", by rw [U32.max_eq]; decide, rfl, rfl⟩
  · exact ⟨"CUBIC", by rw [U32.max_eq]; decide, rfl, rfl⟩

theorem phase_label (p : TcpPhase) :
    readsAs (tcp_trace.phase p) parsePhase (phase p) := by
  cases p
  · exact ⟨"slow_start", by rw [U32.max_eq]; decide, rfl, rfl⟩
  · exact ⟨"congestion_avoidance", by rw [U32.max_eq]; decide, rfl, rfl⟩
  · exact ⟨"fast_recovery", by rw [U32.max_eq]; decide, rfl, rfl⟩

def projects (get : Result U64) (x : Nat) : Prop := ∃ w, get = ok w ∧ w.val = x

/-- All thirteen columns, including the reserved u64::MAX epoch sentinel. -/
def observes (s : TcpCongestionControl) (arg : U64) (b : Snapshot) : Prop :=
  (∃ p, s.phase = ok p ∧ phase p = b.phase) ∧
  projects (s.cwnd_bytes arg) b.cwndBytes ∧ projects s.ssthresh_bytes b.ssthreshBytes ∧
  projects s.duplicate_acks b.duplicateAcks ∧ projects s.recovery_high_sequence b.recoveryHigh ∧
  projects s.ca_credit b.caCredit ∧ projects s.cwnd_scaled b.cwndScaled ∧
  projects s.ssthresh_scaled b.ssthreshScaled ∧ projects s.w_max_scaled b.wMaxScaled ∧
  projects s.w_last_max_scaled b.wLastMaxScaled ∧
  (∃ e, s.epoch_start_ns = ok e ∧ e.map UScalar.val = b.epochStartNs) ∧
  projects s.srtt_ns b.srttNs ∧ projects s.cubic_k_ns b.kNs

theorem getters_refine (s : TcpCongestionControl) (arg : U64) (hm : 0 < mss s) :
    observes s arg (view s) := by
  cases s with
  | Reno r =>
    change 0 < r.mss_bytes.val at hm
    have w := bytes_refines r.cwnd_bytes r.mss_bytes
    have t := bytes_refines r.ssthresh_bytes r.mss_bytes
    rw [max_eq_left hm] at w t
    exact ⟨⟨_, rfl, rfl⟩, ⟨_, rfl, rfl⟩, ⟨_, rfl, rfl⟩, ⟨_, rfl, rfl⟩,
      ⟨_, rfl, rfl⟩, ⟨_, rfl, rfl⟩, w, t, ⟨_, rfl, rfl⟩, ⟨_, rfl, rfl⟩,
      ⟨_, rfl, rfl⟩, ⟨_, rfl, rfl⟩, ⟨_, rfl, rfl⟩⟩
  | Cubic c =>
    change 0 < c.mss_bytes.val at hm
    have w := scaled_refines c.cwnd_scaled c.mss_bytes
    have t := scaled_refines c.ssthresh_scaled c.mss_bytes
    rw [max_eq_left hm] at w t
    refine ⟨⟨_, rfl, rfl⟩, w, t, ⟨_, rfl, rfl⟩, ⟨_, rfl, rfl⟩,
      ⟨_, rfl, rfl⟩, ⟨_, rfl, rfl⟩, ⟨_, rfl, rfl⟩, ⟨_, rfl, rfl⟩, ⟨_, rfl, rfl⟩,
      ?_, ⟨_, rfl, rfl⟩, ⟨_, rfl, rfl⟩⟩
    simp only [TcpCongestionControl.epoch_start_ns, bne_iff_ne, ne_eq, UScalar.eq_equiv,
      show core.num.U64.MAX.val = maxU64 from rfl, view, cubic, encodedEpoch]
    split
    · exact ⟨_, rfl, rfl⟩
    · rename_i h
      exact ⟨_, rfl, by rw [ite_eq_left (not_not.mp h)]; rfl⟩

private theorem initial (w t : U64) :
    ∃ p, initial_phase w t = ok p ∧
      phase p = if w.val ≥ t.val then .congestionAvoidance else .slowStart := by
  simp only [initial_phase, UScalar.lt_equiv]
  split
  · rename_i h
    exact ⟨_, rfl, by rw [ite_eq_right (Nat.not_le_of_gt h)]; rfl⟩
  · rename_i h
    exact ⟨_, rfl, by rw [ite_eq_left (Nat.le_of_not_gt h)]; rfl⟩

theorem reno_initial (raw : U64) :
    ∃ s, TcpCongestionControl.reno raw = ok (.Reno s) ∧
      s.mss_bytes.val = max raw.val 1 ∧ reno s = initialSnapshot .reno (max raw.val 1) := by
  obtain ⟨m, hm, mv⟩ := nonzero_refines raw
  obtain ⟨w, hw, wv⟩ := sat_mul m 2#u64
  obtain ⟨p, hp, pv⟩ := initial w INITIAL_SSTHRESH_BYTES
  simp only [TcpCongestionControl.reno, hm, hw, hp, bind_ok]
  refine ⟨_, rfl, mv, ?_⟩
  have two : w.val = saturatingMul 2 m.val := by
    rw [wv, saturatingMul, saturatingMul, Nat.mul_comm]
    rfl
  simp only [reno, initialSnapshot, pv, two, mv, INITIAL_SSTHRESH_BYTES]
  rfl

theorem cubic_initial (raw : U64) :
    ∃ s, TcpCongestionControl.cubic raw = ok (.Cubic s) ∧
      s.mss_bytes.val = max raw.val 1 ∧ cubic s = initialSnapshot .cubic (max raw.val 1) := by
  obtain ⟨m, hm, mv⟩ := nonzero_refines raw
  obtain ⟨t, ht, tv⟩ := bytes_refines INITIAL_SSTHRESH_BYTES m
  rw [max_eq_left (by omega : 1 ≤ m.val)] at tv
  obtain ⟨p, hp, pv⟩ := initial CUBIC_WINDOW_SCALE t
  simp only [TcpCongestionControl.cubic, hm, ht, hp, bind_ok]
  refine ⟨_, rfl, mv, ?_⟩
  have one : scaledToBytes scale m.val = m.val := by
    rw [scaledToBytes, Nat.mul_div_cancel_left _ (by decide : 0 < scale), saturatingU64,
      maxU64, min_eq_left (U64.le_max m)]
  simp only [cubic, initialSnapshot, pv, scale_val, tv, one, ← mv, INITIAL_SSTHRESH_BYTES]
  rfl

end TcpProof
