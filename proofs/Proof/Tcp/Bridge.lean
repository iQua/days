import Proof.Tcp.GuardAck
import Proof.Tcp.GuardReplay
import Proof.Tcp.Domain

/-! A sender event projects the two *specification* states into a replay
row. Its payload columns come from the host's byte interval. `guard_refines`
checks the entire row, including the local algorithm check and replay update. -/

namespace TcpProof

open TcpSpec TcpHost

def reaction (c : Control) (now : ℕ) : Input → Control × Bool
  | .progress bytes sample flight ack ece => (c.newAck bytes now sample flight ack ece, false)
  | .duplicate flight high => c.dupAck flight high
  | .expiry flight high => (c.timeout flight high, false)

namespace Guard

open LeanGuard.Shared LeanGuard.Days.TcpEventLog

set_option maxHeartbeats 700000

/-- The v1 checker has only two algorithms. For DCTCP these total projections
describe just the underlying Reno loss state. `Floor` excludes that case from
every replay theorem, including fresh interleaved traces (see `Log.dctcp_excluded`). -/
def algorithm : Control → Algorithm
  | .reno _ => .reno
  | .cubic _ => .cubic
  | .dctcp _ => .reno

def snapshot : Control → Snapshot
  | .reno s => reno s
  | .cubic s => cubic s
  | .dctcp s => reno s.reno

def Range : Control → Prop
  | .reno s => RenoRange s
  | .cubic s => CubicRange s
  | .dctcp s => RenoRange s.reno

/-- A supported log algorithm with the lower threshold needed when leaving
recovery. Fresh runs acquire it when the third duplicate initiates recovery.
The v1 format has no DCTCP algorithm, ECE bit or observation window. -/
def Floor : Control → Prop
  | .reno s => s.phase = .recovery → s.smss ≤ s.ssthresh
  | .cubic s => s.phase = .recovery → seg ≤ s.ssthresh ∧ s.ssthresh ≤ maxWindow
  | .dctcp _ => False

theorem initial_floor (m : ℕ) :
    Floor (.reno (.initial m)) ∧ Floor (.cubic (.initial m)) := by
  simp only [Floor, Reno.initial, Cubic.initial, entry]
  split_ifs <;> simp

private theorem word_lit : word = 18446744073709551615 := by unfold word; norm_num

theorem floor_preserved (c : Control) (t : ℕ) (i : Input)
    (h : Floor c) (m : c.smss ≤ word) :
    Floor (reaction c t i).1 := by
  cases c with
  | reno s =>
    change s.smss ≤ word at m
    change s.phase = .recovery → s.smss ≤ s.ssthresh at h
    cases i with
    | progress b r f k _ =>
      have v := renoCore_fields s b k
      have th : (renoCore s b k).ssthresh = s.ssthresh := by
        unfold renoCore
        split <;> dsimp only <;> split_ifs <;> rfl
      simp only [reaction, Control.newAck, reno_newAck_core, Floor, th, v.1]
      exact fun p => h (v.2.2 p)
    | duplicate f k =>
      have th : s.smss ≤ lossThreshold (lossFlight f s.cwnd id) s.smss := by unfold lossThreshold sat; omega
      simp only [reaction, Control.dupAck, Floor, Reno.dupAck]
      split_ifs <;> simp_all
    | expiry f k => simp [reaction, Control.timeout, Floor, Reno.timeout]
  | cubic s =>
    change s.phase = .recovery → seg ≤ s.ssthresh ∧ s.ssthresh ≤ maxWindow at h
    cases i with
    | progress b r f k _ =>
      have v := ackCore_fields s b t r k
      have th : (ackCore s b t r k).ssthresh = s.ssthresh := by
        unfold ackCore
        split <;> dsimp only <;> (try split_ifs) <;> simp [Cubic.start, Cubic.grow]
        split_ifs <;> rfl
      simp only [reaction, Control.newAck, newAck_core, Floor, th]
      exact fun p => h (v.2.2 p)
    | duplicate f k =>
      let covered := lossFlight f s.cwnd s.windowBytes
      have th : seg ≤ s.threshold covered ∧ s.threshold covered ≤ maxWindow := by
        unfold Cubic.threshold
        refine ⟨le_trans (by simp [seg] : seg ≤ 2 * seg) (le_max_right _ _),
          max_le ?_ (by simp [seg, maxWindow])⟩
        exact le_trans (Nat.div_le_of_le_mul (by omega) :
          min (toSeg covered s.smss) maxWindow * 7 / 10 ≤ min (toSeg covered s.smss) maxWindow) (min_le_right _ _)
      by_cases hr : s.phase = .recovery
      · simp only [reaction, Control.dupAck, Floor, Cubic.dupAck, hr, ↓reduceIte]
        exact fun _ => h hr
      · by_cases hg : sat (s.dupacks + 1) = 3 ∧ s.recover = 0
        · simp only [reaction, Control.dupAck, Floor, Cubic.dupAck, Cubic.reduce, hr, hg,
            and_self, ↓reduceIte, word_lit]
          exact fun _ => th
        · simp only [reaction, Control.dupAck, Floor, Cubic.dupAck, hr, hg, ↓reduceIte]
          exact False.elim
    | expiry f k => simp [reaction, Control.timeout, Floor, Cubic.timeout]
  | dctcp _ => exact False.elim h

open RustTime in
theorem range_of_control (c : tcp.TcpCongestionControl) (adm : (controlOf c).Admitted) :
    Range (controlOf c) := by
  cases c with
  | Reno s =>
    exact ⟨adm, u64_le s.cwnd_bytes, u64_le s.ssthresh_bytes, u64_le s.duplicate_acks,
      u64_le s.recovery_high_sequence, u64_le s.ca_credit⟩
  | Cubic s =>
    change Admitted (cubicOf s) at adm
    exact ⟨adm.mss, ⟨adm.floor, adm.cwnd⟩, u64_le s.ssthresh_scaled, u64_le s.duplicate_acks,
      u64_le s.recovery_high_sequence, adm.west, adm.wmax, adm.prior, u64_le s.epoch_start_ns,
      u64_le s.srtt_ns, u64_le s.k_ns⟩
  | Dctcp s _ =>
    exact ⟨adm.1, u64_le s.cwnd_bytes, u64_le s.ssthresh_bytes, u64_le s.duplicate_acks,
      u64_le s.recovery_high_sequence, u64_le s.ca_credit⟩

def project (r : Row) (c : Control) (i : Input) : Row :=
  row { r with
    algorithm := algorithm c, mssBytes := c.smss, before := snapshot c,
    after := snapshot (reaction c r.timeNs i).1 } i

theorem shape (c : Control) (n : ℕ) (h : Range c) :
    checkSnapshotShape n (algorithm c) c.smss (snapshot c) = .ok () := by
  cases c with
  | reno _ => exact reno_shape _ _ h
  | cubic _ => exact cubic_shape _ _ h
  | dctcp _ => exact reno_shape _ _ h

theorem preserved (c : Control) (now : ℕ) (i : Input) (ha : c.Admitted) :
    algorithm (reaction c now i).1 = algorithm c ∧ (reaction c now i).1.smss = c.smss := by
  have v (n : ℕ) : c.Valid c.smss (max c.recover n) :=
    ⟨ha, rfl, le_max_left _ _⟩
  constructor
  · cases c <;> cases i <;> simp only [reaction, Control.newAck, Control.dupAck, Control.timeout, algorithm]
  · cases i with
    | progress b r f k ece => exact (Control.newAck_valid (v 0) b now r f k ece).2.1
    | duplicate f k => exact (Control.dupAck_valid (v k) f k (le_max_right _ _)).2.1
    | expiry f k => exact (Control.timeout_valid (v k) f k (le_max_right _ _)).2.1

end Guard
end TcpProof
