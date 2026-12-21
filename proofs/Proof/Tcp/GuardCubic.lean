import Proof.Tcp.Guard

/-! Agreement of the CUBIC equations with the independent log checker. The
checker verifies K with two inequalities and represents an absent epoch by
`none`. The spec takes a floor cube root and reserves the largest word. -/
namespace TcpProof.Guard

open TcpSpec TcpHost LeanGuard.Shared LeanGuard.Days.TcpEventLog

set_option maxHeartbeats 180000

theorem root_bounds (n : ℕ) : cbrt n ^ 3 ≤ n ∧ n < (cbrt n + 1) ^ 3 := by
  constructor
  · exact Nat.findGreatest_spec (P := fun j => j ^ 3 ≤ n) (Nat.zero_le n) (by simp)
  · by_contra! h
    have le : cbrt n + 1 ≤ (cbrt n + 1) ^ 3 := by
      calc
        _ = (cbrt n + 1) ^ 1 := (Nat.pow_one _).symm
        _ ≤ _ := Nat.pow_le_pow_right (by omega) (by decide)
    exact Nat.findGreatest_is_greatest (P := fun j => j ^ 3 ≤ n)
      (by exact Nat.lt_succ_self (cbrt n)) (le_trans le h) h

theorem start (s : Cubic) (r : Row) (hk : r.after.kNs = (s.start r.timeNs).k) :
    startCubicEpoch r (cubic s) = pure (cubic ({s with phase := .avoidance}.start r.timeNs)) := by
  have bound (n line : ℕ) (msg : String) :
      require line (cbrt n ^ 3 ≤ n && (cbrt n + 1) ^ 3 > n) msg = pure () := by
    obtain ⟨lo, hi⟩ := root_bounds n
    simp [require, lo, hi]
  simp only [startCubicEpoch, cubic, hk, Cubic.start, kOf]
  erw [bound, pure_bind]
  rfl

theorem confirm {s t : Snapshot} {line : ℕ} {msg : String} (e : s = t) :
    require line (s = t) msg = .ok () := by
  simp [require, e]; rfl

theorem smooth_eq (srtt sample : ℕ) (x : srtt ≤ word) (y : sample ≤ word) :
    updatedSrtt srtt sample = smooth srtt sample := by
  have w : 1 ≤ word := by decide
  simp only [updatedSrtt, smooth, saturatingU64, show maxU64 = word by rfl, Nat.mul_comm srtt 7]
  rw [min_eq_left (by omega : (7 * srtt + max sample 1) / 8 ≤ word)]

theorem elapsed (t epoch : ℕ) (ht : t ≤ word) :
    t - (encodedEpoch epoch).getD t = t - epoch := by
  by_cases h : epoch = word
  · simp [encodedEpoch, show maxU64 = word by rfl, h, Nat.sub_eq_zero_of_le ht]
  · simp [encodedEpoch, show maxU64 = word by rfl, h]

theorem cubic_window (x k t : ℕ) (hx : x ≤ maxWindow) :
    cubicWindow x k t = wCubic x k t := by
  have ratio (a : ℕ) :
      a ^ 3 * 2 / 5000000000000000000 = a ^ 3 / 2500000000000000000 := by
    change a ^ 3 * 2 / (2500000000000000000 * 2) = _
    rw [Nat.mul_div_mul_right _ _ (by decide : 0 < 2)]
  have lo : seg ≤ maxWindow := by decide
  have hi : maxWindow ≤ word := by decide
  simp only [cubicWindow, wCubic, saturatingAdd, saturatingU64, ratio,
    show scale = seg by rfl, show maxCubicWindow = maxWindow by rfl, show maxU64 = word by rfl, sat]
  split_ifs <;> omega

def estimate (s : Cubic) (a : ℕ) : ℕ :=
  let inc := if s.west < s.prior then a * 9 * seg / (17 * s.cwnd) else a * seg / s.cwnd
  min maxWindow (sat (s.west + inc))

theorem friendly (s : Cubic) (a : ℕ) (hw : seg ≤ s.cwnd) :
    tcpFriendlyWindow (cubic s) a = estimate s a := by
  have hi : maxWindow ≤ word := by decide
  simp only [tcpFriendlyWindow, estimate, show scale = seg by rfl,
    show maxCubicWindow = maxWindow by rfl, max_eq_left hw, sat]
  by_cases h : s.west < s.prior
  · simp only [h, ↓reduceIte]
    rw [Nat.mul_right_comm a seg 9, Nat.mul_comm s.cwnd 17]
    omega
  · simp only [h, ↓reduceIte, Nat.mul_one]
    omega

/-- The projection of a congestion avoidance update *after* choosing the epoch. -/
def grown (s : Cubic) (t a : ℕ) : Cubic :=
  let e := estimate s a
  let target := min (s.cwnd + s.cwnd / 2)
    (max s.cwnd (wCubic s.wmax s.k (sat (t - s.epoch + s.srtt))))
  let w := if wCubic s.wmax s.k (t - s.epoch) < e then max s.cwnd e
    else min maxWindow (s.cwnd + (target - s.cwnd) * seg / s.cwnd)
  { s with west := e, cwnd := w }

theorem grown_eq (s : Cubic) (t a : ℕ) (ht : t ≤ word) (hw : seg ≤ s.cwnd)
    (hx : s.wmax ≤ maxWindow) :
    let e := cubic s
    let d := t - e.epochStartNs.getD t
    let curve := cubicWindow e.wMaxScaled e.kNs
    let w := tcpFriendlyWindow e a
    let n := if curve d < w then max e.cwndScaled w else
      cubicAckStep e.cwndScaled (curve (saturatingAdd d e.srttNs))
    setCubicWindow { e with caCredit := w } s.smss n e.ssthreshScaled = cubic (grown s t a) := by
  dsimp only
  simp only [friendly _ _ hw, elapsed _ _ ht, setCubicWindow, grown, cubic_window _ _ _ hx, cubicAckStep,
    show scale = seg by rfl, max_eq_left hw]
  rfl

theorem no_epoch : encodedEpoch word = none := by
  simp [encodedEpoch, show maxU64 = word by rfl]

theorem timeout_view (r : Row) (flight high : ℕ) :
    checkCubic (row r (.expiry flight high)) =
      require r.srcLine (r.after = setCubicWindow
        { r.before with
          phase := .slowStart, duplicateAcks := 0, recoveryHigh := high,
          wMaxScaled := 0, wLastMaxScaled := r.before.cwndScaled,
          caCredit := 0, epochStartNs := none, kNs := 0 }
        r.mssBytes scale (cubicThreshold (row r (.expiry flight high))))
        "CUBIC timeout transition mismatch" := by
  rfl

theorem conversion (n m : ℕ) : bytesToScaled n m = toSeg n m := by
  unfold bytesToScaled toSeg saturatingU64 sat
  rw [show scale = seg by rfl, show maxU64 = word by rfl]

theorem threshold_eq (r : Row) (s : Cubic) (m : r.mssBytes = s.smss) :
    cubicThreshold r = s.threshold r.flightBytes := by
  unfold cubicThreshold Cubic.threshold
  rw [m, conversion, show maxCubicWindow = maxWindow by rfl, show scale = seg by rfl]

theorem timeout_image (s : Cubic) (t high : ℕ) :
    cubic {s with
      ssthresh := t, prior := s.cwnd, epoch := word, k := 0, west := 0,
      cwnd := seg, wmax := 0, phase := .slowStart, dupacks := 0, recover := high } =
    setCubicWindow { cubic s with
      phase := .slowStart, duplicateAcks := 0, recoveryHigh := high,
      wMaxScaled := 0, wLastMaxScaled := s.cwnd, caCredit := 0, epochStartNs := none, kNs := 0 }
      s.smss seg t := by
  simp only [cubic, phase, no_epoch, setCubicWindow]

theorem cubic_loss (s : Cubic) (r : Row) (flight high : ℕ)
    (b : r.before = cubic s) (m : r.mssBytes = s.smss)
    (a : r.after = cubic (s.timeout flight high)) :
    checkCubic (row r (.expiry flight high)) = .ok () := by
  rewrite [timeout_view]
  apply confirm
  rewrite [threshold_eq (row r (.expiry flight high)) s m, a, b, m, show scale = seg by rfl]
  rewrite [show (row r (.expiry flight high)).flightBytes = flight by rfl]
  unfold Cubic.timeout
  rewrite [Cubic.reduce]
  generalize s.threshold flight = t
  exact timeout_image s t high

theorem cubic_dup (s : Cubic) (r : Row) (flight high : ℕ)
    (b : r.before = cubic s) (m : r.mssBytes = s.smss)
    (a : r.after = cubic (s.dupAck flight high).1) :
    checkCubic (row r (.duplicate flight high)) = .ok () := by
  have test : (enterRecovery r.before (saturatingSucc r.before.duplicateAcks) = true) ↔
      s.phase ≠ .recovery ∧ sat (s.dupacks + 1) = 3 ∧ s.recover = 0 := by
    cases hp : s.phase <;>
      simp [b, enterRecovery, hp, phase, show saturatingSucc s.dupacks = sat (s.dupacks + 1) by rfl]
  have recovery : r.before.phase = .fastRecovery ↔ s.phase = .recovery := by
    cases h : s.phase <;> simp [b, h, phase]
  simp only [row, checkCubic, requireSome, pure_bind, test, recovery]
  split
  · rename_i h
    apply confirm
    have thr := threshold_eq (row r (.duplicate flight high)) s m
    simp only [row] at thr
    rewrite [thr]
    simp only [a, b, m]
    simp only [Cubic.dupAck, Cubic.reduce, h.1, h.2, and_self, ↓reduceIte]
    generalize s.threshold flight = t
    simp only [h.2.1, cubic, setCubicWindow, phase, no_epoch,
      show scale = seg by rfl, show maxCubicWindow = maxWindow by rfl,
      show saturatingSucc = fun n => sat (n + 1) by rfl]
  · rename_i h
    split
    · rename_i e
      apply confirm
      simp only [b, m, a, Cubic.dupAck, e, ↓reduceIte, cubic, setCubicWindow,
        show scale = seg by rfl, show maxCubicWindow = maxWindow by rfl,
        show saturatingSucc = fun n => sat (n + 1) by rfl]
    · rename_i e
      have ne : ¬(sat (s.dupacks + 1) = 3 ∧ s.recover = 0) := fun t => h ⟨e, t⟩
      apply confirm
      simp only [b, a, Cubic.dupAck, e, ne, ↓reduceIte, cubic,
        show saturatingSucc = fun n => sat (n + 1) by rfl]

end TcpProof.Guard
