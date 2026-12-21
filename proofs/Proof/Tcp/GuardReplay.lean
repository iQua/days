import Proof.Tcp.GuardCubic

/-! The actual `TcpEventLog.stepRow` advances its replay state to the
projected controller. A trace prefix supplies the previous owner,
algorithm and snapshot (or the initial state) and ordered keys. -/

namespace TcpProof.Guard

open TcpSpec TcpHost LeanGuard.Shared LeanGuard.Days.TcpEventLog

set_option maxHeartbeats 1000000

theorem bytes_fit (b m : ℕ) : bytesToScaled b m ≤ word := min_le_right _ _
theorem scaled_fit (w m : ℕ) : scaledToBytes w m ≤ word := min_le_right _ _

structure RenoRange (s : Reno) : Prop where
  mss : 0 < s.smss
  cwnd : s.cwnd ≤ word
  threshold : s.ssthresh ≤ word
  duplicates : s.dupacks ≤ word
  high : s.recover ≤ word
  counted : s.counted ≤ word

structure CubicRange (s : Cubic) : Prop where
  mss : 0 < s.smss
  cwnd : seg ≤ s.cwnd ∧ s.cwnd ≤ maxWindow
  threshold : s.ssthresh ≤ word
  duplicates : s.dupacks ≤ word
  high : s.recover ≤ word
  estimate : s.west ≤ maxWindow
  maximum : s.wmax ≤ maxWindow
  prior : s.prior ≤ maxWindow
  epoch : s.epoch ≤ word
  srtt : s.srtt ≤ word
  root : s.k ≤ word

theorem reno_shape (s : Reno) (line : ℕ) (h : RenoRange s) :
    checkSnapshotShape line .reno s.smss (reno s) = .ok () := by
  obtain ⟨m, w, t, d, p, c⟩ := h
  simp [checkSnapshotShape, reno, require, m, show maxU64 = word by rfl,
    w, t, d, p, c, bytes_fit, Option.all, show 0 ≤ word from Nat.zero_le _]
  rfl

theorem cubic_shape (s : Cubic) (line : ℕ) (h : CubicRange s) :
    checkSnapshotShape line .cubic s.smss (cubic s) = .ok () := by
  have hi : maxWindow ≤ word := by decide
  have epoch : (encodedEpoch s.epoch).all (· < word) := by
    have he := h.epoch
    unfold encodedEpoch
    rw [show maxU64 = word by rfl]
    split
    · rfl
    · simp [Option.all]; omega
  simp [checkSnapshotShape, require, h.mss, show maxU64 = word by rfl,
    show maxCubicWindow = maxWindow by rfl, epoch, h.threshold, h.high, h.duplicates,
    h.estimate, h.srtt, h.root, scaled_fit, le_trans h.cwnd.2 hi, le_trans h.estimate hi,
    le_trans h.maximum hi, le_trans h.prior hi]
  rfl

/-- Preconditions on the prefix of a canonical, continuous log. -/
structure Prefix (p : ReplayState) (r : Row) : Prop where
  ordered : ∀ k, p.lastKey = some k → eventKeyLt k (key r) = true
  first : p.flows.get? r.flowId = none → r.before = initialSnapshot r.algorithm r.mssBytes
  next : ∀ f, p.flows.get? r.flowId = some f → f.owner = r.nodeId ∧
    f.algorithm = r.algorithm ∧ f.mssBytes = r.mssBytes ∧ f.snapshot = r.before

def extend (p : ReplayState) (r : Row) : ReplayState :=
  ⟨p.flows.insert r.flowId ⟨r.nodeId, r.algorithm, r.mssBytes, r.after⟩, some (key r)⟩

def Expected (r : Row) : Prop :=
  match r.algorithm with
  | .reno => renoExpected r = .ok r.after
  | .cubic => checkCubic r = .ok ()

theorem replay (p : ReplayState) (r : Row) (hp : Prefix p r)
    (hd : checkRowDomain r = .ok ())
    (hb : checkSnapshotShape r.srcLine r.algorithm r.mssBytes r.before = .ok ())
    (ha : checkSnapshotShape r.srcLine r.algorithm r.mssBytes r.after = .ok ())
    (he : Expected r) : stepRow p r = .ok (extend p r) := by
  change checkRowDomain r = pure () at hd
  change checkSnapshotShape r.srcLine r.algorithm r.mssBytes r.before = pure () at hb
  change checkSnapshotShape r.srcLine r.algorithm r.mssBytes r.after = pure () at ha
  unfold Expected at he
  have finish : (do
      match r.algorithm with
      | .reno =>
        let expected ← renoExpected r
        require r.srcLine (r.after = expected) "Reno transition mismatch"
      | .cubic => checkCubic r
      pure (extend p r)) = (Except.ok (extend p r) : Except String ReplayState) := by
    cases alg : r.algorithm <;> simp only [alg] at he ⊢
    · change renoExpected r = pure r.after at he
      simp [he, require]; rfl
    · change checkCubic r = pure () at he
      simp only [he, pure_bind]; rfl
  unfold stepRow
  cases hk : p.lastKey
  all_goals
    try simp only [hp.ordered _ hk, require, ↓reduceIte, pure_bind]
  all_goals
    simp only [hd, hb, ha, pure_bind]
    cases hf : p.flows.get? r.flowId with
    | none =>
      simp only [require, hp.first hf, decide_true, ↓reduceIte, pure_bind] at finish ⊢
      exact finish
    | some f =>
      obtain ⟨u, a, m, s⟩ := hp.next f hf
      simp only [require, u, a, m, s, beq_self_eq_true, decide_true, Bool.and_self,
        ↓reduceIte, pure_bind] at finish ⊢
      exact finish

end TcpProof.Guard
