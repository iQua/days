import Proof.Tcp.GuardCubic

/-! Agreement on advancing ACKs, including the two ways to enter a CUBIC
epoch and an ACK that only partly covers the recovery window. -/
namespace TcpProof.Guard

open TcpSpec TcpHost LeanGuard.Shared LeanGuard.Days.TcpEventLog

set_option maxHeartbeats 600000

def progressed (s : Cubic) (sample ack : ℕ) : Cubic :=
  { s with dupacks := 0, srtt := smooth s.srtt sample, recover := passed s.recover ack }

theorem progress_view (s : Cubic) (sample ack : ℕ) (hs : s.srtt ≤ word) (ht : sample ≤ word) :
    { (onProgress (cubic s) ack) with srttNs := updatedSrtt (cubic s).srttNs sample } =
      cubic (progressed s sample ack) := by
  simp only [onProgress, cubic, progressed, pass, smooth_eq _ _ hs ht]

theorem window_view (s : Cubic) (w : ℕ) :
    setCubicWindow (cubic s) s.smss w s.ssthresh = cubic { s with cwnd := w } := rfl

theorem grow_view (s : Cubic) (now a : ℕ) :
    s.grow now a = grown (if s.epoch = word then s.start now else s) now a := rfl

theorem grow_progress (s : Cubic) (sample ack t a : ℕ) :
    let z := { s with dupacks := 0, srtt := smooth s.srtt sample }
    let e := z.grow t a
    { e with recover := passed e.recover ack } = (progressed s sample ack).grow t a := by
  simp only [grow_view, progressed]
  split <;> simp only [grown, estimate, Cubic.start]

theorem choose_epoch (z : Cubic) (r : Row)
    (hp : z.phase = .avoidance)
    (hk : r.after.kNs = (if z.epoch = word then z.start r.timeNs else z).k) :
    (if (cubic z).epochStartNs.isNone then startCubicEpoch r (cubic z) else pure (cubic z)) =
      pure (cubic (if z.epoch = word then z.start r.timeNs else z)) := by
  by_cases he : z.epoch = word
  · simp only [he, ↓reduceIte] at hk ⊢
    have hz : {z with phase := .avoidance} = z := by rw [← hp]
    simp only [no_epoch, Option.isNone, ↓reduceIte, start _ _ hk, hz]
  · have some : encodedEpoch z.epoch = Option.some z.epoch := by
      simp [encodedEpoch, show maxU64 = word by rfl, he]
    simp only [some, Option.isNone, Bool.false_eq_true, he, ↓reduceIte]

theorem avoidance (z : Cubic) (r : Row) (a : ℕ)
    (hp : z.phase = .avoidance) (ht : r.timeNs ≤ word)
    (hw : seg ≤ z.cwnd ∧ z.cwnd ≤ maxWindow) (hx : z.wmax ≤ maxWindow)
    (ha : r.after = cubic (z.grow r.timeNs a)) :
    (do
      let e ← if (cubic z).epochStartNs.isNone then startCubicEpoch r (cubic z) else pure (cubic z)
      let d := r.timeNs - e.epochStartNs.getD r.timeNs
      let curve := cubicWindow e.wMaxScaled e.kNs
      let w := tcpFriendlyWindow e a
      let n := if curve d < w then max z.cwnd w else
        cubicAckStep z.cwnd (curve (saturatingAdd d e.srttNs))
      require r.srcLine (r.after =
        setCubicWindow { e with caCredit := w } z.smss n z.ssthresh)
        "CUBIC congestion-avoidance transition mismatch") = .ok () := by
  let e := if z.epoch = word then z.start r.timeNs else z
  have cw : e.cwnd = z.cwnd := by unfold e; split <;> rfl
  have mx : e.wmax ≤ maxWindow := by
    simp only [e, Cubic.start]
    split_ifs <;> first | exact hw.2 | exact hx
  have k : r.after.kNs = e.k := by rewrite [ha, grow_view]; rfl
  have g := grown_eq e r.timeNs a ht (by rw [cw]; exact hw.1) mx
  have m : e.smss = z.smss := by unfold e; split <;> rfl
  have b : e.ssthresh = z.ssthresh := by unfold e; split <;> rfl
  simp only [cw, m, b] at g
  have step := choose_epoch z r hp k
  by_cases he : (encodedEpoch z.epoch).isNone = true
  · simp only [he, ↓reduceIte] at step ⊢
    rewrite [step, pure_bind]
    apply confirm
    rewrite [ha, grow_view]
    exact g.symm
  · simp only [he] at step ⊢
    have neq : z.epoch ≠ word := by intro h; rw [h, no_epoch] at he; exact he rfl
    apply confirm
    rewrite [ha, grow_view]
    unfold e at g
    simp only [neq, ↓reduceIte] at g ⊢
    exact g.symm

theorem finish_epoch (z : Cubic) (r : Row) (msg : String)
    (ha : r.after = cubic ({z with phase := .avoidance}.start r.timeNs)) :
    (do
      let t ← startCubicEpoch r (cubic z)
      require r.srcLine (r.after = t) msg) = .ok () := by
  have hk : r.after.kNs = (z.start r.timeNs).k := by rewrite [ha]; rfl
  rewrite [start z r hk, pure_bind]
  exact confirm ha

theorem cubic_new (s : Cubic) (r : Row) (bytes sample flight ack : ℕ) (ece : Bool)
    (b : r.before = cubic s) (m : r.mssBytes = s.smss)
    (a : r.after = cubic (s.newAck bytes r.timeNs sample ack))
    (ab : 0 < bytes) (sp : 0 < sample) (sb : sample ≤ word)
    (st : s.srtt ≤ word) (ht : r.timeNs ≤ word)
    (hw : seg ≤ s.cwnd ∧ s.cwnd ≤ maxWindow) (hx : s.wmax ≤ maxWindow)
    (hr : s.phase = .recovery → seg ≤ s.ssthresh ∧ s.ssthresh ≤ maxWindow) :
    checkCubic (row r (.progress bytes sample flight ack ece)) = .ok () := by
  have req : require r.srcLine (bytes > 0 && sample > 0)
      "new ACK requires positive byte and RTT inputs" = pure () := by simp [require, ab, sp]
  simp only [row, checkCubic, requireSome, pure_bind, req, m, b,
    progress_view s sample ack st sb, conversion]
  let l := row {r with before := cubic s, mssBytes := s.smss} (.progress bytes sample flight ack ece)
  cases hp : s.phase
  · simp only [phase, show scale = seg by rfl, show maxCubicWindow = maxWindow by rfl,
      min_comm seg (toSeg bytes s.smss)]
    simp only [Cubic.newAck, hp] at a
    generalize toSeg bytes s.smss = x at a ⊢
    by_cases he : s.ssthresh ≤ min (s.cwnd + min x seg) maxWindow
    · simp only [ge_iff_le, he, ↓reduceIte] at a ⊢
      simp only [Cubic.start] at a
      exact finish_epoch {progressed s sample ack with cwnd := min (s.cwnd + min x seg) maxWindow} l _ a
    · simp only [ge_iff_le, he, ↓reduceIte] at a ⊢
      simp only [progressed, setCubicWindow, cubic, hp] at a ⊢
      exact confirm a
  · simp only [phase]
    simp only [Cubic.newAck, hp] at a
    simp only [← hp] at a
    rewrite [grow_progress s sample ack r.timeNs (toSeg bytes s.smss)] at a
    have good := avoidance (progressed s sample ack) l
      (toSeg bytes s.smss) hp ht hw hx a
    dsimp only [l, row, progressed, onProgress] at good ⊢
    simp only [pass, smooth_eq s.srtt sample st sb]
    exact good
  · obtain ⟨lo, hi⟩ := hr hp
    simp only [phase, fullAck, bne_iff_ne, Bool.and_eq_true, decide_eq_true_eq,
      debit, show scale = seg by rfl]
    simp only [Cubic.newAck, hp, full, min_eq_left hi, max_eq_right lo] at a
    by_cases he : s.recover ≠ 0 ∧ s.recover ≤ ack
    · simp only [ge_iff_le, and_true, he.2, show (s.recover ≠ 0) = True from eq_true he.1, ↓reduceIte] at a ⊢
      simp only [Cubic.start] at a
      exact finish_epoch {progressed s sample ack with cwnd := s.ssthresh} l _ a
    · simp only [ge_iff_le, he, ↓reduceIte] at a ⊢
      simp only [progressed, setCubicWindow, cubic, hp] at a ⊢
      exact confirm a

end TcpProof.Guard
