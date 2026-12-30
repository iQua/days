import Proof.Nscc.Spec

/-!
# How large the numbers of the controller become

This file is about the specification alone. `Admitted` is what a flow must meet, and `Room` what then holds in each of its
states. `Room` bounds each number by the bytes of the flow and the bytes of its events, so that the Rust can keep it in one word.
-/

namespace NsccProof

open NsccSpec

/-- The simulated time of a run with NSCC is below `2^41` ns. -/
def maxTimeNs : Nat := 2199023255551

/-- `alpha` times the target, Q16. -/
def slope (c : Config) : Nat := c.alphaQ16 * c.targetNs

/-- The most that one new byte adds to `incBytes`. -/
def most (c : Config) : Nat := max (slope c / 65536 + 1) c.fi

/-- `max_wnd` for the configured round trip. -/
def limit (c : Config) : Nat := c.maxWndAt c.baseRttNs

/-- What a flow must meet. `bytes` is its size, rounded up to 256. -/
structure Admitted (c : Config) (bytes : Nat) : Prop where
  valid : c.valid = true
  size : bytes ≤ 256 * 4294967295
  slope : slope c ≤ 18446744073709551615
  most : most c * bytes ≤ 9223372036854775807
  bdp : c.bdp * bytes ≤ 9223372036854775807
  window : 7 * limit c * c.targetNs ≤ 18446744073709551615

/-- The bounds of a valid configuration, one by one. -/
structure Ranges (c : Config) : Prop where
  link : 1 ≤ c.linkBps
  linkTop : c.linkBps ≤ 18446744073709551615
  mtu : 1 ≤ c.mtuBytes
  mtuTop : c.mtuBytes ≤ 4294967295
  base : 1 ≤ c.baseRttNs
  baseTop : c.baseRttNs ≤ 4294967295
  target : 1 ≤ c.targetNs
  targetTop : c.targetNs ≤ 4294967295
  window : limit c ≤ 4294967295

theorem ranges {c : Config} (h : c.valid = true) : Ranges c := by
  simp only [Config.valid, Bool.and_eq_true, decide_eq_true_eq, show maxU32 = 4294967295 from rfl,
    show maxU64 = 18446744073709551615 from rfl] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, -⟩, h10⟩ := h
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h10⟩

/-- What holds in each state of a flow with `bytes` bytes. `budget` is the sum of the bytes of all events so far. `fresh` is
the part of `receivedBytes` that has not raised `incBytes` and `fiCount` yet. -/
structure Room (c : Config) (bytes budget fresh : Nat) (s : State) : Prop where
  roomy : Roomy c s
  cwnd : s.cwnd ≤ limit c
  maxWnd : s.maxWnd ≤ limit c
  base : s.baseRttNs ≤ c.baseRttNs
  units : 256 * s.prevRcvdUnits ≤ bytes
  achieved : s.achievedBytes ≤ 256 * s.prevRcvdUnits
  received : s.receivedBytes ≤ 256 * s.prevRcvdUnits
  fiCount : s.fiCount + fresh ≤ 256 * s.prevRcvdUnits
  inc : s.incBytes + most c * fresh ≤ most c * s.receivedBytes
  ignored : s.bytesIgnored ≤ budget
  low : -(budget : Int) ≤ s.inflight
  high : s.inflight ≤ budget
  average : s.avgDelayQ16 ≤ 65536 * maxTimeNs

variable {c : Config} {bytes budget fresh : Nat} {s : State}

theorem maxWndAt_mono (c : Config) {a b : Nat} (h : a ≤ b) : c.maxWndAt a ≤ c.maxWndAt b := by
  have : 3 * c.linkBps * a / 16_000_000_000 ≤ 3 * c.linkBps * b / 16_000_000_000 :=
    Nat.div_le_div_right (Nat.mul_le_mul_left _ h)
  unfold Config.maxWndAt
  omega

theorem limit_mtu (c : Config) : c.mtuBytes ≤ limit c := Nat.le_max_left _ _

theorem room_init (c : Config) (bytes start : Nat) : Room c bytes 0 0 (init c start) where
  roomy := roomy_init c start
  cwnd := Nat.le_refl _
  maxWnd := Nat.le_refl _
  base := Nat.le_refl _
  units := Nat.zero_le _
  achieved := Nat.zero_le _
  received := Nat.zero_le _
  fiCount := Nat.le_refl _
  inc := Nat.le_refl _
  ignored := Nat.le_refl _
  low := by simp [init]
  high := by simp [init]
  average := Nat.zero_le _

/-- The bytes that wait are settled when nothing was added for them. -/
theorem Room.settled (h : Room c bytes budget fresh s) : Room c bytes budget 0 s :=
  { h with
    fiCount := by have := h.fiCount; omega
    inc := by have := h.inc; rw [Nat.mul_zero]; omega }

theorem Room.wider {more : Nat} (h : Room c bytes budget fresh s) (le : budget ≤ more) : Room c bytes more fresh s :=
  { h with
    ignored := Nat.le_trans h.ignored le
    low := by have := h.low; omega
    high := by have := h.high; omega }

/-! ## The counters of an ACK -/

/-- What each ACK does first. -/
def counted (units : Nat) (s : State) : State :=
  { s with
    prevRcvdUnits := max s.prevRcvdUnits units
    inflight := s.inflight - newlyRcvd units s.prevRcvdUnits
    bytesIgnored := s.bytesIgnored + newlyRcvd units s.prevRcvdUnits
    receivedBytes := s.receivedBytes + newlyRcvd units s.prevRcvdUnits
    achievedBytes := s.achievedBytes + newlyRcvd units s.prevRcvdUnits }

theorem room_counted (h : Room c bytes budget 0 s) {units : Nat} (known : 256 * units ≤ bytes) :
    Room c bytes (budget + newlyRcvd units s.prevRcvdUnits) (newlyRcvd units s.prevRcvdUnits) (counted units s) := by
  have grown : 256 * max s.prevRcvdUnits units = 256 * s.prevRcvdUnits + newlyRcvd units s.prevRcvdUnits := by
    unfold newlyRcvd; omega
  have h1 := h.units
  have h2 := h.achieved
  have h3 := h.received
  have h4 := h.fiCount
  have h5 := h.inc
  have h6 := h.ignored
  have h7 := h.low
  have h8 := h.high
  refine { h with roomy := h.roomy, units := ?_, achieved := ?_, received := ?_, fiCount := ?_, inc := ?_, ignored := ?_,
                  low := ?_, high := ?_ } <;> simp only [counted, grown]
  · omega
  · omega
  · omega
  · omega
  · rw [Nat.mul_add]; omega
  · omega
  · omega
  · omega

/-! ## The round trip and the delay -/

theorem room_updateBaseRtt (h : Room c bytes budget fresh s) (rtt : Nat) :
    Room c bytes budget fresh (updateBaseRtt c rtt s) := by
  have roomy := roomy_updateBaseRtt rtt h.roomy
  unfold updateBaseRtt at roomy ⊢
  split at roomy <;> rename_i less
  · rw [ite_eq_left less]
    have := h.base
    exact { h with roomy, base := by simp only; omega, maxWnd := maxWndAt_mono c (by omega) }
  · rw [ite_eq_right less]; exact h

theorem room_updateDelay (h : Room c bytes budget fresh s) {delay : Nat} (short : delay ≤ maxTimeNs) :
    Room c bytes budget fresh (updateDelay delay s) :=
  { h with
    roomy := h.roomy
    average := by
      have := h.average
      simp only [updateDelay, delayWeight, Q16, maxTimeNs] at *
      omega }

/-! ## Quick adapt -/

theorem room_quickAdapt (h : Room c bytes budget fresh s) (now : Nat) (l m : Bool) (d : Nat) :
    Room c bytes budget (if (quickAdapt c now l m d s).1 then 0 else fresh) (quickAdapt c now l m d s).2 := by
  have roomy := roomy_quickAdapt now l m d h.roomy
  have mtu := limit_mtu c
  have h1 := h.fiCount
  have h2 := h.maxWnd
  unfold quickAdapt at roomy ⊢
  split at roomy
  · rename_i ignored
    rw [ite_eq_left ignored]
    exact { h with roomy, received := Nat.zero_le _, fiCount := by simp only [ite_true]; omega,
                   inc := by simp }
  · rename_i ignored
    rw [ite_eq_right ignored]
    split at roomy
    · rename_i due
      rw [ite_eq_left due]
      dsimp only at roomy ⊢
      split at roomy
      · rename_i adapt
        rw [ite_eq_left adapt]
        exact { h with roomy, cwnd := by simp only; omega, achieved := Nat.zero_le _, received := Nat.zero_le _,
                       fiCount := by simp only [ite_true]; omega, inc := by simp, ignored := Nat.zero_le _ }
      · rename_i adapt
        rw [ite_eq_right adapt]
        exact { h with roomy, achieved := Nat.zero_le _ }
    · rename_i due
      rw [ite_eq_right due]
      exact h

/-! ## The reactions -/

theorem fair_le (c : Config) (n : Nat) : c.fi * n ≤ most c * n := Nat.mul_le_mul_right n (Nat.le_max_right _ _)

theorem proportional_le (c : Config) (n d : Nat) : c.alphaQ16 * n * (c.targetNs - d) / Q16 ≤ most c * n := by
  have h1 : c.alphaQ16 * n * (c.targetNs - d) ≤ slope c * n := by
    unfold slope
    calc c.alphaQ16 * n * (c.targetNs - d) ≤ c.alphaQ16 * n * c.targetNs := Nat.mul_le_mul_left _ (Nat.sub_le _ _)
      _ = c.alphaQ16 * c.targetNs * n := by rw [Nat.mul_right_comm]
  have h2 : slope c ≤ (slope c / 65536 + 1) * 65536 := by omega
  have h3 : slope c * n ≤ (slope c / 65536 + 1) * n * 65536 := by
    rw [Nat.mul_right_comm]; exact Nat.mul_le_mul_right n h2
  have h4 : (slope c / 65536 + 1) * n ≤ most c * n := Nat.mul_le_mul_right n (Nat.le_max_left _ _)
  calc c.alphaQ16 * n * (c.targetNs - d) / Q16 ≤ (slope c / 65536 + 1) * n * 65536 / 65536 :=
        Nat.div_le_div_right (Nat.le_trans h1 h3)
    _ = (slope c / 65536 + 1) * n := Nat.mul_div_cancel _ (by decide)
    _ ≤ _ := h4

/-- After the fast increase the new bytes are in `fiCount`, and not yet in `incBytes`. -/
theorem room_fastIncrease (h : Room c bytes budget fresh s) (d : Nat) :
    Room c bytes budget 0 (fastIncrease c fresh d s) ∧
      (fastIncrease c fresh d s).incBytes + most c * fresh ≤ most c * (fastIncrease c fresh d s).receivedBytes := by
  obtain ⟨r1, r2⟩ := h.roomy
  have h1 := h.fiCount
  have h2 := h.maxWnd
  have h3 := h.inc
  unfold fastIncrease
  split
  · dsimp only
    split
    · refine ⟨{ h with roomy := ⟨by simp only; omega, r2⟩, cwnd := by simp only; omega, fiCount := by simp only; omega,
                       inc := by simp only; omega }, h3⟩
    · exact ⟨{ h with roomy := h.roomy, fiCount := by simp only; omega, inc := by simp only; omega }, h3⟩
  · exact ⟨{ h with roomy := h.roomy, fiCount := by simp only; omega, inc := by simp only; omega }, h3⟩

theorem room_proportionalIncrease (h : Room c bytes budget fresh s) (d : Nat) :
    Room c bytes budget 0 (proportionalIncrease c fresh d s) := by
  obtain ⟨fast, inc⟩ := room_fastIncrease h d
  have := proportional_le c fresh d
  unfold proportionalIncrease
  dsimp only
  split
  · exact fast
  · exact { fast with roomy := fast.roomy, inc := by simp only; omega }

theorem room_fairIncrease (h : Room c bytes budget fresh s) : Room c bytes budget 0 (fairIncrease c fresh s) := by
  have h1 := h.inc
  have h2 := h.fiCount
  have := fair_le c fresh
  exact { h with roomy := h.roomy, fiCount := by simp only [fairIncrease]; omega, inc := by simp only [fairIncrease]; omega }

theorem decreased_le (cwnd avg target : Nat) (above : target < avg) : decreased cwnd avg target ≤ cwnd := by
  unfold decreased
  have : cwnd * (avg + 4 * target) / (5 * avg) ≤ cwnd := by
    apply Nat.div_le_of_le_mul
    rw [Nat.mul_comm (5 * avg)]
    exact Nat.mul_le_mul_left _ (by omega)
  omega

theorem room_multiplicativeDecrease (h : Room c bytes budget fresh s) (now : Nat) :
    Room c bytes budget 0 (multiplicativeDecrease c now s) := by
  have roomy := roomy_multiplicativeDecrease now h.roomy
  have mtu := limit_mtu c
  have h1 := h.cwnd
  have h2 := h.inc
  unfold multiplicativeDecrease at roomy ⊢
  dsimp only at roomy ⊢
  split at roomy
  · rename_i less
    rw [ite_eq_left less]
    have := decreased_le s.cwnd _ _ less.1
    exact { h with roomy, cwnd := by simp only at this ⊢; omega, fiCount := by simp, inc := by simp only; omega }
  · rename_i less
    rw [ite_eq_right less]
    exact { h with roomy, fiCount := by simp, inc := by simp only; omega }

/-- The four cases (UE 1.1, p. 484). -/
def react (c : Config) (now newly delay : Nat) (marked : Bool) (s : State) : State :=
  match marked, decide (c.targetNs ≤ delay) with
  | false, true => fairIncrease c newly s
  | false, false => proportionalIncrease c newly delay s
  | true, true => multiplicativeDecrease c now s
  | true, false => s

theorem room_react (h : Room c bytes budget fresh s) (now delay : Nat) (marked : Bool) :
    Room c bytes budget 0 (react c now fresh delay marked s) := by
  unfold react
  split
  · exact room_fairIncrease h
  · exact room_proportionalIncrease h delay
  · exact room_multiplicativeDecrease h now
  · exact h.settled

/-! ## The increase is applied -/

/-- `fulfill_adjustment`, if it is time. -/
def fulfillDue (c : Config) (now : Nat) (s : State) : State :=
  if c.adjustPeriodNs ≤ now - s.lastAdjustNs ∨ c.adjustBytes < s.receivedBytes then fulfill c now s else s

theorem room_fulfillDue (h : Room c bytes budget 0 s) (now : Nat) : Room c bytes budget 0 (fulfillDue c now s) := by
  have h1 := h.maxWnd
  unfold fulfillDue
  split
  · exact { h with roomy := roomy_fulfill now h.roomy, cwnd := by simp only [fulfill]; omega, received := Nat.zero_le _,
                   inc := by simp [fulfill] }
  · exact h

/-! ## Losses and packets that leave -/

theorem room_lost (h : Room c bytes budget 0 s) (size : Nat) : Room c bytes (budget + size) 0 (onInferredLoss c size s) := by
  have mtu := limit_mtu c
  have h1 := h.cwnd
  have h2 := h.ignored
  have h3 := h.low
  have h4 := h.high
  exact { h with
    roomy := roomy_onInferredLoss size h.roomy
    cwnd := by simp only [onInferredLoss, lessOne]; omega
    ignored := by simp only [onInferredLoss]; omega
    low := by simp only [onInferredLoss]; omega
    high := by simp only [onInferredLoss]; omega }

theorem room_onSend (h : Room c bytes budget fresh s) (size : Nat) : Room c bytes (budget + size) fresh (onSend size s) := by
  have h2 := h.ignored
  have h3 := h.low
  have h4 := h.high
  exact { h with roomy := h.roomy, ignored := by simp only [onSend]; omega, low := by simp only [onSend]; omega,
                 high := by simp only [onSend]; omega }

theorem onUnmark_eq (size : Nat) (s : State) : onUnmark size s = onSend size s := rfl

/-! ## The steps are these parts -/

/-- The part of `onAck` after a valid round trip. -/
def answer (c : Config) (now newly rtt : Nat) (marked : Bool) (s : State) : State :=
  let s := updateBaseRtt c rtt s
  let delay := rtt - s.baseRttNs
  let q := quickAdapt c now false marked delay (updateDelay delay s)
  if q.1 then q.2 else fulfillDue c now (react c now newly delay marked q.2)

theorem onAck_eq (c : Config) (now : Nat) (a : Ack) (s : State) :
    onAck c now a s =
      match a.record.bind fun r => calculateRtt r now a.serviceNs a.retx with
      | none => counted a.rcvdUnits s
      | some rtt => answer c now (newlyRcvd a.rcvdUnits s.prevRcvdUnits) rtt a.marked (counted a.rcvdUnits s) := by
  unfold onAck
  dsimp only
  generalize a.record.bind _ = sample
  cases sample <;> rfl

theorem room_answer (h : Room c bytes budget fresh s) (now rtt : Nat) (marked : Bool) (short : rtt ≤ maxTimeNs) :
    Room c bytes budget 0 (answer c now fresh rtt marked s) := by
  unfold answer
  dsimp only
  have h1 := room_quickAdapt (room_updateDelay (room_updateBaseRtt h rtt) (delay := rtt - (updateBaseRtt c rtt s).baseRttNs)
    (by omega)) now false marked (rtt - (updateBaseRtt c rtt s).baseRttNs)
  split at h1
  · rename_i done; rw [ite_eq_left done]; exact h1
  · rename_i done; rw [ite_eq_right done]; exact room_fulfillDue (room_react h1 now _ marked) now

/-- What `onNack` does before quick adapt, for a round trip that is already chosen. -/
def nacked (c : Config) (size : Nat) (rtt : Option Nat) (s : State) : State :=
  let s := { s with inflight := s.inflight - size }
  let s := updateDelay c.baseRttNs (rtt.elim s fun r => updateBaseRtt c r s)
  { s with bytesIgnored := s.bytesIgnored + size, triggerQa := true }

theorem onNack_eq (c : Config) (now : Nat) (n : Nack) (s : State) :
    onNack c now n s =
      let q := quickAdapt c now true true 0 (nacked c n.bytes (calculateRtt n.record now 0 n.retx) s)
      if q.1 then q.2 else { q.2 with cwnd := lessOne c n.bytes q.2.cwnd } := by
  unfold onNack nacked
  dsimp only
  cases calculateRtt n.record now 0 n.retx <;> rfl

theorem room_nacked (valid : c.valid = true) (h : Room c bytes budget 0 s) (size : Nat) (rtt : Option Nat) :
    Room c bytes (budget + size) 0 (nacked c size rtt s) := by
  have h2 := h.ignored
  have h3 := h.low
  have h4 := h.high
  have base := (ranges valid).baseTop
  have less : Room c bytes (budget + size) 0 { s with inflight := s.inflight - size } :=
    { h with roomy := h.roomy, ignored := by simp only; omega, low := by simp only; omega, high := by simp only; omega }
  have timed : Room c bytes (budget + size) 0 (updateDelay c.baseRttNs
      (rtt.elim { s with inflight := s.inflight - size } fun r => updateBaseRtt c r { s with inflight := s.inflight - size })) := by
    apply room_updateDelay
    · cases rtt with
      | none => exact less
      | some r => exact room_updateBaseRtt less r
    · unfold maxTimeNs; omega
  have same : (updateDelay c.baseRttNs (rtt.elim { s with inflight := s.inflight - size }
      fun r => updateBaseRtt c r { s with inflight := s.inflight - size })).bytesIgnored = s.bytesIgnored := by
    cases rtt with
    | none => rfl
    | some r => simp only [Option.elim, updateDelay, updateBaseRtt]; split <;> rfl
  exact { timed with roomy := timed.roomy, ignored := by simp only [nacked, same]; omega }

theorem room_onNack (valid : c.valid = true) (h : Room c bytes budget 0 s) (now : Nat) (n : Nack) :
    Room c bytes (budget + n.bytes) 0 (onNack c now n s) := by
  rw [onNack_eq]
  dsimp only
  have h1 := room_quickAdapt (room_nacked valid h n.bytes (calculateRtt n.record now 0 n.retx)) now true true 0
  rw [ite_self] at h1
  split
  · exact h1
  · have mtu := limit_mtu c
    have h2 := h1.cwnd
    exact { h1 with roomy := ⟨Nat.le_max_right _ _, h1.roomy.2⟩, cwnd := by simp only [lessOne]; omega }

end NsccProof
