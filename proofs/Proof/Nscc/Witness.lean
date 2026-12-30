import Proof.Nscc.Config
import Proof.Nscc.Pack
import Proof.Nscc.Sender

/-!
# A run of NSCC with a timeout, two NACKs and a late ACK

The scalar run of `tests/nscc/witness.toml` has a pair of three packets. The headers of the first two are cut. `replay` gives all
its states from the specification: only the schedule, the two cuts and the deliveries without a mark are inputs. The four replies
leave their host at once, so their service time is zero.

`Realized` is about three of these events: the timeout, the NACK that queues its packet, and the late ACK that takes the short
packet off the list of repairs. There the translated Rust functions, called on the captured states, give the captured controller.
-/

namespace NsccProof.Witness

open Aeneas Aeneas.Std Result Protocols RustTime RustTime.event RustTime.image NsccSpec
open SelectiveProof (SenderInv sliceSet sliceBit bitAt wordVal RingInv selectiveConfig selectiveSenderState)

structure Row where
  una : Nat
  high : Nat
  acked : Nat
  pending : Nat
  generation : Nat
  deadline : Nat
  retry : Nat
  resent : Nat
  often : Nat
  control : NsccSpec.State
deriving DecidableEq

structure Frame where
  now : Nat
  stop : Nat
  psn : Nat
  bytes : Nat
  again : Bool
deriving DecidableEq

structure Trim where
  now : Nat
  psn : Nat
  sent : Nat
  bytes : Nat
  again : Bool
deriving DecidableEq

structure Reply where
  arrival : Nat
  feedback : Nat
  psn : Nat
  bytes : Nat
  sent : Nat
  again : Bool
  ce : Bool
  received : Nat
  expected : Nat
  bitmap : Nat
  units : Nat
  stamp : Nat
deriving DecidableEq

structure Capture where
  flow : Nat
  times : List Nat
  states : List Row
  frames : List Frame
  nacks : List Trim
  acks : List Reply
  resume : Row
deriving DecidableEq

def config : NsccSpec.Config :=
  { linkBps := 100_000_000_000, mtuBytes := 4000, baseRttNs := 5400,
    targetNs := 4000, qaThresholdNs := some 21600 }

def pair : SelectiveSpec.Config :=
  { sender :=
      { mtuBytes := 4000, totalBytes := 9000, rtoNs := 4500, windowBytes := 0, variableWindow := false,
        maximumRateBps := 100_000_000_000, initialRateBps := 100_000_000_000, congestionControl := .none },
    ackSizeBytes := 64, reorderPackets := 64, retryLimit := 12 }

def bits (ords : List Nat) : Nat := (ords.map fun i => 2 ^ i).sum

-- Ring bits survive an ACK until the slot is used for a fresh ordinal.
def row (s : Sender) (resent often : List Nat) : Row :=
  let r := s.recovery
  { una := r.unaOrd, high := r.highOrd, acked := bits r.acked, pending := bits r.pendingRepairs,
    generation := (r.activeTimer.map (·.generation)).getD 0, deadline := (r.activeTimer.map (·.deadlineNs)).getD 0,
    retry := r.retryCount, resent := bits resent, often := bits often, control := s.control }

def send (s : Sender) (now stop : Nat) : Option (Sender × Frame) := do
  let (next, e, _) ← frame pair config now stop 100000 s
  return (next, ⟨now, stop, e.psn, e.bytes, e.retransmission⟩)

def trim (s : Sender) (f : Frame) (now : Nat) : Option (Sender × Trim) := do
  let (next, _) ← nack pair config now 100000 .trimmed f.again
    { targetOrd := f.psn / 4000, targetPsn := f.psn, ceEcho := false } s
  return (next, ⟨now, f.psn, f.now, f.bytes, f.again⟩)

def receive (s : Sender) (r : SelectiveSpec.ReceiverState) (before : Nat) (f : Frame)
    (arrival feedback : Nat) : Option (Sender × SelectiveSpec.ReceiverState × Reply) := do
  let rx ← SelectiveSpec.onData 4000 9000 64 r { psn := f.psn, bytes := f.bytes, ce := false }
  let a ← rx.reply
  let received := countRcvd before f.bytes rx.action
  let units := rcvdUnits received
  let (next, _) ← ack pair config feedback 100000
    { sack := a, rcvdUnits := units, serviceNs := 0, retx := f.again } s
  let offset := (a.triggerOrd + 65536 - a.cackOrd) % 65536
  let stamp := offset * 2^48 + (if f.again then 2^43 else 0) + 2^41 + f.now
  return (next, rx.state, ⟨arrival, feedback, f.psn, f.bytes, f.now, f.again, a.ceEcho,
    received, a.cackOrd, a.sackBitmap, units, stamp⟩)

def replay : Option Capture := do
  let start := initSender config 0 false
  let (s1, f0) ← send (tick pair config 0 100000 start) 0 320
  let (s2, f1) ← send s1 320 640
  let (s3, tail) ← send s2 640 720
  let lost := (timeout pair config 4500 100000 1 s3).1
  let (idle, n0) ← trim lost f0 4676
  let (s6, r0) ← send idle 4820 5140
  let (s7, r1) ← send s6 5140 5460
  let (queued, n1) ← trim s7 f1 5316
  let (repair, r2) ← send queued 5460 5780
  let (late, rx1, a0) ← receive repair SelectiveSpec.initialReceiver 0 tail 3692 5716
  let (afterZero, rx2, a1) ← receive late rx1 a0.received r0 8100 10124
  let (completePair, rx3, a2) ← receive afterZero rx2 a1.received r1 8420 10444
  let (afterDuplicate, _, a3) ← receive completePair rx3 a2.received r2 8740 10764
  return {
    flow := 2
    times := [0,320,640,4500,4676,4820,5140,5316,5460,5716,10124,10444,10764]
    states := [row start [] [], row s1 [] [], row s2 [] [], row s3 [] [], row lost [] [], row idle [] [],
      row s6 [0] [], row s7 [0,1] [], row queued [0,1] [], row repair [0,1] [1],
      row late [0,1] [1], row afterZero [0,1] [1], row completePair [0,1] [1], row afterDuplicate [0,1] [1]]
    frames := [f0,f1,tail,r0,r1,r2]
    nacks := [n0,n1]
    acks := [a0,a1,a2,a3]
    resume := row repair [0,1] [1] }

/-! ## The stored states -/

private def u (n : Nat) : U64 := ⟨BitVec.ofNat 64 n⟩
private def w (n : Nat) : U32 := ⟨BitVec.ofNat 32 n⟩
private def i (n : Int) : I64 := ⟨BitVec.ofInt 64 n⟩

private theorem room : 1 ≤ Usize.max := by scalar_tac

private def word (n : Nat) : Slice U64 := Slice.from [u n] room

def nsccConfig : nscc.NsccConfig :=
  { link_bps := u config.linkBps, mtu_bytes := u config.mtuBytes, base_rtt_ns := u config.baseRttNs, target_ns := u config.targetNs
    qa_threshold_ns := u 21600, bdp_bytes := u config.bdp, fair_increase := u config.fi, proportional_q16 := u config.alphaQ16
    eta_bytes := u config.eta }

def Row.sender (x : Row) : nscc.NsccSender where
  flow := u 2
  config := nsccConfig
  resent := word x.resent
  resent_often := word x.often
  state :=
    { cwnd := u x.control.cwnd, inflight := i x.control.inflight, base_rtt_ns := u x.control.baseRttNs
      max_wnd := u x.control.maxWnd, achieved_bytes := u x.control.achievedBytes, received_bytes := u x.control.receivedBytes
      fi_count := u x.control.fiCount, qa_end_ns := u x.control.qaEndNs, bytes_to_ignore := u x.control.bytesToIgnore
      bytes_ignored := u x.control.bytesIgnored, inc_bytes := u x.control.incBytes, last_adjust_ns := u x.control.lastAdjustNs
      last_dec_ns := u x.control.lastDecNs, avg_delay_q16 := u x.control.avgDelayQ16, prev_rcvd_units := u x.control.prevRcvdUnits
      trigger_qa := x.control.triggerQa, increase_mode := x.control.increaseMode }

/-- The sender of selective recovery. The capture has no cursor, and no result depends on it. -/
def Row.selective (x : Row) : roce_selective.RoceSelectiveSenderState where
  flow := u 2
  reorder_packets := w 64
  retry_limit := w 12
  una_ord := u x.una
  high_ord := u x.high
  acked := word x.acked
  pending_repairs := word x.pending
  pending_repair_count := w (SelectiveProof.popcountNat 64 x.pending)
  repair_cursor := u x.una
  timer_generation := u x.generation
  active_timer_generation := u x.generation
  retry_count := w x.retry
  exhausted := false
  first_send_time_ns := some (u 0)

def Row.pair (x : Row) : RoceGenerator where
  pacer := { first_pacing_time_ns := u 0, pacing_interval_ns := u 320, mtu_bytes := u 4000, total_bytes := u 9000 }
  controller :=
    { config :=
        { initial_rate_bps := u 0, minimum_rate_bps := u 0, maximum_rate_bps := u 0, additive_rate_bps := u 0, hyper_rate_bps := u 0
          g_q63 := u 0, alpha_interval_ns := u 0, decrease_interval_ns := u 0, increase_interval_ns := u 0
          fast_recovery_steps := w 0, clamp_target_rate := false }
      alpha_q63 := u 0, current_rate_bps := u 0, target_rate_bps := u 0, next_alpha_ns := u 0, next_decrease_ns := u 0
      next_increase_ns := u 0, stage := w 0, armed := false, alpha_pending := false, decrease_pending := false
      increase_armed := false }
  pacing_timer_payload := u 0
  next_psn := u (min 9000 (4000 * x.high))
  snd_una := u (min 9000 (4000 * x.una))
  rto_deadline_ns := u x.deadline
  rto_ns := u 4500
  window_bytes := u 0
  pacer_armed := false
  variable_window := false
  congestion_control := .Nscc

def Row.flow (x : Row) : FlowGeneratorState where
  flow := u 2
  packets_emitted := u x.high
  bytes_emitted := u (min 9000 (4000 * x.high))
  next_emission := { status := .Blocked, departure_time_ns := u 0, payload := u 0 }
  rng_state := u 0
  feedback := { arrivals := u 0, outstanding_bytes := u 0, unacknowledged_bytes := u 0 }
  kind := .Roce x.pair

/-- The sender of the specification, with the records of its packets. -/
def Row.spec (x : Row) (records : List (Nat × SendRecord)) : Sender :=
  ⟨selectiveSenderState x.flow x.pair x.selective, x.control, records⟩

/-- The first word of the ring holds the whole window. -/
private theorem ring {n lo hi : Nat} (order : lo ≤ hi) (top : hi ≤ 64)
    (inside : ∀ b < 64, sliceBit (word n) 0 b = true → lo ≤ b ∧ b < hi) : RingInv (word n) lo hi := by
  have one : (word n).length = 1 := by simp [word, Slice.length]
  refine ⟨by rw [one]; decide, by rw [one]; decide, order, by rw [one]; omega, fun k small b bits set => ?_⟩
  obtain rfl : k = 0 := by omega
  obtain ⟨low, high⟩ := inside b bits set
  exact ⟨b, low, high, by rw [one, Nat.mod_one], Nat.mod_eq_of_lt bits⟩

private theorem bit (n ord : Nat) : bitOf (word n) ord = sliceBit (word n) 0 (ord % 64) := by
  have one : (word n).length = 1 := by simp [word, Slice.length]
  rw [bitOf, one, Nat.mod_one]

private theorem config_eq : configOf nsccConfig = config := by decide +kernel

private theorem good : Good nsccConfig 9216 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [config_eq]; exact ⟨by decide, by decide, by decide, by decide, by decide, by decide⟩
  all_goals decide +kernel

/-- What a state must satisfy so that the steps apply. Each part is a computation. -/
private theorem stands {x : Row} {budget : Nat} {records : List (Nat × SendRecord)} (inv : SenderInv x.flow x.pair x.selective)
    (state : stateOf x.sender.state = x.control) (room : Room config 9216 budget 0 x.control)
    (nested : ∀ b < 64, sliceBit (word x.often) 0 b = true → sliceBit (word x.resent) 0 b = true)
    (high : x.selective.high_ord.val ≤ 64)
    (few : ∀ ord < 64, ((x.spec records).record ord).map (·.resends) =
      if x.selective.una_ord.val ≤ ord ∧ ord < x.selective.high_ord.val ∧
        SelectiveSpec.mem ord (x.spec records).recovery.acked = false then some (resendsOf x.sender ord) else none)
    (names : ∀ p ∈ records, p.1 < 64) :
    Stands x.flow x.pair x.selective x.sender 9216 budget (x.spec records) := by
  refine ⟨inv, good, rfl, rfl, state.symm, by rw [state, show configOf x.sender.config = config from config_eq]; exact room,
    ⟨by simp [Row.selective, word, Slice.length], by simp [Row.selective, word, Slice.length], rfl, rfl, fun ord set => ?_⟩,
    fun ord => ?_⟩
  · rw [show x.sender.resent_often = word x.often from rfl, bit] at set
    rw [show x.sender.resent = word x.resent from rfl, bit]
    exact nested _ (Nat.mod_lt _ (by decide)) set
  · rcases Nat.lt_or_ge ord 64 with low | far
    · exact few ord low
    · rw [ite_eq_right (by omega)]
      have : (x.spec records).record ord = none := by
        simp only [Sender.record, Row.spec, Option.map_eq_none_iff, List.find?_eq_none, decide_eq_true_eq]
        intro p at_ is
        have := names p at_
        omega
      rw [this]
      rfl

/-- The invariant of selective recovery, for a state with numbers. -/
local macro "sound" : tactic => `(tactic| exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
  by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
  by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
  ring (by decide +kernel) (by decide +kernel) (by decide +kernel), ring (by decide +kernel) (by decide +kernel) (by decide +kernel),
  ⟨by decide +kernel, by decide +kernel⟩, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
  by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩)

local macro "roomy" : tactic => `(tactic| exact ⟨⟨by decide +kernel, by decide +kernel⟩,
  by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
  by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩)

/-! ## The six states around the three events -/

private def sent : Row where
  una := 0
  high := 3
  acked := 0
  pending := 0
  generation := 1
  deadline := 4500
  retry := 0
  resent := 0
  often := 0
  control := { init config 0 with inflight := 9000 }

private def lost : Row :=
  { sent with
    pending := 7, generation := 2, deadline := 13500, retry := 1
    control := { sent.control with cwnd := 92250, inflight := 0, bytesIgnored := 9000 } }

private def again : Row :=
  { lost with pending := 4, resent := 3, control := { lost.control with inflight := 8000 } }

private def queued : Row :=
  { again with
    pending := 6, generation := 3, deadline := 14316
    control :=
      { again.control with
        cwnd := 88250, inflight := 4000, triggerQa := true, qaEndNs := 14716, bytesIgnored := 13000, avgDelayQ16 := 4423680 } }

private def repaired : Row :=
  { queued with pending := 4, often := 2, control := { queued.control with inflight := 8000 } }

private def late : Row :=
  { repaired with
    acked := 4, pending := 0
    control :=
      { repaired.control with
        cwnd := 88547, inflight := 7976, baseRttNs := 5076, maxWnd := 95175, achievedBytes := 1024, fiCount := 1024
        bytesIgnored := 14024, lastAdjustNs := 5716, avgDelayQ16 := 4368384, prevRcvdUnits := 4 } }

private def second : Trim := ⟨5316, 4000, 320, 4000, false⟩

private def first : Reply := ⟨3692, 5716, 8000, 1000, 640, false, false, 1000, 0, 4, 4, 565148976677504⟩

/-! The kernel does not reduce the two list operations with two lists that shrink. These do the same with a counter. -/

private def differ : Nat → List Nat → List Nat → List Nat
  | 0, _, _ => []
  | _ + 1, [], _ => []
  | _ + 1, xs, [] => xs
  | k + 1, x :: xs, y :: ys => if x < y then x :: differ k xs (y :: ys) else if x = y then differ k xs ys else differ k (x :: xs) ys

private def unite : Nat → List Nat → List Nat → List Nat
  | 0, _, _ => []
  | _ + 1, [], ys => ys
  | _ + 1, xs, [] => xs
  | k + 1, x :: xs, y :: ys =>
    if x < y then x :: unite k xs (y :: ys) else if x = y then x :: unite k xs ys else y :: unite k (x :: xs) ys

private theorem differ_eq (k : Nat) (xs ys : List Nat) (enough : xs.length + ys.length < k) :
    differ k xs ys = SelectiveSpec.diffOrd xs ys := by
  induction k generalizing xs ys with
  | zero => omega
  | succ k ih =>
    cases xs with
    | nil => simp [differ, SelectiveSpec.diffOrd]
    | cons x xs =>
      cases ys with
      | nil => simp [differ, SelectiveSpec.diffOrd]
      | cons y ys =>
        simp only [List.length_cons] at enough
        rw [differ, SelectiveSpec.diffOrd, ih xs (y :: ys) (by simp only [List.length_cons]; omega), ih xs ys (by omega),
          ih (x :: xs) ys (by simp only [List.length_cons]; omega)]

private theorem unite_eq (k : Nat) (xs ys : List Nat) (enough : xs.length + ys.length < k) :
    unite k xs ys = SelectiveSpec.unionOrd xs ys := by
  induction k generalizing xs ys with
  | zero => omega
  | succ k ih =>
    cases xs with
    | nil => simp [unite, SelectiveSpec.unionOrd]
    | cons x xs =>
      cases ys with
      | nil => simp [unite, SelectiveSpec.unionOrd]
      | cons y ys =>
        simp only [List.length_cons] at enough
        rw [unite, SelectiveSpec.unionOrd, ih xs (y :: ys) (by simp only [List.length_cons]; omega), ih xs ys (by omega),
          ih (x :: xs) ys (by simp only [List.length_cons]; omega)]

private theorem differ_is : SelectiveSpec.diffOrd = fun xs ys => differ (xs.length + ys.length + 1) xs ys := by
  funext xs ys
  exact (differ_eq _ xs ys (by omega)).symm

private theorem unite_is : SelectiveSpec.unionOrd = fun xs ys => unite (xs.length + ys.length + 1) xs ys := by
  funext xs ys
  exact (unite_eq _ xs ys (by omega)).symm

/-- What the capture says of the three events. -/
private def around (c : Capture) : List (Option Row) × Option Trim × Option Reply :=
  ([3, 4, 7, 8, 9, 10].map (c.states[·]?), c.nacks[1]?, c.acks[0]?)

private theorem replayed : replay.map around =
    some ([some sent, some lost, some again, some queued, some repaired, some late], some second, some first) := by
  unfold replay receive NsccSpec.ack SelectiveSpec.applyAck timeout SelectiveSpec.applyTimeout
  rw [differ_is, unite_is]
  decide +kernel

private theorem of_sent : Stands sent.flow sent.pair sent.selective sent.sender 9216 9000
    (sent.spec [(0, ⟨0, 0⟩), (1, ⟨320, 0⟩), (2, ⟨640, 0⟩)]) :=
  stands (by sound) (by decide +kernel) (by roomy) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem of_again : Stands again.flow again.pair again.selective again.sender 9216 26000
    (again.spec [(0, ⟨4820, 1⟩), (1, ⟨5140, 1⟩), (2, ⟨640, 0⟩)]) :=
  stands (by sound) (by decide +kernel) (by roomy) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem of_repaired : Stands repaired.flow repaired.pair repaired.selective repaired.sender 9216 34000
    (repaired.spec [(0, ⟨4820, 1⟩), (1, ⟨5460, 2⟩), (2, ⟨640, 0⟩)]) :=
  stands (by sound) (by decide +kernel) (by roomy) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-! ## The three events -/

/-- Each result refers to the captured states around the event. -/
structure Realized (c : Capture) : Prop where
  timeout : ∃ a b n bytes, c.states[3]? = some a ∧ c.states[4]? = some b ∧
    nscc.waiting_bytes a.pair.pacer.mtu_bytes a.pair.pacer.total_bytes a.selective = ok bytes ∧
    nscc.NsccSender.timeout a.sender b.pair.pacer.total_bytes b.selective bytes = ok n ∧ stateOf n.state = b.control
  nack : ∃ a b t n, c.states[7]? = some a ∧ c.states[8]? = some b ∧ c.nacks[1]? = some t ∧
    nscc.NsccSender.nack a.sender a.pair.pacer.total_bytes (u (t.psn / 4000)) (u t.sent) t.again (u t.now) = ok n ∧
      stateOf n.state = b.control
  ack : ∃ a b t n before, c.states[9]? = some a ∧ c.states[10]? = some b ∧ c.acks[0]? = some t ∧
    nscc.NsccSender.before_ack a.sender a.pair.pacer.total_bytes a.selective ⟨u t.bitmap, w t.expected, w t.units, u t.stamp⟩ =
      ok before ∧
    nscc.NsccSender.ack a.sender b.pair.pacer.total_bytes b.selective before ⟨u t.bitmap, w t.expected, w t.units, u t.stamp⟩
      (u t.feedback) = ok n ∧ stateOf n.state = b.control

private theorem timed : ∃ n bytes, nscc.waiting_bytes sent.pair.pacer.mtu_bytes sent.pair.pacer.total_bytes sent.selective = ok bytes ∧
    nscc.NsccSender.timeout sent.sender lost.pair.pacer.total_bytes lost.selective bytes = ok n ∧
      stateOf n.state = lost.control := by
  obtain ⟨bytes, n, waits, run, after⟩ := timeout_refines of_sent 64 (u 4500) (r' := lost.pair) (s' := lost.selective) (by sound)
    ⟨⟨_, _, rfl⟩, ⟨_, _, _, _, _, _, _, _, _, rfl⟩, by decide +kernel⟩ (timers := ⟨none, some 13500⟩)
    (by unfold SelectiveSpec.applyTimeout; rw [differ_is]; decide +kernel) (by decide +kernel)
  exact ⟨n, bytes, waits, run, after.control.symm.trans (by decide +kernel)⟩

private theorem answered : ∃ n, nscc.NsccSender.nack again.sender again.pair.pacer.total_bytes (u (second.psn / 4000)) (u second.sent)
    second.again (u second.now) = ok n ∧ stateOf n.state = queued.control := by
  obtain ⟨n, run, after⟩ := nack_refines of_again 64 (u second.now) (u (second.psn / 4000)) (u second.sent) .trimmed second.again
    ⟨1, 4000, false⟩ (by decide +kernel) (r' := queued.pair) (s' := queued.selective) (by sound)
    ⟨⟨_, _, rfl⟩, ⟨_, _, _, _, _, _, _, _, _, rfl⟩, by decide +kernel⟩ (timers := ⟨some 13500, some 14316⟩)
    (by decide +kernel) (by decide +kernel) (fun x at_ copy => by
      have record : (again.spec [(0, ⟨4820, 1⟩), (1, ⟨5140, 1⟩), (2, ⟨640, 0⟩)]).record 1 = some ⟨5140, 1⟩ := by decide +kernel
      rw [record] at at_
      cases at_
      exact absurd copy (by decide))
    (by decide +kernel) (by decide +kernel)
  exact ⟨n, run, after.control.symm.trans (by decide +kernel)⟩

private def header : nscc.RoceNsccAckHeader := ⟨u first.bitmap, w first.expected, w first.units, u first.stamp⟩

private def said : NsccSpec.AckPacket := ⟨⟨0, 0, 2, 0, 4, false⟩, 4, 0, false⟩

private theorem stamped : Stamp header.stamp ⟨BitVec.ofNat 16 2⟩ false false true 640 := ⟨by decide +kernel, by decide +kernel⟩

private theorem told : ∃ time trigger, Says header said time trigger ∧ time.val = 640 := by
  obtain ⟨time, e, v⟩ := time_ns_refines stamped
  obtain ⟨trigger, e', v'⟩ := trigger_ord_refines _ (trigger_offset_refines stamped) (by decide +kernel)
  have : trigger.val = 2 := by
    have : (header.expected_ord.val : Int) + (IScalar.cast .I32 (UScalar.hcast .I16 (⟨BitVec.ofNat 16 2⟩ : U16))).val = 2 := by
      decide +kernel
    omega
  exact ⟨time, trigger, ⟨by decide +kernel, ce_echo_refines stamped, retransmission_refines stamped, e, e', this⟩, v⟩

private theorem acknowledged : ∃ n before,
    nscc.NsccSender.before_ack repaired.sender repaired.pair.pacer.total_bytes repaired.selective header = ok before ∧
    nscc.NsccSender.ack repaired.sender late.pair.pacer.total_bytes late.selective before header (u first.feedback) = ok n ∧
      stateOf n.state = late.control := by
  obtain ⟨time, trigger, speaks, left⟩ := told
  obtain ⟨before, n, seen, run, after⟩ := ack_refines of_repaired 64 (u first.feedback) header said speaks
    (r' := late.pair) (s' := late.selective) (by sound)
    ⟨⟨_, _, rfl⟩, ⟨_, _, _, _, _, _, _, _, _, rfl⟩, by decide +kernel⟩ (timers := ⟨none, none⟩)
    (by unfold SelectiveSpec.applyAck; rw [differ_is, unite_is]; decide +kernel) (fun x at_ _ => by
      have record : (repaired.spec [(0, ⟨4820, 1⟩), (1, ⟨5460, 2⟩), (2, ⟨640, 0⟩)]).record 2 = some ⟨640, 0⟩ := by decide +kernel
      rw [show said.sack.triggerOrd = 2 from rfl, record] at at_
      cases at_
      exact left)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact ⟨n, before, seen, run, after.control.symm.trans (by decide +kernel)⟩

/-- **A capture that is the replay has the three events of the translated functions.** -/
theorem witnessed {c : Capture} (h : some c = replay) : Realized c := by
  have all := replayed
  rw [← h] at all
  simp only [Option.map_some, around, List.map_cons, List.map_nil, Option.some.injEq, Prod.mk.injEq, List.cons.injEq, and_true] at all
  obtain ⟨⟨s3, s4, s7, s8, s9, s10⟩, trimmed, reply⟩ := all
  obtain ⟨n, bytes, timed⟩ := timed
  obtain ⟨m, answered⟩ := answered
  obtain ⟨k, before, acknowledged⟩ := acknowledged
  exact ⟨⟨sent, lost, n, bytes, s3, s4, timed⟩, ⟨again, queued, second, m, s7, s8, trimmed, answered⟩,
    ⟨repaired, late, first, k, before, s9, s10, reply, acknowledged⟩⟩

end NsccProof.Witness
