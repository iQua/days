import Proof.Bbr.Words
import Proof.Bbr.RoomAck

/-!
# The Rust record and the state of the specification

`Stands b f filter s` says that the record `b` of BBR and what it is told of the TCP sender, `f`, stand for `s`. The filter of
the aggregation is a list in the specification and a ring in Rust. `Kept` holds both, with what relates them; only
`update_round` and `filter_extra_acked` change it (`Proof.Bbr.Aggregate`).
-/

namespace BbrProof

open Aeneas Aeneas.Std Result RustTime
open BbrSpec (Conn Model Sender Sample)


def phaseOf : bbr.Phase → BbrSpec.Phase
  | .Startup => .startup
  | .Drain => .drain
  | .Down => .down
  | .Cruise => .cruise
  | .Refill => .refill
  | .Up => .up
  | .ProbeRtt => .probeRtt

theorem phase_startup : phaseOf .Startup = .startup := rfl
theorem phase_drain : phaseOf .Drain = .drain := rfl
theorem phase_down : phaseOf .Down = .down := rfl
theorem phase_cruise : phaseOf .Cruise = .cruise := rfl
theorem phase_refill : phaseOf .Refill = .refill := rfl
theorem phase_up : phaseOf .Up = .up := rfl
theorem phase_probeRtt : phaseOf .ProbeRtt = .probeRtt := rfl

def connOf (b : bbr.Bbr) : Conn where
  delivered := b.delivered.val
  deliveredTime := b.delivered_time.val
  firstSendTime := b.first_send_time.val
  lost := b.lost.val
  inflight := b.inflight.val
  appLimited := b.app_limited.val
  cwndLimited := b.cwnd_limited.val
  minRtt := b.lifetime_min_rtt.val
  nextSend := b.next_send.val
  pacingRate := b.pacing_rate.val
  sendQuantum := b.send_quantum.val

/-- What the steps of the model leave as it is: how many lost packets wait, below which packet the scoreboard has nothing new,
the sizes of the flow, and the list of its packets. -/
structure Others where
  waiting : U64
  examined : U64
  smss : U64
  total : U64
  packets : List BbrSpec.Packet

/-- The filter of the aggregation in both forms, its maximum, the round, and whether the pipe was full. -/
structure Kept where
  list : List (ℕ × ℕ)
  ring : Array U64 10#usize
  extra : U64
  rest : Others
  round : ℕ
  full : Bool

/-- A round begins, or not. -/
def Kept.advance (l : Kept) (start : Bool) : Kept := { l with round := if start then l.round + 1 else l.round }

def modelOf (b : bbr.Bbr) (filter : Kept) : Model where
  phase := phaseOf b.phase
  roundCount := b.round_count.val
  roundStart := b.round_start
  nextRoundDelivered := b.next_round_delivered.val
  idleRestart := b.idle_restart
  drainStartRound := b.drain_start_round.val
  maxBw := b.max_bw.val
  bwPrevious := b.bw_previous.val
  bwCurrent := b.bw_current.val
  bwShortterm := b.bw_shortterm.val
  bw := b.bw.val
  minRtt := b.min_rtt.val
  minRttStamp := b.min_rtt_stamp.val
  inflightLongterm := b.inflight_longterm.val
  inflightShortterm := b.inflight_shortterm.val
  bwLatest := b.bw_latest.val
  inflightLatest := b.inflight_latest.val
  lossRoundDelivered := b.loss_round_delivered.val
  lossRoundStart := b.loss_round_start
  isLossInRound := b.is_loss_in_round
  lossEventsInRound := b.loss_events_in_round.val
  extraAckedStart := b.extra_acked_start.val
  extraAckedDelivered := b.extra_acked_delivered.val
  extraAckedFilter := filter.list
  extraAcked := b.extra_acked.val
  fullBwReached := b.full_bw_reached
  fullBwNow := b.full_bw_now
  fullBw := b.full_bw.val
  fullBwCount := b.full_bw_count.val
  isBwProbeStopping := b.is_bw_probe_stopping
  checkProbeLoss := b.check_probe_loss
  prevProbeTooHigh := b.prev_probe_too_high
  prevProbePrecautionary := b.prev_probe_precautionary
  bwProbeUpAcked := b.bw_probe_up_acked.val
  probeUpAckedPerInc := b.probe_up_acked_per_inc.val
  bwProbeUpRounds := b.bw_probe_up_rounds.val
  roundsSinceProbeUp := b.rounds_since_probe_up.val
  bwProbeWait := b.bw_probe_wait.val
  cycleStamp := b.cycle_stamp.val
  picks := b.picks.val
  priorCwnd := b.prior_cwnd.val
  minRttExpired := b.min_rtt_expired
  probeRttDoneStamp := if b.probe_rtt_timed then some b.probe_rtt_done_stamp.val else none
  probeRttRoundDone := b.probe_rtt_round_done
  probeRttCwnd := b.probe_rtt_cwnd.val

/-- `f` tells BBR what it reads of the TCP sender `t`. -/
structure Tells (f : bbr.Flow) (t : SackSpec.Sender) : Prop where
  control : ∃ r, t.control = .reno r
  smss : t.smss = f.smss.val
  cwnd : t.control.window = f.cwnd.val
  recovering : decide (t.mode ≠ .ordinary) = f.recovering

/-- `b` and `f` stand for `s`. -/
structure Stands (b : bbr.Bbr) (f : bbr.Flow) (filter : Kept) (s : Sender) : Prop where
  seed : s.seed = f.seed.val
  key : s.key = f.key.val
  tcp : Tells f s.tcp
  conn : s.conn = connOf b
  model : s.model = modelOf b filter
  ring : b.extra_acked_filter = filter.ring
  extra : b.extra_acked = filter.extra
  rest : ⟨b.waiting, b.examined, f.smss, f.total, s.packets⟩ = filter.rest
  round : b.round_count.val = filter.round
  full : filter.full = true → b.full_bw_reached = true

theorem Stands.smss {b f l s} (st : Stands b f l s) : s.smss = f.smss.val := st.tcp.smss
theorem Stands.cwnd {b f l s} (st : Stands b f l s) : s.cwnd = f.cwnd.val := st.tcp.cwnd
theorem Stands.recovering {b f l s} (st : Stands b f l s) : s.inLossRecovery = f.recovering := st.tcp.recovering

/-- The sample of Rust stands for `rs`. Rust does not keep RS.prior_time and RS.interval, which nothing reads later. -/
structure Samples (r : bbr.Sample) (rs : Sample) : Prop where
  hasData : rs.hasData = r.has_data
  appLimited : rs.appLimited = r.app_limited
  newlyAcked : rs.newlyAcked = r.newly_acked.val
  rtt : rs.rtt = if r.has_data then some r.rtt.val else none
  priorDelivered : rs.priorDelivered = r.prior_delivered.val
  priorLost : rs.priorLost = r.prior_lost.val
  txInFlight : rs.txInFlight = r.tx_in_flight.val
  sendElapsed : rs.sendElapsed = r.send_elapsed.val
  ackElapsed : rs.ackElapsed = r.ack_elapsed.val
  lastAckedId : rs.lastAckedId = r.last_acked_id.val
  delivered : rs.delivered = r.delivered.val
  lost : rs.lost = r.lost.val
  rate : rs.rate = r.rate.val

/-- `Room` for the words of Rust, with its numbers written out. -/
structure Small (n p a : ℕ) (b : bbr.Bbr) (f : bbr.Flow) : Prop where
  budget : n ≤ 144115188075855872
  least : 1 ≤ f.smss.val
  most : f.smss.val ≤ 16777216
  floor : 10 * f.smss.val ≤ n
  start : 14600 ≤ n
  cwnd : f.cwnd.val ≤ n
  delivered : b.delivered.val ≤ n
  lost : b.lost.val ≤ n
  inflight : b.inflight.val ≤ n
  quantum : b.send_quantum.val ≤ 33554432
  priorCwnd : b.prior_cwnd.val ≤ n
  roundCount : b.round_count.val ≤ n
  drainStart : b.drain_start_round.val ≤ n
  roundsSince : b.rounds_since_probe_up.val ≤ n
  lossEvents : b.loss_events_in_round.val ≤ n
  picks : b.picks.val ≤ n
  minRttStamp : b.min_rtt_stamp.val ≤ 4503599627370496
  cycleStamp : b.cycle_stamp.val ≤ 4503599627370496
  probeWait : b.bw_probe_wait.val ≤ 3000000000
  maxBw : b.max_bw.val ≤ 1099511627776
  bwPrevious : b.bw_previous.val ≤ 1099511627776
  bwCurrent : b.bw_current.val ≤ 1099511627776
  bwLatest : b.bw_latest.val ≤ 1099511627776
  bw : b.bw.val ≤ 1099511627776
  fullBw : b.full_bw.val ≤ 1099511627776
  minRtt : b.min_rtt.val = BbrSpec.inf ∨ b.min_rtt.val ≤ 4503599627370496
  acked : b.bw_probe_up_acked.val + p ≤ b.delivered.val
  longterm : b.inflight_longterm.val = BbrSpec.inf ∨
    b.inflight_longterm.val + b.bw_probe_up_acked.val + p ≤ 5000000000000000000 + b.delivered.val
  aggregated : b.extra_acked_delivered.val + a ≤ b.delivered.val
  extraAcked : b.extra_acked.val ≤ n
  slope : f.smss.val ≤ b.probe_up_acked_per_inc.val
  slopeRounds : b.bw_probe_up_rounds.val ≤ 30
  count : b.full_bw_now = true ∨ b.full_bw_count.val ≤ 2

variable {b : bbr.Bbr} {f : bbr.Flow} {l : Kept} {s : Sender} {n p a : ℕ}

theorem small (st : Stands b f l s) (h : Room n p a s) (hn : n ≤ topBudget) : Small n p a b f := by
  have smss := st.smss
  have cwnd := st.cwnd
  obtain ⟨-, -, -, conn, model, -, -, -, -, -⟩ := st
  cases h
  simp only [smss, cwnd, conn, model, connOf, modelOf] at *
  unfold lastTime topRate topVolume topBudget at *
  constructor <;> assumption

/-- Open a relation: the state of the specification is written out in the words of Rust. -/
macro "open_state " s:ident st:ident : tactic => `(tactic| (
  obtain ⟨seed, key, tcp, conn, model, ring, extra, rest, round, full⟩ := $st
  obtain ⟨sSeed, sKey, sTcp, sPackets, sConn, sModel⟩ := $s
  dsimp only at seed key tcp conn model
  subst seed key conn model))

/-- Close a relation whose fields differ in the values given. -/
macro "close_state" "[" ts:Lean.Parser.Tactic.simpLemma,* "]" : tactic => `(tactic| (
  try simp only [lift, bind_ok, uncurry_apply_pair, WP.spec_ok]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  iterate 2 (· with_reducible first | rfl | assumption)
  · dsimp only; with_reducible assumption
  rotate_left 2
  iterate 4 (· (try dsimp only); first | with_reducible assumption | assumption)
  · first | with_reducible assumption | (intro; with_reducible rfl) | assumption
  all_goals simp only [connOf, modelOf, Kept.advance, phase_startup, phase_drain, phase_down, phase_cruise, phase_refill, phase_up, phase_probeRtt, infinite_val, UScalar.ofNatCore_val_eq, $ts,*]))

end BbrProof
