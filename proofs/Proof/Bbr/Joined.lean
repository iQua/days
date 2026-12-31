import Proof.Bbr.Choice
import Proof.Bbr.Start
import Proof.Bbr.Send
import Proof.Bbr.Sampled
import Proof.Sack.Steps

/-!
# BBR on the scoreboard of SACK

`executor/src/sack/bbr.rs` joins three states: the TCP sender (`TcpGenerator`, whose Reno record has the window, the phase and
the end of the recovery), the scoreboard of `Proof/Sack` and the row of BBR (`BbrSender`: the state of `Proof/Bbr`, the
records of the packets, and the time of the last departure event). `Holds` says that the three stand for one sender of
[Spec](Spec.lean) between two steps.

The steps of the specification are cut here into the parts in which Rust computes them. `onAck_eq` and `onTimeout_eq` say
that the parts together are the steps.
-/

namespace BbrProof

open Aeneas Aeneas.Std Result RustTime
open SackProof (Gen Board Rep senderOf controlOf)
open SackSpec (Ack update isLost octets beyond)
open BbrSpec (Sender Sample divUp second tick)

abbrev Row := sack.bbr.BbrSender

/-! ## The relation -/

/-- The window of a Reno record. -/
def windowIn : tcp.TcpCongestionControl → U64
  | .Reno r => r.cwnd_bytes
  | _ => 0#u64

/-- What `flow_of` tells BBR of the sender. -/
def flowOf (g : Gen) (row : Row) : bbr.Flow where
  seed := row.seed
  key := row.key
  smss := g.mss_bytes
  total := g.total_bytes
  cwnd := windowIn g.control
  recovering := decide ((controlOf g.control).phase = .recovery ∨ g.highest_ack.val < (controlOf g.control).recover)

/-- The relation without the octets in flight, which each step writes at its end. `timer` is the time of the retransmission timer.
`n` is the budget of `Room`: no counter of BBR is above it. -/
structure Core (g : Gen) (b : Board) (row : Row) (timer : Option ℕ) (n : ℕ) (s : Sender) : Prop where
  rep : Rep g b timer
  reno : ∃ r, g.control = .Reno r
  tcp : s.tcp = senderOf g b timer
  whole : Whole row.state (flowOf g row) row.packets row.first.val row.end.val s
  room : Room n 0 0 s
  /-- The records are those of the packets that begin between SND.UNA and SND.NXT. -/
  first : row.first.val = divUp g.highest_ack.val g.mss_bytes.val
  last : row.end.val = divUp g.next_sequence.val g.mss_bytes.val
  /-- Everything that the sender remembers lies on the boundaries of packets. -/
  una : Edge g.mss_bytes.val g.total_bytes.val g.highest_ack.val
  nxt : Edge g.mss_bytes.val g.total_bytes.val g.next_sequence.val
  high : Edge g.mss_bytes.val g.total_bytes.val b.high_rxt.val
  point : Edge g.mss_bytes.val g.total_bytes.val (controlOf g.control).recover
  ranges : ∀ r ∈ SackProof.Ring.view b.ranges, Edge g.mss_bytes.val g.total_bytes.val r.1 ∧ Edge g.mss_bytes.val g.total_bytes.val r.2
  /-- What the scoreboard has is delivered. The converse is false after a timeout, which empties the scoreboard
  (difference 26 of the specification). -/
  held : ∀ p ∈ s.packets, (∃ r ∈ s.tcp.sacked, r.1 ≤ p.start ∧ p.start < r.2) → p.isDelivered = true
  /-- BBR has no Limited Transmit. -/
  limited : b.limited.val = 0

/-- **The three states stand for the sender `s` of the specification.** -/
structure Holds (g : Gen) (b : Board) (row : Row) (timer : Option ℕ) (n : ℕ) (s : Sender) : Prop extends Core g b row timer n s where
  flight : g.bytes_in_flight.val = g.next_sequence.val - g.highest_ack.val

/-- The sender with another window. During a step BBR keeps the window in `Flow`, and the end of the step writes it back. -/
def pour (g : Gen) (w : U64) : Gen :=
  { g with control := match g.control with | .Reno r => .Reno { r with cwnd_bytes := w } | c => c }

/-- **Within a step**: `flow` has the window, and the control record has an old one. -/
structure Mid (g : Gen) (b : Board) (row : Row) (flow : bbr.Flow) (timer : Option ℕ) (n : ℕ) (s : Sender) : Prop where
  core : Core (pour g flow.cwnd) b row timer n s
  flow : flow = flowOf (pour g flow.cwnd) row

/-! ## The start -/

/-- **A flow that has not started.** `sent` says that its first packet has left with the event that starts it (then the host
has counted it, `scalar::tcp::initial`). The stage of a collective starts without. -/
structure Opens (g : Gen) (b : Board) (row : Row) (sent : Bool) : Prop where
  admitted : Admitted g.mss_bytes g.total_bytes row.initial_rtt_ns
  octets : 0 < g.total_bytes.val
  memory : g.total_bytes.val + 5 ≤ Usize.max
  control : controlOf g.control = .reno { TcpSpec.Reno.initial g.mss_bytes.val with
    phase := .avoidance, cwnd := min (10 * g.mss_bytes.val) (max (2 * g.mss_bytes.val) 14600) }
  una : g.highest_ack.val = 0
  nxt : g.next_sequence.val = if sent then min g.mss_bytes.val g.total_bytes.val else 0
  flight : g.bytes_in_flight.val = g.next_sequence.val
  estimate : g.srtt_ns.val = 0 ∧ g.rtt_var_ns.val = 0
  rto : g.rto_ns.val = TcpSpec.initialRto
  good : SackProof.Ring.Good b.ranges
  empty : SackProof.Ring.view b.ranges = []
  zero : b.high_rxt.val = 0 ∧ b.rescue.val = 0 ∧ b.again.val = 0 ∧ b.limited.val = 0 ∧ b.by_timer.val = 0 ∧ b.marked.val = 0
  first : row.first.val = 0 ∧ row.end.val = 0
  /-- There is no place for a record yet, or a power of two of them. -/
  store : Ring row.packets 0 0

/-- The first packet, if it left with the event that starts the flow. -/
def before (g : Gen) (sent : Bool) : List SackSpec.Segment :=
  if sent then [⟨0, min g.mss_bytes.val g.total_bytes.val, false⟩] else []

/-! ## An ACK in three parts -/

/-- SND.UNA after the ACK. -/
def edgeOf (s : Sender) (ack : Ack) : ℕ := max s.tcp.una (min ack.edge s.tcp.nxt)

def sackedOf (s : Sender) (ack : Ack) : List SackSpec.Range := update (edgeOf s ack) s.tcp.nxt s.tcp.sacked ack.blocks

/-- The packets that the ACK reports for the first time. -/
def arrives (s : Sender) (ack : Ack) (p : BbrSpec.Packet) : Bool :=
  !p.isDelivered && (decide (p.stop ≤ edgeOf s ack) || (sackedOf s ack).any fun r => decide (r.1 ≤ p.start ∧ p.stop ≤ r.2))

/-- Steps 1 to 3: the packets arrive, the window moves, and the RTT is sampled. -/
def heard (s : Sender) (ack : Ack) (now : ℕ) : Sender × Sample :=
  let s := s.checkAppLimited
  let una := edgeOf s ack
  let advanced := decide (s.tcp.una < una)
  let sacked := sackedOf s ack
  let (conn, rs) := (s.packets.filter (arrives s ack)).foldl (fun (c, rs) p => BbrSpec.Sender.updateRateSample c rs now p) (s.conn, {})
  let sample := max (now - ack.echo) 1
  let rs := { rs with rtt := if rs.hasData then some sample else none }
  let conn := { conn with minRtt := if rs.hasData then min conn.minRtt sample else conn.minRtt }
  let est := if advanced then s.tcp.est.sample sample else s.tcp.est
  let packets := (s.packets.map fun p => if arrives s ack p then { p with isDelivered := true } else p).filter
    fun p => decide (una < p.stop)
  ({ s with conn, packets
            tcp := { s.tcp with una, sacked, est, rto := if advanced then est.rto else s.tcp.rto } }, rs)

/-- Step 4: a recovery ends. `s` is the sender that the ACK found, `t` is the one after steps 1 to 3. -/
def ended (s t : Sender) (ack : Ack) : Sender :=
  if s.tcp.mode ≠ .ordinary ∧ t.tcp.control.recover ≤ edgeOf s ack then
    BbrSpec.Sender.restoreCwnd (t.withReno fun r => { r with phase := .avoidance })
  else t

/-- What step 5 asks of a packet in flight. -/
def missing (t : Sender) (p : BbrSpec.Packet) : Bool := !p.again && isLost t.smss t.tcp.sacked p.start

/-- Whether the ACK reports octets above SND.UNA for the first time. -/
def reports (s : Sender) (ack : Ack) : Bool :=
  decide (octets (beyond (edgeOf s ack) s.tcp.sacked) < octets (sackedOf s ack))

/-- Step 6: a recovery starts. -/
def entered (s t : Sender) (ack : Ack) : Sender :=
  if s.tcp.mode ≠ .recovery ∧ t.tcp.mode = .ordinary ∧ reports s ack ∧ isLost t.smss t.tcp.sacked (edgeOf s ack) then t.enterRecovery else t

/-- Steps 4 to 6. -/
def judged (s : Sender) (ack : Ack) (now : ℕ) : Sender :=
  let t := ended s (heard s ack now).1 ack
  entered s (t.markLost (missing t) now) ack

/-- **The parts of an ACK are the ACK.** -/
theorem onAck_eq (s : Sender) (ack : Ack) (now : ℕ) : s.onAck ack now =
    ((judged s ack now).updateOnAck (heard s ack now).2 s.checkAppLimited.conn.inflight now).finish now
      (decide (s.tcp.una < edgeOf s ack)) := by
  have una : s.checkAppLimited.tcp = s.tcp := by unfold BbrSpec.Sender.checkAppLimited; split <;> rfl
  unfold BbrSpec.Sender.onAck judged entered ended missing reports heard arrives sackedOf edgeOf
  simp only [una]

/-! ## A timeout in two parts -/

/-- Steps 1 to 4: everything in flight is lost, and the scoreboard is empty. -/
def expired (s : Sender) (now : ℕ) : Sender :=
  let s := s.checkAppLimited
  let s := s.markLost (fun _ => true) now
  let s := s.saveCwnd
  let s := s.setCwnd (s.conn.inflight + s.smss)
  let s := s.withReno fun r => { r with phase := .slowStart, recover := s.tcp.nxt }
  { s with tcp.sacked := [], tcp.highRxt := s.tcp.una, tcp.rto := TcpSpec.backoff s.tcp.rto }

theorem onTimeout_eq {s : Sender} {now : ℕ} (runs : s.tcp.timer = some now) :
    s.onTimeout now = (expired s now).finish now true := by
  unfold BbrSpec.Sender.onTimeout expired
  rw [ite_eq_right (not_not.mpr runs)]

/-! ## What a run has to keep

The counters of BBR are 64-bit words. The theorems need the following, and `Proof.Bbr.Witness` computes it on runs. -/

/-- A step at `now` that needs `cost` more of the budget. -/
structure Within (s : Sender) (n cost now : ℕ) : Prop where
  early : now ≤ lastTime
  few : s.packets.length + 1 ≤ 1073741823
  budget : n + cost ≤ topBudget

/-- **The next packet needs at most 52 days at the pacing rate**, if one leaves at `now`. -/
def Paces (s : Sender) (now : ℕ) : Prop := ∀ t g, s.next = some (t, g) → s.room = true → s.due ≤ now →
  divUp (g.size * second * tick) (s.handleRestartFromIdle now).conn.pacingRate ≤ 2 ^ 62

/-- What `act` adds to the budget. -/
def sendCost (s : Sender) : ℕ := s.smss + 1

/-- An upper limit of what an ACK adds, and of what a timeout adds. -/
def ackCost (s : Sender) : ℕ := s.packets.length * (3 * s.smss + 2) + s.smss + 5
def timeoutCost (s : Sender) : ℕ := s.packets.length * (s.smss + 2) + 2 * s.smss + 1

/-- What an ACK must be: it acknowledges and reports whole packets. The receiver of `Proof/Sack` gives it, as only whole
packets arrive. -/
structure Whole.Ack (s : Sender) (ack : Ack) : Prop where
  edge : Edge s.smss s.tcp.total ack.edge
  blocks : ∀ r ∈ ack.blocks, Edge s.smss s.tcp.total r.1 ∧ Edge s.smss s.tcp.total r.2

/-- The delivery rate of an ACK is at most `2^40` bytes per second. -/
def RateOk (s : Sender) (ack : Ack) (now : ℕ) : Prop :=
  ((judged s ack now).generateRateSample (heard s ack now).2).2.rate ≤ topRate

/-! ## The event of the next departure -/

/-- **The departure events of a flow**, after the last step at `now`. `ticks` are the times of the pending ones.

* Every event after `now` is the one that was armed last, and there is at most one. An event at `now` itself can be an older one:
  an ACK at `now` has sent the packet for which it was set. It finds nothing to do (`on_tick_spec`).
* If a packet waits for its time, the event for it is pending. -/
structure Ticks (armed : ℕ) (s : Sender) (now : ℕ) (ticks : List ℕ) : Prop where
  future : ∀ t ∈ ticks, now ≤ t
  one : ticks.filter (fun t => decide (now < t)) = if now < armed then [armed] else []
  next : ∀ d, s.departure = some d → now < d ∧ d = armed
  /-- A departure that is due later is the armed one, or was not armed yet. -/
  past : armed = s.due ∨ armed ≤ now

end BbrProof
