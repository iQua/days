import Proof.Bbr.Joined

/-!
# BBR on captured runs

`tests/bbr_witness.rs` writes one line for each event of a sender: the event, the state after it, the departure events that are
pending after it, and the packets that it makes. This file puts the words of the state into the records of the translated Rust
code, runs the specification on the events, and evaluates after each event the premises and the conclusions of the theorems of this
group: `Holds`, `Opens`, `Within`, `Paces`, `RateOk`, `Whole.Ack`, `Ticks`, the packets, the timer and the counters of the host.
`spoils` changes one word of one line. Each change must be refused.

If two events of one sender come in one instant, only the last line shows the state. The packets of the first ones are then `owed`.
-/

namespace BbrProof.Witness

open Aeneas Aeneas.Std RustTime
open SackProof (Gen Board senderOf controlOf)
open SackSpec (Segment)
open BbrSpec (Sender divUp)

abbrev Check := Except String
def ask (label : String) (b : Bool) : Check Unit := if b then pure () else throw label
def num (s : String) : ℕ := s.toNat!
def opt (s : String) : Option ℕ := if s = "-" then none else some (num s)

def word (n : ℕ) : U64 := ⟨BitVec.ofNat _ n⟩
def small (n : ℕ) : Usize := ⟨BitVec.ofNat _ n⟩
def byte (n : ℕ) : U8 := ⟨BitVec.ofNat _ n⟩
def vec {α : Type} (l : List α) : alloc.vec.Vec α :=
  if h : l.length ≤ Usize.max then ⟨l.length, Data.ListN.ListN.fromList l, h⟩ else alloc.vec.Vec.new α
def ten (l : List U64) : Array U64 10#usize :=
  if h : l.length = (10#usize : Usize).val then .make 10#usize l h else Array.repeat 10#usize 0#u64

def phase : ℕ → bbr.Phase
  | 0 => .Startup | 1 => .Drain | 2 => .Down | 3 => .Cruise | 4 => .Refill | 5 => .Up | _ => .ProbeRtt

/-- The state of one line in the records of the translation. -/
structure Shot where
  status : ℕ
  packets : ℕ
  bytes : ℕ
  arrivals : ℕ
  g : Gen
  b : Board
  row : Row
  timer : Option ℕ
  attempt : Option ℕ

instance : Inhabited Gen := ⟨⟨0#u64, 0#u64, 0#u64, 0#u64, 0#u64, 0#u64, 0#u64, 0#u64, 0#u64, 0#u64, none, 0#u64, 0#u64, 0#u64,
  .Reno ⟨0#u64, 0#u64, 0#u64, .SlowStart, 0#u64, 0#u64, 0#u64⟩⟩⟩

structure Track where
  seed : ℕ
  key : ℕ
  smss : ℕ
  total : ℕ
  rtt : Option ℕ
  started : Bool := false
  s : Sender
  /-- The budget of `Room`. -/
  n : ℕ
  now : ℕ := 0
  ticks : List ℕ := []
  armed : ℕ := 0
  /-- A step whose state no line has shown: it can have armed another event. -/
  hidden : Bool := false
  sent : ℕ := 0
  octets : ℕ := 0
  arrivals : ℕ := 0
  owed : List (Segment × ℕ) := []
  /-- The number of the last packet. -/
  attempt : ℕ := 0
  /-- The packet for which the timer runs. -/
  timed : Option ℕ := none

def pairs : List ℕ → List (ℕ × ℕ)
  | a :: b :: rest => (a, b) :: pairs rest
  | _ => []

/-- The records of the packets, each in its slot. -/
def slots (first : ℕ) (l : List bbr.packets.Packet) : List bbr.packets.Packet :=
  if l.isEmpty then [] else
  let size := 2 ^ max 3 (Nat.clog 2 l.length)
  let a := l.toArray
  (List.range size).map fun i => a.getD ((i + size - first % size) % size) zeroPacket

def tens : ℕ → List ℕ → List bbr.packets.Packet
  | k + 1, a :: b :: c :: d :: e :: tx :: app :: del :: lost :: again :: rest =>
    ⟨word a, word b, word c, word d, word e, word (tx * 16 + app + 2 * del + 4 * lost + 8 * again)⟩ :: tens k rest
  | _, _ => []

def shot (t : Track) (w : List String) : Check Shot := do
  let a := w.toArray
  if a.size < 98 then throw "words"
  let ranges := num a[96]!
  let count := num a[97 + 2 * ranges]!
  if a.size ≠ 98 + 2 * ranges + 10 * count then throw "words"
  let v := fun i => word (num a[i]!)
  let flag := fun i => a[i]! = "1"
  let rs := pairs ((w.drop 97).take (2 * ranges) |>.map num)
  let ps := tens count ((w.drop (98 + 2 * ranges)).map num)
  let reno : tcp.TcpReno := ⟨word t.smss, v 13, v 14, match num a[15]! with | 0 => .SlowStart | 1 => .CongestionAvoidance | _ => .FastRecovery, v 16, v 17, v 18⟩
  let g : Gen := ⟨word t.total, word t.smss, 0#u64, v 4, v 5, v 6, v 16, v 17, v 10, 0#u64, none, v 7, v 8, v 9, .Reno reno⟩
  let b : Board := ⟨⟨vec (rs.map fun r => ⟨word r.1, word r.2⟩), 0#usize, small ranges⟩, v 19, v 20, v 21, v 22, v 23, v 24⟩
  let state : bbr.Bbr := {
    delivered := v 28, delivered_time := v 29, first_send_time := v 30, lost := v 31, inflight := v 32, app_limited := v 33
    cwnd_limited := v 34, lifetime_min_rtt := v 35, next_send := v 36, pacing_rate := v 37, send_quantum := v 38, waiting := v 39
    examined := v 40, round_count := v 41, next_round_delivered := v 42, drain_start_round := v 43, max_bw := v 44
    bw_previous := v 45, bw_current := v 46, bw_shortterm := v 47, bw := v 48, min_rtt := v 49, min_rtt_stamp := v 50
    inflight_longterm := v 51, inflight_shortterm := v 52, bw_latest := v 53, inflight_latest := v 54, loss_round_delivered := v 55
    loss_events_in_round := v 56, extra_acked_start := v 57, extra_acked_delivered := v 58, extra_acked := v 59
    extra_acked_filter := ten ((w.drop 86).take 10 |>.map fun x => word (num x)), full_bw := v 60, bw_probe_up_acked := v 61
    probe_up_acked_per_inc := v 62, rounds_since_probe_up := v 63, bw_probe_wait := v 64, cycle_stamp := v 65, picks := v 66
    prior_cwnd := v 67, probe_rtt_done_stamp := v 68, probe_rtt_cwnd := v 69, full_bw_count := byte (num a[70]!)
    bw_probe_up_rounds := byte (num a[71]!), phase := phase (num a[72]!), round_start := flag 73, idle_restart := flag 74
    loss_round_start := flag 75, is_loss_in_round := flag 76, full_bw_reached := flag 77, full_bw_now := flag 78
    is_bw_probe_stopping := flag 79, check_probe_loss := flag 80, prev_probe_too_high := flag 81, prev_probe_precautionary := flag 82
    min_rtt_expired := flag 83, probe_rtt_timed := flag 84, probe_rtt_round_done := flag 85 }
  let row : Row := {
    seed := word t.seed, key := word t.key, initial_rtt_ns := t.rtt.map word, token := 0#u64, armed_ns := v 25, state
    first := v 26, «end» := v 27, packets := ⟨vec (slots (num a[26]!) ps)⟩ }
  pure ⟨num a[0]!, num a[1]!, num a[2]!, num a[3]!, g, b, row, opt a[11]!, opt a[12]!⟩

def edge (smss total x : ℕ) : Bool := x % smss = 0 || x = total

def big (x top : ℕ) : Bool := x = BbrSpec.inf || x ≤ top

/-- `Room n 0 0 s`. -/
def room (n : ℕ) (s : Sender) : Check Unit := do
  let m := s.model
  ask "Room.smss" (1 ≤ s.smss && s.smss ≤ 16777216 && 10 * s.smss ≤ n && 14600 ≤ n && n ≤ 2 ^ 57)
  ask "Room.octets" ([s.cwnd, s.conn.delivered, s.conn.lost, s.conn.inflight, m.priorCwnd, m.roundCount, m.drainStartRound,
    m.roundsSinceProbeUp, m.lossEventsInRound, m.picks, m.inflightLatest, m.extraAcked].all (· ≤ n) && big m.inflightShortterm n)
  ask "Room.quantum" (s.conn.sendQuantum ≤ 33554432)
  ask "Room.times" (m.minRttStamp ≤ 2 ^ 52 && m.cycleStamp ≤ 2 ^ 52 && m.bwProbeWait ≤ 3000000000 && big m.minRtt (2 ^ 52))
  ask "Room.rates" ([m.maxBw, m.bwPrevious, m.bwCurrent, m.bwLatest, m.bw, m.fullBw].all (· ≤ 2 ^ 40) && big m.bwShortterm (2 ^ 40))
  ask "Room.probe" (m.bwProbeUpAcked ≤ s.conn.delivered && m.extraAckedDelivered ≤ s.conn.delivered && s.smss ≤ m.probeUpAckedPerInc &&
    m.bwProbeUpRounds ≤ 30 && (m.fullBwNow || m.fullBwCount ≤ 2) &&
    (m.inflightLongterm = BbrSpec.inf || m.inflightLongterm + m.bwProbeUpAcked ≤ 5000000000000000000 + s.conn.delivered))

/-- `Fits`: the ring has the volumes of the list. -/
def fits (l : List (ℕ × ℕ)) (ring : List ℕ) (round : ℕ) (full : Bool) : Bool :=
  l.all (fun e => e.1 ≤ round && round < e.1 + 10 && ring.getD (e.1 % 10) 0 = e.2 && (full || e.1 = round)) &&
  (List.range 10).all (fun i => l.any (fun e => e.1 % 10 = i) || ring.getD i 0 = 0) && (l.zip l.tail).all fun p => p.2.1 < p.1.1

/-- `Holds`. -/
def holds (x : Shot) (n : ℕ) (s : Sender) : Check Unit := do
  let (g, b, row, st) := (x.g, x.b, x.row, x.row.state)
  let t := senderOf g b x.timer
  let edge := edge s.smss s.tcp.total
  ask "Holds.tcp.octets" (s.tcp.total = t.total && s.tcp.una = t.una && s.tcp.nxt = t.nxt)
  ask "Holds.tcp.sacked" (s.tcp.sacked = t.sacked)
  ask "Holds.tcp.holes" (s.tcp.highRxt = t.highRxt && s.tcp.rescue = t.rescue && s.tcp.limited = t.limited && s.tcp.byTimer = t.byTimer && s.tcp.marked = t.marked)
  ask "Holds.tcp.control" (s.tcp.control = t.control)
  ask "Holds.tcp.rto" (s.tcp.est = t.est && s.tcp.rto = t.rto)
  ask "Holds.tcp.timer" (s.tcp.timer = t.timer)
  -- `SackProof.bare`, as `SackProof.bare_holes` computes it.
  ask "Rep.again" (b.again.val = if t.mode = .ordinary then 0 else ((SackSpec.holes t.nxt t.una t.sacked).map fun h => min h.2 b.high_rxt.val - h.1).sum)
  ask "Rep.sound" (t.una ≤ t.nxt && t.nxt ≤ t.total && t.sacked.all fun r => t.una < r.1 && r.1 < r.2 && r.2 ≤ t.nxt)
  ask "Whole.conn" (s.conn = connOf st)
  let l : Kept := ⟨s.model.extraAckedFilter, st.extra_acked_filter, st.extra_acked, ⟨st.waiting, st.examined, g.mss_bytes, g.total_bytes, s.packets⟩,
    st.round_count.val, s.model.fullBwReached⟩
  ask "Whole.model" (s.model = modelOf st l)
  ask "Whole.filter" (fits l.list (st.extra_acked_filter.val.map (·.val)) l.round l.full && st.extra_acked.val = top l.list)
  ask "Whole.packets" (s.packets = window (flowOf g row) row.packets row.first.val row.end.val)
  ask "Whole.waiting" (st.waiting.val = s.packets.countP waits)
  ask "Whole.recovering" ((flowOf g row).recovering = s.inLossRecovery)
  ask "Whole.examined" (st.examined.val ≤ row.end.val && s.packets.all fun p => st.examined.val * s.smss ≤ p.start || !p.inFlight || p.again)
  ask "Holds.first" (row.first.val = divUp g.highest_ack.val s.smss && row.end.val = divUp g.next_sequence.val s.smss)
  ask "Holds.edges" ([g.highest_ack.val, g.next_sequence.val, b.high_rxt.val, (controlOf g.control).recover].all edge &&
    s.tcp.sacked.all fun r => edge r.1 && edge r.2)
  ask "Holds.held" (s.packets.all fun p => p.isDelivered || !(s.tcp.sacked.any fun r => decide (r.1 ≤ p.start ∧ p.start < r.2)))
  ask "Holds.limited" (b.limited.val = 0)
  ask "Holds.flight" (g.bytes_in_flight.val = g.next_sequence.val - g.highest_ack.val)
  room n s

/-- `Ticks`. -/
def due (armed : ℕ) (s : Sender) (now : ℕ) (ticks : List ℕ) : Check Unit := do
  ask "Ticks.future" (ticks.all fun t => now ≤ t)
  ask "Ticks.one" (ticks.filter (fun t => now < t) = if now < armed then [armed] else [])
  ask "Ticks.next" (match s.departure with | some d => now < d && d = armed | none => true)
  ask "Ticks.past" (armed = s.due || armed ≤ now)

/-- What a line says after its event. -/
def Track.shown (t : Track) (state ticks made : List String) : Check Track := do
  if state.isEmpty then return { t with hidden := true }
  let x ← shot t state
  holds x t.n t.s
  let ticks := ticks.map num
  due x.row.armed_ns.val t.s t.now ticks
  ask "arm" (x.row.armed_ns.val = t.s.departure.getD t.armed || t.hidden)
  -- The packets: number, first octet, size, again, time.
  let rec same : List (Segment × ℕ) → List ℕ → Option ℕ → Check (Option ℕ)
    | [], [], last => pure last
    | (g, at') :: rest, id :: start :: size :: again :: sent :: more, _ => do
      ask "packet.octets" (g.start = start && g.size = size && at' = sent)
      ask "packet.again" (g.again = decide (again = 1))
      same rest more (some id)
    | _, _, _ => throw "packets"
  let last ← same t.owed (made.map num) none
  let attempt := last.getD t.attempt
  ask "host.attempt" (x.g.last_attempt.val = attempt)
  ask "host.timer" (x.timer.isSome = x.attempt.isSome)
  ask "host.counts" (x.packets = t.sent && x.bytes = t.octets)
  ask "host.arrivals" (x.arrivals = t.arrivals)
  ask "host.status" (x.status = if t.s.tcp.una = t.s.tcp.total then 2 else 1)
  -- After a restart, the timer runs for the last packet.
  ask "host.timed" (x.attempt = t.timed || x.attempt = some attempt || x.attempt = none)
  pure { t with owed := [], ticks, armed := x.row.armed_ns.val, hidden := false, attempt, timed := x.attempt }

/-- The step from `t.s` to `s`, which sends `out`. -/
def Track.stepped (t : Track) (now cost : ℕ) (s : Sender) (out : List Segment) : Track :=
  -- The host counts a packet once, however often it is sent.
  let new := out.filter fun g => !g.again
  { t with s, now, n := t.n + cost, sent := t.sent + new.length, octets := t.octets + (new.map (·.size)).sum
           owed := t.owed ++ out.map fun g => (g, now), ticks := t.ticks.filter (now ≤ ·) }

/-- `Within`. -/
def within (t : Track) (cost now : ℕ) : Check Unit := do
  ask "order" (t.now ≤ now)
  ask "Within.early" (now ≤ 2 ^ 52)
  ask "Within.few" (t.s.packets.length + 1 ≤ 1073741823)
  ask "Within.budget" (t.n + cost ≤ 2 ^ 57)

/-- `Paces`, for the state in which `act` begins. -/
def paces (s : Sender) (now : ℕ) : Check Unit :=
  match s.next with
  | some (_, g) => ask "Paces" (!s.room || now < s.due ||
      divUp (g.size * BbrSpec.second * BbrSpec.tick) (s.handleRestartFromIdle now).conn.pacingRate ≤ 2 ^ 62)
  | none => pure ()

def fresh (x : Shot) (t : Track) : Check Unit := do
  let (g, b, row) := (x.g, x.b, x.row)
  let sent := g.next_sequence.val ≠ 0
  ask "Opens.admitted" (1 ≤ t.smss && t.smss ≤ 16777216 && 0 < t.total && t.total ≤ 4503599627370496 && t.rtt.all fun r => 1 ≤ r && r ≤ 8796093022208)
  ask "Opens.control" (controlOf g.control = .reno { TcpSpec.Reno.initial t.smss with phase := .avoidance, cwnd := min (10 * t.smss) (max (2 * t.smss) 14600) })
  ask "Opens.octets" (g.highest_ack.val = 0 && g.bytes_in_flight.val = g.next_sequence.val && g.next_sequence.val = if sent then min t.smss t.total else 0)
  ask "Opens.rto" (g.srtt_ns.val = 0 && g.rtt_var_ns.val = 0 && g.rto_ns.val = TcpSpec.initialRto && x.timer = none)
  ask "Opens.board" (b.ranges.len.val = 0 && [b.again, b.high_rxt, b.rescue, b.limited, b.by_timer, b.marked].all (·.val = 0))
  ask "Opens.store" (row.first.val = 0 && row.end.val = 0 && row.packets.slots.val.isEmpty)
  ask "first.armed" (row.armed_ns.val = 0)

/-- The first line of a sender. -/
def Track.first (w state : List String) : Check Track := do
  let _ :: _ :: _ :: seed :: key :: smss :: total :: rtt :: [] := w | throw "words"
  let (seed, key, smss, total, rtt) := (num seed, num key, num smss, num total, opt rtt)
  let (s, _) := Sender.begin seed key smss total rtt 0
  let t : Track := { seed, key, smss, total, rtt, s, n := max (10 * smss) 14600 }
  let x ← shot t state
  fresh x t
  pure t

/-- One event. -/
def Track.event (t : Track) (w state ticks made : List String) : Check Track := do
  match w with
  | ["start", _, now, first] =>
    let now := num now
    ask "Begins" (!t.started)
    let (s, out) := Sender.begin t.seed t.key t.smss t.total t.rtt now
    within { t with s } (t.smss + 1) now
    let t := t.stepped now (t.smss + 1) s out
    -- The first packet has left with the event that starts the flow.
    let t := match opt first with | some id => { t with owed := t.owed.drop 1, attempt := id } | none => t
    { t with started := true }.shown state ticks made
  | "ack" :: _ :: now :: edge_ :: echo :: ece :: blocks =>
    let now := num now
    let ack : SackSpec.Ack := ⟨num edge_, pairs (blocks.map num), num echo, ece = "1", 0⟩
    ask "Begins" t.started
    within t (ackCost t.s) now
    let ok := edge t.s.smss t.s.tcp.total
    ask "Whole.Ack" (ok ack.edge && ack.blocks.all fun r => ok r.1 && ok r.2)
    ask "RateOk" (((judged t.s ack now).generateRateSample (heard t.s ack now).2).2.rate ≤ 2 ^ 40)
    paces ((judged t.s ack now).updateOnAck (heard t.s ack now).2 t.s.checkAppLimited.conn.inflight now) now
    let (s, out) := t.s.onAck ack now
    { t.stepped now (ackCost t.s) s out with arrivals := t.arrivals + 1 }.shown state ticks made
  | ["tick", _, now] =>
    let now := num now
    within t (sendCost t.s) now
    -- Two events of one instant can both have shown their state after the second one.
    ask "tick.pending" (now ∈ t.ticks || state.isEmpty || t.now = now)
    if t.s.departure = some now then paces t.s now
    let (s, out) := t.s.onTick now
    { t.stepped now (sendCost t.s) s out with ticks := (t.ticks.filter (now ≤ ·)).erase now }.shown state ticks made
  | ["timeout", _, now] =>
    let now := num now
    within t (timeoutCost t.s) now
    ask "timeout.now" (t.s.tcp.timer = some now)
    paces (expired t.s now) now
    let (s, out) := t.s.onTimeout now
    (t.stepped now (timeoutCost t.s) s out).shown state ticks made
  | _ => throw "event"

/-! ## Wrong lines -/

def set (l : List String) (i : ℕ) (f : ℕ → ℕ) : List String := l.set i (toString (f (num (l.getD i "0"))))

/-- An ACK for which the specification gives the same result 1 us later: it sends nothing, sets no timer, and no rule reads the
time. The later line is then not wrong. -/
def Track.timeless (t : Track) (w : List String) : Bool :=
  match w with
  | "ack" :: _ :: now :: edge_ :: echo :: ece :: blocks =>
    let ack : SackSpec.Ack := ⟨num edge_, pairs (blocks.map num), num echo, ece = "1", 0⟩
    t.s.onAck ack (num now) = t.s.onAck ack (num now + 1000) ∧ (t.s.onAck ack (num now)).2 = []
  | _ => false

/-- Lines with one error, each with its name. -/
def spoils (t : Track) (w state ticks made : List String) : List (String × List String × List String × List String × List String) :=
  if state.isEmpty then [] else
  let spoil := fun (title : String) (i : ℕ) (f : ℕ → ℕ) => (title, w, set state i f, ticks, made)
  let rs := num (state.getD 96 "0")
  let ps := num (state.getD (97 + 2 * rs) "0")
  let last := 98 + 2 * rs + 10 * (ps - 1)
  let ranges := if rs = 0 then [] else [spoil "scoreboard: a range one octet longer" 98 (· + 1), spoil "scoreboard: a range begins earlier" 97 (· - 1)]
  let packets := if ps = 0 then [] else
    [spoil "record: sent 1 ns later" last (· + 1), spoil "record: delivered_time" (last + 2) (· + 1), spoil "record: delivered" (last + 3) (· + 1),
     spoil "record: lost" (last + 4) (· + 1), spoil "record: octets in flight" (last + 5) (· + 1), spoil "record: application-limited" (last + 6) (1 - ·),
     spoil "record: arrived" (last + 7) (1 - ·), spoil "record: lost and not marked" (last + 8) (1 - ·), spoil "record: again" (last + 9) (1 - ·)]
  let timers := if state.getD 11 "-" = "-" then [] else [spoil "timer: 1 ns late" 11 (· + 1), ("timer: none", w, (state.set 11 "-").set 12 "-", ticks, made)]
  let events := (if ticks.any fun x => t.now < num x then [("departure: no event", w, state, [], made)] else []) ++
    [("departure: a second event", w, state, toString (num (w.getD 2 "0") + 5) :: ticks, made)]
  let sent := if made = [] then [("packet: one that was not sent", w, state, ticks, ["9999", "0", "1000", "0", w.getD 2 "0"])] else
    [("packet: none", w, state, ticks, []), ("packet: another octet", w, state, ticks, set made 1 (· + 1)), ("packet: another size", w, state, ticks, set made 2 (· + 1)),
     ("packet: again is wrong", w, state, ticks, set made 3 (1 - ·)), ("packet: another time", w, state, ticks, set made 4 (· + 1))]
  let states := [spoil "window: one octet more" 13 (· + 1), spoil "phase of the recovery" 15 (fun x => (x + 1) % 3), spoil "end of the recovery" 17 (· + 1), spoil "SND.NXT" 4 (· + 1),
    spoil "SND.UNA" 5 (· + 1), spoil "octets in flight" 6 (· + 1), spoil "srtt" 7 (· + 1), spoil "timeout" 9 (· + 1), spoil "HighRxt" 20 (· + 1), spoil "RescueRxt" 21 (· + 1),
    spoil "holes sent again" 19 (· + 1), spoil "armed: another time" 25 (· + 1), spoil "first record" 26 (· + 1), spoil "end of the records" 27 (· + 1),
    spoil "C.delivered" 28 (· + 1), spoil "C.inflight" 32 (· + 1), spoil "C.app_limited" 33 (· + 1), spoil "C.is_cwnd_limited" 34 (· + 1), spoil "next departure" 36 (· + 1), spoil "pacing rate" 37 (· + 1),
    spoil "lost packets that wait" 39 (· + 1), spoil "round" 41 (· + 1), spoil "BBR.max_bw" 44 (· + 1), spoil "BBR.min_rtt" 49 (· - 1),
    spoil "inflight_longterm" 51 (· - 1), spoil "inflight_shortterm" 52 (· - 1), spoil "extra_acked" 59 (· + 1), spoil "state of BBR" 72 (fun x => (x + 1) % 7),
    spoil "filter of the aggregation" 86 (· + 1), spoil "packets of the host" 1 (· + 1), spoil "octets of the host" 2 (· + 1), spoil "arrivals of the host" 3 (· + 1),
    spoil "status of the host" 0 (fun x => 3 - x), spoil "number of the last packet" 10 (· + 1)]
  let inputs := match w.head! with
    | "ack" => [("ACK: one octet more", set w 3 (· + 1), state, ticks, made), (if t.timeless w then "ACK without a rule that reads the time: 1 us late" else "ACK: 1 us late", set w 2 (· + 1000), state, ticks, made)] ++
        (if w.length > 6 then [("ACK: a block one octet longer", set w 7 (· + 1), state, ticks, made)] else [])
    | "timeout" => [("timeout: 1 ns late", set w 2 (· + 1), state, ticks, made)]
    | "tick" => if made = [] then [] else [("departure: 1 ns early", set w 2 (· - 1), state, ticks, made)]
    | _ => [("start: 1 ns late", set w 2 (· + 1), state, ticks, made)]
  states ++ ranges ++ packets ++ timers ++ events ++ sent ++ inputs

def bump (l : List (String × ℕ × ℕ × List String)) (what : String) (why : Option String) : List (String × ℕ × ℕ × List String) :=
  match l with
  | [] => [(what, why.isSome.toNat, 1, why.toList)]
  | (n, r, a, w) :: rest =>
    if n = what then (n, r + why.isSome.toNat, a + 1, match why with | some x => if x ∈ w then w else x :: w | none => w) :: rest
    else (n, r, a, w) :: bump rest what why

def count (l : List (String × ℕ)) (k : String) : List (String × ℕ) :=
  match l with
  | [] => [(k, 1)]
  | (n, a) :: rest => if n = k then (n, a + 1) :: rest else (n, a) :: count rest k

def phaseName : BbrSpec.Phase → String
  | .startup => "Startup" | .drain => "Drain" | .down => "ProbeBW_DOWN" | .cruise => "ProbeBW_CRUISE"
  | .refill => "ProbeBW_REFILL" | .up => "ProbeBW_UP" | .probeRtt => "ProbeRTT"

/-- What happened, for the list of what the runs contain. -/
def Track.notes (t t' : Track) (w : List String) : List String :=
  [phaseName t'.s.model.phase] ++
  (if t'.s.conn.appLimited ≠ 0 ∧ t.s.conn.appLimited = 0 then ["limited by the application"] else []) ++
  (if t'.s.model.idleRestart ∧ ¬t.s.model.idleRestart then ["restart from idle"] else []) ++
  match w.head! with
  | "ack" => (if t'.s.tcp.mode = .recovery ∧ t.s.tcp.mode ≠ .recovery then ["recovery begins"] else []) ++
      (if t'.s.conn.lost > t.s.conn.lost then ["loss found by SACK"] else []) ++
      (if t.s.tcp.mode ≠ .ordinary ∧ t'.s.tcp.mode = .ordinary then ["recovery ends"] else []) ++
      (if t'.s.conn.delivered = t.s.conn.delivered then ["ACK that delivers nothing"] else []) ++
      (if t'.sent ≠ t.sent then ["an ACK lets a packet leave"] else [])
  | "timeout" => if t.s.tcp.mode = .afterTimeout then ["second timeout"] else []
  | "tick" => if t.s.departure = some (num (w.getD 2 "0")) then ["departure"] else ["departure event at another time"]
  | _ => []

end BbrProof.Witness
