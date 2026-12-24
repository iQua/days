import Proof.Roce.Feedback
import Proof.Roce.Frame
import Proof.Roce.Release
import Proof.Roce.Replay
import Proof.Roce.Timeout
import Proof.Time.Key

/-!
# The rows that Rust writes pass the checker

`senderRow` is the row that the checker reads for a row of the full trace. For each of the four steps of a sender, the checker
finds the new state, the packet and the status that it computes itself (`Passes`). With `accepts_iff`, the checker then goes on
with the new state of the sender (`Passes.accepted`).
-/

namespace RoceProof

open Aeneas Aeneas.Std Result RustTime RustTime.event RustTime.image LeanGuard.Days LeanGuard.Days.Roce
open LeanGuard.Days.RoceEventLog

variable {g g' : FlowGeneratorState} {r r' : RoceGenerator}

def rowKind : roce.RoceSenderKind → SenderKind
  | .Tick => .tick
  | .Frame => .frame
  | .Ack => .ack
  | .Nack => .nack
  | .Timeout => .timeout

/-- A row of the trace, as the checker reads it. -/
def senderRow (x : roce.RoceSenderRecord) (line : Nat) : SenderRow where
  key := EventProof.key x.key
  nodeId := x.node.val
  flowId := x.flow.val
  kind := rowKind x.kind
  dataClass := x.data_class.val
  config := ⟨x.mtu_bytes.val, x.total_bytes.val, x.rto_ns.val, x.window_bytes.val, x.variable_window, x.maximum_rate_bps.val,
    x.initial_rate_bps.val, match x.congestion_control with | .Dcqcn => .dcqcn | .None => .none⟩
  rateBps := x.rate_bps.val
  inputAcknowledgment := x.input_acknowledgment.map (·.val)
  inputCeEcho := x.input_ce_echo
  emission := x.emitted.map emission
  emittedPayload := x.emitted.map (·.payload.val)
  endNs := x.end_ns.map (·.val)
  before := senderView x.before
  beforeStatus := CardProof.statusOf x.before.status
  after := senderView x.after
  afterStatus := CardProof.statusOf x.after.status
  srcLine := line

/-! ## What a trace needs -/

/-- What a trace needs of a sender beyond `Stands`: a valid configuration, as many packets as its bytes need, and a tick within
the run. It holds of a sender that starts, and each step keeps it. -/
structure Traced (c : SenderConfig) (stop : Nat) (s : SenderState) : Prop where
  config : validSenderConfig c = true
  count : s.packetsEmitted = (s.bytesEmitted + c.mtuBytes - 1) / c.mtuBytes
  within : s.pacer.Within stop

variable {c : SenderConfig} {s : SenderState} {rate_ now by_ end_ stop ack : Nat} {nack : Bool}

theorem Traced.settled {t : SenderState} (h : Traced c stop s) (bytes : t.bytesEmitted = s.bytesEmitted)
    (packets : t.packetsEmitted = s.packetsEmitted) (within : t.pacer.Within stop) : Traced c stop (settle c rate_ by_ stop t) :=
  ⟨h.config, by simp only [settle, bytes, packets, h.count], Turn.Pacer.within_next within⟩

theorem Traced.tick (h : Traced c stop s) : Traced c stop (onTick c rate_ now stop s) := h.settled rfl rfl trivial

theorem Traced.timeout (h : Traced c stop s) : Traced c stop (onTimeout c rate_ now stop s) := h.settled rfl rfl h.within

theorem Traced.reply (h : Traced c stop s) : Traced c stop (onFeedback c rate_ now ack stop nack s) := by
  unfold onFeedback
  split
  · exact h.settled rfl rfl h.within
  · exact h.settled rfl rfl h.within

private theorem one_more {m n size : Nat} (some_ : 0 < size) (most : size ≤ m) : (m * n + size + m - 1) / m = n + 1 := by
  have : m * n + size + m - 1 = m * (n + 1) + (size - 1) := by rw [Nat.mul_succ]; omega
  rw [this, Nat.mul_add_div (by omega), Nat.div_eq_of_lt (by omega), Nat.add_zero]

theorem Traced.frame (h : Traced c stop s) (order : Prefix c s) (left : s.nextPsn < c.totalBytes) :
    Traced c stop (onFrame c rate_ now end_ stop s).1 := by
  have next : (send c now s).1.packetsEmitted = ((send c now s).1.bytesEmitted + c.mtuBytes - 1) / c.mtuBytes := by
    by_cases replay : s.nextPsn < s.bytesEmitted
    · simp only [send, replay, decide_true, ite_true]
      exact h.count
    · have first : s.nextPsn = s.bytesEmitted := Nat.le_antisymm order.high (Nat.le_of_not_lt replay)
      have mtu := order.mtu
      have aligned : s.bytesEmitted % c.mtuBytes = 0 := by
        have := order.right
        simp only [boundary, Bool.or_eq_true, decide_eq_true_eq] at this
        exact this.resolve_right (by omega)
      obtain ⟨n, multiple⟩ := Nat.dvd_of_mod_eq_zero aligned
      have old : s.packetsEmitted = n := by
        rw [h.count, multiple, Nat.add_sub_assoc mtu, Nat.mul_add_div mtu, Nat.div_eq_of_lt (by omega), Nat.add_zero]
      have size : 0 < packetSize c s.nextPsn ∧ packetSize c s.nextPsn ≤ c.mtuBytes := by
        unfold packetSize
        omega
      simp only [send, replay, decide_false, Bool.false_eq_true, ite_false, old]
      rw [show s.nextPsn + packetSize c s.nextPsn = c.mtuBytes * n + packetSize c s.nextPsn by rw [← multiple, first]]
      exact (one_more size.1 size.2).symm
  exact ⟨h.config, next, Turn.Pacer.within_next (show Turn.Pacer.resting.Within stop from trivial)⟩

theorem Traced.start (config : validSenderConfig c = true) (early : now ≤ stop) : Traced c stop (initialSender now) := by
  refine ⟨config, ?_, early⟩
  have mtu : 0 < c.mtuBytes := by simp only [validSenderConfig, Bool.and_eq_true, decide_eq_true_eq] at config; omega
  simp only [initialSender, Nat.zero_add]
  exact (Nat.div_eq_of_lt (by omega)).symm

/-- The state of a Rust sender passes the test that the checker makes of each state. -/
theorem Stands.valid (h : Stands g r) (traced : Traced (senderConfig r) stop (senderState g r)) :
    validSenderState (senderConfig r) (senderState g r) = true := by
  have order := h.order
  have deadline : (senderState g r).rtoDeadlineNs.isSome =
      ((senderConfig r).rtoNs != 0 && decide ((senderState g r).sndUna < (senderState g r).bytesEmitted)) := by
    simp only [senderState, senderConfig]
    by_cases off : r.rto_ns.val = 0 <;> by_cases sent : r.snd_una.val < g.bytes_emitted.val <;> simp [off, sent]
  have small : (senderState g r).rtoDeadlineNs.all (· ≤ maxU64) = true := by
    simp only [senderState]
    split
    · exact decide_eq_true (U64.le_max r.rto_deadline_ns)
    · rfl
  simp only [validSenderState, Bool.and_eq_true, decide_eq_true_eq]
  exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨order.una, order.high⟩, order.total⟩, order.left⟩, order.cursor⟩, order.right⟩, traced.count⟩, deadline⟩, small⟩,
    U64.le_max r.pacer.first_pacing_time_ns⟩

/-- The status that Rust shows is the one that the checker computes. -/
theorem Stands.shows (h : Stands g r) :
    CardProof.statusOf g.next_emission.status = status (senderConfig r) (rate r) (senderState g r) := by
  have calm : need (senderConfig r) (rate r) (senderState g r) ≠ .exhausted := by
    unfold need
    split
    · simp
    · split <;> simp
  rw [h.kept.status]
  simp only [calm, decide_false]
  rfl

/-! ## The four steps -/

/-- **What the checker finds in a row of the trace.** `step` leaves the stop time open, because a checker may not know it. -/
structure Passes (row : SenderRow) (g : FlowGeneratorState) (r : RoceGenerator) (g' : FlowGeneratorState) (r' : RoceGenerator) :
    Prop where
  config : row.config = senderConfig r ∧ senderConfig r' = senderConfig r
  before : row.before = senderState g r
  after : row.after = senderState g' r'
  rate : row.rateBps = rate r'
  status : row.beforeStatus = Roce.status (senderConfig r) (RoceProof.rate r) (senderState g r) ∧
    row.afterStatus = Roce.status (senderConfig r) (RoceProof.rate r') (senderState g' r')
  shape : checkSenderShape row = .ok ()
  step : ∀ q, row.after.pacer.Within q → replaySender row (RoceProof.rate r') q = some (row.after, row.emission)

/-- Any stop time that fits the new pacer gives the same new state. -/
theorem settle_free {q : Nat} (fits : (settle c rate_ by_ stop s).pacer.Within q) :
    settle c rate_ by_ q s = settle c rate_ by_ stop s := by
  simp only [settle] at fits ⊢
  rw [Turn.Pacer.next_free fits]

variable {x : roce.RoceSenderRecord} {key : EventKey} {node : NodeId} {flow : FlowId} {kind : roce.RoceSenderKind}
  {priority : U8} {input : Option RoceAckHeader} {emitted : Option roce.RoceEmission} {leaves : Option U64} {line : Nat}

/-- The parts that all four steps share. -/
private theorem passes (shown : Shows x key node flow kind priority g r g' r' input emitted leaves) (moved : Moved g r g' r')
    (stands : Stands g r) (stands' : Stands g' r') (traced : Traced (senderConfig r) stop (senderState g r))
    (traced' : Traced (senderConfig r) stop (senderState g' r'))
    (rest : ∀ row : SenderRow, row.key = EventProof.key key → row.kind = rowKind kind → row.config = senderConfig r →
      row.before = senderState g r → row.after = senderState g' r' → row.inputAcknowledgment = input.map (·.acknowledgment.val) →
      row.inputCeEcho = input.map (·.ce_echo) → row.emission = emitted.map emission → row.endNs = leaves.map (·.val) →
      validSenderConfig row.config = true → validSenderState row.config row.before = true →
      validSenderState row.config row.after = true →
      checkSenderShape row = .ok () ∧
        ∀ q, row.after.pacer.Within q → replaySender row (rate r') q = some (row.after, row.emission)) :
    Passes (senderRow x line) g r g' r' := by
  have same := moved.same_config
  have config : (senderRow x line).config = senderConfig r := shown.config.trans same
  have before : (senderRow x line).before = senderState g r := shown.before.1
  have after : (senderRow x line).after = senderState g' r' := shown.after.1
  have valid' := stands'.valid (by rw [same]; exact traced')
  rw [same] at valid'
  obtain ⟨shape, step⟩ := rest (senderRow x line) (by simp only [senderRow, shown.key]) (by simp only [senderRow, shown.kind])
    config before after (by simp only [senderRow, shown.ack, Option.map_map]; rfl) (by simp only [senderRow, shown.echo])
    (by simp only [senderRow, shown.emitted]) (by simp only [senderRow, shown.leaves]) (by rw [config]; exact traced.config)
    (by rw [config, before]; exact stands.valid traced) (by rw [config, after]; exact valid')
  refine ⟨⟨config, same⟩, before, after, shown.rate, ⟨?_, ?_⟩, shape, step⟩
  · rw [← stands.shows]; exact congrArg CardProof.statusOf shown.before.2.1
  · rw [← same, ← stands'.shows]; exact congrArg CardProof.statusOf shown.after.2.1

/-- **The row of a tick passes.** -/
theorem tick_passes {context : scalar.host.pair.Context} {tick : Option U64} {rows : scalar.host.RoceRows}
    (stands : Stands g r) (traced : Traced (senderConfig r) context.stop_time_ns.val (senderState g r))
    (stands' : Stands g' r') (ticks : Ticks context g r tick g' r' rows)
    (due : (senderState g r).pacer = .armed context.parent.key.time_ns.val) (phase : context.parent.key.phase = 1#u16)
    (shown : Shows x context.parent.key context.node context.flow .Tick context.class g r g' r' none none none) :
    Passes (senderRow x line) g r g' r' := by
  refine passes shown ticks.moved stands stands' traced (by rw [ticks.state]; exact traced.tick) ?_
  intro row key kind config before after ack echo emitted ends good old new
  constructor
  · unfold checkSenderShape
    simp only [Guard.at_then, Guard.at_last, kind, rowKind, good, old, new, ack, echo, emitted]
    simp [before, due, key, phase, EventProof.key]
  · intro q fits
    rw [after, ticks.state] at fits ⊢
    simp only [replaySender, kind, rowKind, config, before, key, EventProof.key, emitted, onTick]
    rw [settle_free fits]
    rfl

/-- **The row of a frame passes.** `rate_` : the link of the host has a rate, as the validator asks. -/
theorem frame_passes {context : scalar.host.pair.Context} {link : LinkDescriptor} {next sourced next' sourced' end_ : U64}
    {frame : scalar.host.pair.Frame} {rows : scalar.host.RoceRows} {packet : roce.RoceEmission}
    (stands : Stands g r) (traced : Traced (senderConfig r) context.stop_time_ns.val (senderState g r)) (stands' : Stands g' r')
    (frames : Frames context link g r next sourced frame g' r' next' sourced' rows end_ packet)
    (chosen : (senderState g r).pacer = .waiting) (phase : context.parent.key.phase = 2#u16) (some_ : 0 < link.rate_bps.val)
    (shown : Shows x context.parent.key context.node context.flow .Frame context.class g r g' r' none (some packet) (some end_)) :
    Passes (senderRow x line) g r g' r' := by
  have left := (send_live (stands.can_send chosen)).2.1
  have state := congrArg Prod.fst frames.step
  have sent := congrArg Prod.snd frames.step
  simp only at state sent
  have later : context.parent.key.time_ns.val < end_.val := by
    rw [frames.leaves]
    have bytes : 0 < packet.bytes.val := by
      have : packet.bytes.val = packetSize (senderConfig r) (senderState g r).nextPsn := congrArg Emission.bytes sent
      have mtu := stands.order.mtu
      rw [this]
      unfold packetSize
      omega
    have : 0 < DaysExecutor.serializationTimeNs packet.bytes.val link.rate_bps.val := by
      unfold DaysExecutor.serializationTimeNs DaysExecutor.ceilDiv
      have whole := Nat.div_add_mod (8 * packet.bytes.val * 1000000000) link.rate_bps.val
      split
      · rename_i even
        rw [even] at whole
        rcases Nat.eq_zero_or_pos (8 * packet.bytes.val * 1000000000 / link.rate_bps.val) with none_ | more
        · have := some_; rw [none_] at whole; omega
        · exact more
      · exact Nat.succ_pos _
    omega
  refine passes shown frames.moved stands stands' traced (by rw [state]; exact traced.frame stands.order left) ?_
  intro row key kind config before after ack echo emitted ends good old new
  constructor
  · unfold checkSenderShape
    simp only [Guard.at_then, Guard.at_last, kind, rowKind, good, old, new, ack, echo, emitted, ends]
    simp [before, chosen, key, phase, EventProof.key, later]
  · intro q fits
    rw [after, state] at fits ⊢
    simp only [replaySender, kind, rowKind, config, before, key, EventProof.key, emitted, ends, Option.map_some, sent, onFrame]
      at fits ⊢
    rw [settle_free fits]

/-- **The row of an ACK or a NACK passes.** -/
theorem reply_passes {parent : Event} {h : RoceAckHeader} {full : Bool} {stop : U64} {timers : scalar.qp.Timers}
    {row_ : Option dcqcn.DcqcnTransitionRecord} {k : dcqcn.DcqcnAdvance} {priority : U8}
    (stands : Stands g r) (traced : Traced (senderConfig r) stop.val (senderState g r)) (stands' : Stands g' r')
    (replies : Replies node parent flow h nack full stop g r timers row_ g' r' k) (phase : parent.key.phase = 0#u16)
    (shown : Shows x parent.key node flow (if nack then .Nack else .Ack) priority g r g' r' (some h) none none) :
    Passes (senderRow x line) g r g' r' := by
  refine passes shown replies.moved stands stands' traced (by rw [replies.state]; exact traced.reply) ?_
  intro row key kind config before after ack echo emitted ends good old new
  have bound : h.acknowledgment.val ≤ (senderState g r).bytesEmitted := replies.bound
  constructor
  · unfold checkSenderShape
    cases nack <;>
      simp only [Guard.at_then, Guard.at_last, kind, rowKind, good, old, new, ack, echo, emitted, Bool.false_eq_true,
        ite_false, ite_true] <;>
      simp [before, key, phase, EventProof.key, bound]
  · intro q fits
    rw [after, replies.state] at fits ⊢
    cases nack <;>
      simp only [replaySender, kind, rowKind, config, before, key, EventProof.key, emitted, ack, Option.map_some,
        Bool.false_eq_true, ite_false, ite_true, onFeedback] at fits ⊢ <;>
      rw [settle_free fits] <;> rfl

/-- **The row of a timeout passes.** -/
theorem timeout_passes {parent : Event} {full : Bool} {stop : U64} {row_ : Option dcqcn.DcqcnTransitionRecord} {deadline : U64}
    {tick : Option U64} {priority : U8}
    (stands : Stands g r) (traced : Traced (senderConfig r) stop.val (senderState g r)) (stands' : Stands g' r')
    (expires : Expires parent flow full stop g r row_ deadline tick g' r')
    (due : (senderState g r).rtoDeadlineNs = some parent.key.time_ns.val) (phase : parent.key.phase = 1#u16)
    (shown : Shows x parent.key node flow .Timeout priority g r g' r' none none none) :
    Passes (senderRow x line) g r g' r' := by
  refine passes shown expires.moved stands stands' traced (by rw [expires.state]; exact traced.timeout) ?_
  intro row key kind config before after ack echo emitted ends good old new
  constructor
  · unfold checkSenderShape
    simp only [Guard.at_then, Guard.at_last, kind, rowKind, good, old, new, ack, echo, emitted]
    simp [before, due, key, phase, EventProof.key]
  · intro q fits
    rw [after, expires.state] at fits ⊢
    simp only [replaySender, kind, rowKind, config, before, key, EventProof.key, emitted, onTimeout] at fits ⊢
    rw [settle_free fits]
    rfl

/-! ## The stop time -/

open LeanGuard.Days.Turn (Pacer)

/-- If the checker does not know the stop time, the one that it takes fits the row too. -/
theorem stop_free {p : Pacer} {stop : Nat} {known : Option Nat} (known_ : known = none ∨ known = some stop) (within : p.Within stop)
    (small : ∀ t, p = .armed t → t ≤ maxU64) : p.Within (stopFor known p) := by
  rcases known_ with rfl | rfl
  · simp only [stopFor, Option.getD_none]
    cases p with
    | armed t => exact small t rfl
    | stopped t =>
      have : stop < t := within
      simp only [Turn.Pacer.Within]
      omega
    | waiting => trivial
    | resting => trivial
  · exact within

theorem armed_small {given armed : Bool} {next : ScheduledEmission} {t : Nat} (pacer : CardProof.pacerOf given next armed = .armed t) :
    t ≤ maxU64 := by
  unfold CardProof.pacerOf at pacer
  cases armed <;> cases given <;> cases status : next.status <;> simp [status] at pacer
  all_goals (rw [← pacer]; exact U64.le_max _)

theorem stop_bounds {p : Pacer} {stop : Nat} {known : Option Nat} {line : Nat} {bounds : StopBounds}
    (known_ : known = none ∨ known = some stop) (within : p.Within stop) : ∃ after, checkStop known line p bounds = .ok after := by
  rcases known_ with rfl | rfl <;> cases p <;> simp only [checkStop, Guard.at_then] <;> first
    | exact ⟨_, decide_eq_true within, rfl⟩
    | exact ⟨_, rfl⟩

/-- **The checker accepts the row of each step and goes on with the new state of the sender.** The premises are about what lies
outside the row:

* `continues`: the checker knows the state before the step, with its controller `old`, or this is the first tick.
* `join`: the row of the controller fits, and leaves its present rate.
* `card`, `names`: the card has sent the frame before this one, and the payloads of a node grow.
* `known`: the checker is told the stop time of the run, or none. -/
theorem Passes.accepted {row : SenderRow} {stop : Nat} {known : Option Nat} {track : SenderTrack}
    {d : Option DcqcnEventLog.Row} {old new : Option Dcqcn.State} (passes : Passes row g r g' r')
    (traced : Traced (senderConfig r) stop (senderState g' r')) (known_ : known = none ∨ known = some stop)
    (prior : old = (track.flows.get? (row.nodeId, row.flowId)).bind (·.controller))
    (continues : Guard.Continues row (track.flows.get? (row.nodeId, row.flowId)))
    (before : rateOf (senderConfig r) old = RoceProof.rate r)
    (join : checkControllerJoin row d old = .ok new ∧ rateOf (senderConfig r) new = RoceProof.rate r')
    (card : row.endNs.isSome → track.busyUntil.getD row.nodeId 0 ≤ row.key.timeNs)
    (names : ∀ previous payload, track.lastPayload.get? row.nodeId = some previous → row.emittedPayload = some payload →
      previous < payload) :
    ∃ after, checkSenderItem known track row d = .ok after ∧
      after.flows.get? (row.nodeId, row.flowId) = some ⟨senderConfig r', senderState g' r', new, row.dataClass⟩ := by
  have within : row.after.pacer.Within stop := by rw [passes.after]; exact traced.within
  have free : row.after.pacer.Within (stopFor known row.after.pacer) :=
    stop_free known_ within fun t pacer => armed_small (by rw [passes.after] at pacer; exact pacer)
  obtain ⟨bounds, limits⟩ := stop_bounds (line := row.srcLine) (bounds := track.stop) known_ within
  let busy := match row.endNs with | none => track.busyUntil | some end_ => track.busyUntil.insert row.nodeId end_
  let last := match row.emittedPayload with | none => track.lastPayload | some p => track.lastPayload.insert row.nodeId p
  refine ⟨⟨track.flows.insert (row.nodeId, row.flowId) ⟨row.config, row.after, new, row.dataClass⟩, last, busy, bounds⟩,
    (Guard.accepts_iff ..).mpr ⟨old, new, prior, continues, passes.shape, join.1, ?_, ?_, ⟨?_, ?_⟩, limits, ?_, ?_, rfl⟩, ?_⟩
  · rw [passes.config.1, join.2]; exact passes.rate
  · rw [passes.config.1, join.2]; exact passes.step _ free
  · rw [passes.config.1, before, passes.before]; exact passes.status.1
  · rw [passes.config.1, join.2, passes.after]; exact passes.status.2
  · unfold Guard.Sends
    cases ends : row.endNs with
    | none => simp only [busy, ends]
    | some end_ => exact ⟨card (by simp [ends]), by simp only [busy, ends]⟩
  · unfold Guard.Names
    cases names_ : row.emittedPayload with
    | none => simp only [last, names_]
    | some payload => exact ⟨fun previous found => names previous payload found names_, by simp only [last, names_]⟩
  · simp only [Std.HashMap.get?_eq_getElem?, Std.HashMap.getElem?_insert_self, passes.config.1, passes.after, passes.config.2]

end RoceProof
