import Proof.Roce.Joined
import Proof.Roce.Rows
import Proof.Selective.Frame
import Proof.Selective.Nack
import Proof.Selective.Replay
import Proof.Selective.Timeout

/-!
# The rows of a selective sender pass the checker

`senderRow` is the row that the checker reads for a row of the full trace. For each step of a sender, the checker computes the new
state and the packet itself, and finds what the row says (`Passes`). With `accepts_iff`, the checker then goes on with the new state
of the sender (`Passes.accepted`).
-/

namespace SelectiveProof

open Aeneas Aeneas.Std Result Protocols RustTime RustTime.event RustTime.image RustTime.roce RustTime.dcqcn SelectiveSpec
open RustTime.roce_selective hiding need
open RoceProof (senderConfig rate emission)
open DcqcnProof (counts cfg)
open LeanGuard.Days.RoceEventLog (SenderKind checkStop stopFor)
open LeanGuard.Days.RoceSelectiveEventLog

variable {g g' : FlowGeneratorState} {r r' : RoceGenerator} {s s' : RoceSelectiveSenderState}

def rowKind : RoceSelectiveSenderKind → SenderKind
  | .Tick => .tick
  | .Frame => .frame
  | .Ack => .ack
  | .Nack => .nack
  | .Timeout => .timeout

/-- A selective ACK, as the checker reads it. -/
def wire (h : RoceSelectiveAckHeader) : AckWire :=
  ⟨h.acknowledgment.val, h.sack_bitmap.val, h.trigger_offset.val, h.sack_offset.val, h.ce_echo⟩

/-- A row of the trace, as the checker reads it. -/
def senderRow (x : RoceSelectiveSenderRecord) (line : Nat) : SenderRow where
  key := EventProof.key x.key
  nodeId := x.node.val
  flowId := x.flow.val
  kind := rowKind x.kind
  dataClass := x.data_class.val
  config := ⟨⟨x.mtu_bytes.val, x.total_bytes.val, x.rto_ns.val, x.window_bytes.val, x.variable_window, x.maximum_rate_bps.val,
    x.initial_rate_bps.val, match x.congestion_control with | .Dcqcn => .dcqcn | .None | .Nscc => .none⟩, minAckSizeBytes,
    x.reorder_packets.val, x.retry_limit.val⟩
  rateBps := x.rate_bps.val
  inputAck := x.input_ack.map wire
  inputNackPsn := x.input_nack_psn.map (·.val)
  inputCeEcho := x.input_ce_echo
  emission := x.emitted.map emission
  emittedPayload := x.emitted.map (·.payload.val)
  endNs := x.end_ns.map (·.val)
  before := viewed x.before
  after := viewed x.after
  srcLine := line

/-! ## What a log needs -/

/-- What a log needs of a sender beyond `Stands`: a valid configuration, and a tick within the run. It holds of a sender that starts,
and each step keeps it. -/
structure Traced (c : Config) (stop : Nat) (x : SelectiveSenderState) : Prop where
  config : validConfig c = true
  within : x.pacer.Within stop

variable {c : Config} {x y : SelectiveSenderState} {rate_ now by_ end_ stop token : Nat}

theorem Traced.settled (h : Traced c stop x) (within : y.pacer.Within stop) : Traced c stop (settle c rate_ by_ stop y) :=
  ⟨h.config, LeanGuard.Days.Turn.Pacer.within_next within⟩

theorem Traced.tick (h : Traced c stop x) : Traced c stop (onTick c rate_ now stop x) := h.settled trivial

theorem Traced.frame {e t} (h : Traced c stop x) (step : onFrame c rate_ now end_ stop x = some (y, e, t)) : Traced c stop y := by
  simp only [onFrame, Option.map_eq_some_iff, Prod.mk.injEq, Prod.exists] at step
  obtain ⟨z, _, _, sent, rfl, -⟩ := step
  refine h.settled ?_
  have : z.pacer = .resting := by
    simp only [send, Option.map_eq_some_iff] at sent
    obtain ⟨_, -, sent⟩ := sent
    split_ifs at sent <;> cases sent <;> rfl
  rw [this]; trivial

theorem Traced.ack {a t} (h : Traced c stop x) (step : onAck c rate_ now stop a x = some (y, t)) : Traced c stop y := by
  simp only [onAck, Option.map_eq_some_iff, Prod.mk.injEq, Prod.exists] at step
  obtain ⟨z, _, applied_, rfl, -⟩ := step
  refine h.settled ?_
  have : z.pacer = x.pacer := by
    revert applied_
    unfold applyAck
    dsimp only
    split
    · intro h; cases h
    · split <;> intro h <;> simp only [Option.some.injEq, Prod.mk.injEq] at h <;> rw [← h.1]
  rw [this]; exact h.within

theorem Traced.nack {a t} (h : Traced c stop x) (step : (onNack c rate_ now stop a x).map onClock = some (y, t)) : Traced c stop y := by
  rw [clock_nack] at step
  simp only [Option.map_eq_some_iff, Prod.mk.injEq, Prod.exists] at step
  obtain ⟨_, _, ⟨z, t, applied_, rfl, rfl⟩, rfl, -⟩ := step
  refine h.settled ?_
  change z.pacer.Within stop
  have : z.pacer = x.pacer := by
    revert applied_
    unfold applyNack
    dsimp only
    split
    · intro h; cases h
    · split <;> intro h <;> simp only [Option.some.injEq, Prod.mk.injEq] at h <;> rw [← h.1]
  rw [this]; exact h.within

theorem Traced.timeout (h : Traced c stop x) : Traced c stop (onClock (onTimeout c rate_ now stop token x)).1 := by
  suffices plain : Traced c stop (onTimeout c rate_ now stop token x).1 from ⟨plain.config, plain.within⟩
  unfold onTimeout
  split
  · refine h.settled ?_
    have : (applyTimeout c now x).1.pacer = x.pacer := by unfold applyTimeout; split <;> rfl
    rw [this]; exact h.within
  · exact h

theorem Traced.start (config : validConfig c = true) (early : now ≤ stop) : Traced c stop (initialSender now false) :=
  ⟨config, early⟩

/-- Any stop time that fits the new pacer gives the same new state. -/
theorem settle_free {q : Nat} (fits : (settle c rate_ by_ stop x).pacer.Within q) :
    settle c rate_ by_ q x = settle c rate_ by_ stop x := by
  simp only [settle] at fits ⊢
  rw [LeanGuard.Days.Turn.Pacer.next_free fits]

/-! ## The steps -/

/-- **What the checker finds in a row.** `step` leaves the stop time open, because the checker of this log does not know it. -/
structure Passes (row : SenderRow) (g : FlowGeneratorState) (r : RoceGenerator) (s : RoceSelectiveSenderState)
    (g' : FlowGeneratorState) (r' : RoceGenerator) (s' : RoceSelectiveSenderState) : Prop where
  config : row.config = conf r s ∧ conf r' s' = conf r s
  before : row.before = viewOfSender (conf r s) (rate r) (selectiveSenderState g r s)
  after : row.after = viewOfSender (conf r s) (rate r') (selectiveSenderState g' r' s')
  rate : row.rateBps = rate r'
  shape : checkSenderShape row (selectiveSenderState g r s) = .ok ()
  step : ∀ q, row.after.pacer.Within q → replaySenderStep row (RoceProof.rate r') q (selectiveSenderState g r s) =
    some (selectiveSenderState g' r' s', row.emission)

variable {m : RoceSelectiveSenderRecord} {key : EventKey} {node : NodeId} {flow : FlowId} {kind : RoceSelectiveSenderKind}
  {priority : U8} {ack : Option RoceSelectiveAckHeader} {nack : Option U64} {echo : Option Bool} {emitted : Option RoceEmission}
  {leaves : Option U64} {line : Nat}

/-- The parts that all steps share. -/
private theorem passes (shown : Shows m key node flow kind priority g r s g' r' s' ack nack echo emitted leaves)
    (moved : Moved g r s g' r' s')
    (rest : ∀ row : SenderRow, row.key = EventProof.key key → row.kind = rowKind kind → row.config = conf r s →
      row.after.pacer = (selectiveSenderState g' r' s').pacer → row.inputAck = ack.map wire → row.inputNackPsn = nack.map (·.val) →
      row.inputCeEcho = echo → row.emission = emitted.map emission → row.endNs = leaves.map (·.val) →
      checkSenderShape row (selectiveSenderState g r s) = .ok () ∧
        ∀ q, row.after.pacer.Within q → replaySenderStep row (rate r') q (selectiveSenderState g r s) =
          some (selectiveSenderState g' r' s', row.emission)) :
    Passes (senderRow m line) g r s g' r' s' := by
  have same : conf r' s' = conf r s := moved.same_config _
  have after : (senderRow m line).after = viewOfSender (conf r s) (rate r') (selectiveSenderState g' r' s') := by
    rw [← same]; exact shown.after.1
  obtain ⟨shape, step⟩ := rest (senderRow m line) (by simp only [senderRow, shown.key]) (by simp only [senderRow, shown.kind])
    (shown.config.trans same) (by rw [after]; rfl) (by simp only [senderRow, shown.ack]) (by simp only [senderRow, shown.nack])
    (by simp only [senderRow, shown.echo]) (by simp only [senderRow, shown.emitted]) (by simp only [senderRow, shown.leaves])
  exact ⟨⟨shown.config.trans same, same⟩, shown.before.1, after, shown.rate, shape, step⟩

open RoceProof.Guard (at_then at_last)

/-- **The row of a tick passes.** -/
theorem tick_passes {context : scalar.host.pair.Context} {tick : Option U64} {rows : scalar.host.RoceRows}
    (ticks : Ticks context g r s tick g' r' rows)
    (due : (selectiveSenderState g r s).pacer = .armed context.parent.key.time_ns.val) (phase : context.parent.key.phase = 1#u16)
    (shown : Shows m context.parent.key context.node context.flow .Tick context.class g r s g' r' s none none none none none) :
    Passes (senderRow m line) g r s g' r' s := by
  refine passes shown ticks.moved ?_
  intro row key kind config after ack nack echo emitted ends
  constructor
  · unfold checkSenderShape
    simp [at_last, kind, rowKind, due, key, phase, EventProof.key]
  · intro q fits
    rw [after, ticks.state] at fits
    simp only [replaySenderStep, kind, rowKind, config, key, EventProof.key, emitted, Option.map_none]
    rw [ticks.state]
    simp only [onTick] at fits ⊢
    rw [settle_free fits]

/-- **The row of a frame passes.** `some_`: the link of the host has a rate, as the validator asks. -/
theorem frame_passes {context : scalar.host.pair.Context} {link : LinkDescriptor} {next sourced next' sourced' end_ : U64}
    {frame : scalar.host.pair.Frame} {rows : scalar.host.RoceRows} {packet : RoceEmission}
    (frames : Frames context link g r s next sourced frame g' r' s' next' sourced' rows end_ packet)
    (chosen : (selectiveSenderState g r s).pacer = .waiting) (phase : context.parent.key.phase = 2#u16)
    (some_ : 0 < link.rate_bps.val)
    (shown : Shows m context.parent.key context.node context.flow .Frame context.class g r s g' r' s' none none none (some packet)
      (some end_)) :
    Passes (senderRow m line) g r s g' r' s' := by
  have later : context.parent.key.time_ns.val < end_.val := by
    have := RoceProof.time_pos frames.filled some_
    rw [frames.leaves]
    omega
  refine passes shown frames.moved ?_
  intro row key kind config after ack nack echo emitted ends
  constructor
  · unfold checkSenderShape
    simp [at_then, at_last, kind, rowKind, chosen, key, phase, EventProof.key, ends, later]
  · intro q fits
    have step := frames.step
    simp only [onFrame, Option.map_eq_some_iff, Prod.mk.injEq, Prod.exists] at step
    obtain ⟨z, e, t, sent, state, rfl, -⟩ := step
    rw [after, ← state] at fits
    simp only [replaySenderStep, kind, rowKind, config, key, EventProof.key, emitted, ends, Option.map_some, Option.bind_some, onFrame,
      sent]
    rw [settle_free fits, state]

/-- The checker reads the same ACK from the wire as the sender. -/
theorem wire_ack {h : RoceSelectiveAckHeader} {t} (offset : 0 ≤ ((ackOf r h).cackOrd : Int) + h.trigger_offset.val)
    (step : applyAck (conf r s) now (ackOf r h) x = some t) :
    decodeAckWire (conf r s).sender.mtuBytes (conf r s).sender.totalBytes (conf r s).reorderPackets (wire h) = some (ackOf r h) := by
  have legal : ¬((ackOf r h).cackPsn != frontierBytes (conf r s).sender.mtuBytes (conf r s).sender.totalBytes (ackOf r h).cackOrd ||
      !legalAckAnchor (ackOf r h).cackOrd (ackOf r h).triggerOrd (ackOf r h).sackBaseOrd x.highOrd (conf r s).reorderPackets) =
        true := by
    intro bad
    unfold applyAck at step
    dsimp only at step
    rw [ite_eq_left bad] at step
    cases step
  simp only [legalAckAnchor, Bool.or_eq_true, not_or, bne_iff_ne, ne_eq, not_not, Bool.not_eq_true', Bool.not_eq_false,
    Bool.and_eq_true, decide_eq_true_eq] at legal
  obtain ⟨whole, ⟨⟨⟨⟨-, -⟩, -⟩, base⟩, near⟩, far⟩ := legal
  have trig : ((ackOf r h).cackOrd : Int) + h.trigger_offset.val = ((ackOf r h).triggerOrd : Int) := (Int.toNat_of_nonneg offset).symm
  have small : (ackOf r h).cackPsn ≤ (conf r s).sender.totalBytes ∧ ((ackOf r h).cackPsn = (conf r s).sender.totalBytes ∨
      (ackOf r h).cackPsn % (conf r s).sender.mtuBytes = 0) := by
    rw [whole]; unfold frontierBytes
    rcases Nat.le_total ((ackOf r h).cackOrd * (conf r s).sender.mtuBytes) (conf r s).sender.totalBytes with le | ge
    · rw [Nat.min_eq_left le]; exact ⟨le, .inr (Nat.mul_mod_left _ _)⟩
    · rw [Nat.min_eq_right ge]; exact ⟨le_rfl, .inl rfl⟩
  have cond : ((wire h).cackPsn > (conf r s).sender.totalBytes || ((wire h).cackPsn != (conf r s).sender.totalBytes &&
      (wire h).cackPsn % (conf r s).sender.mtuBytes != 0)) = false := by
    have a : ¬(wire h).cackPsn > (conf r s).sender.totalBytes := Nat.not_lt.mpr small.1
    rcases small.2 with all | mult
    · simp [show (wire h).cackPsn = (conf r s).sender.totalBytes from all]
    · simp [a, show (wire h).cackPsn % (conf r s).sender.mtuBytes = 0 from mult]
  unfold decodeAckWire
  split
  · rename_i bad
    exact absurd (cond.symm.trans bad) (by simp)
  · dsimp only
    split
    · rename_i bad
      exact absurd bad (not_lt.mpr offset)
    · split
      · rename_i bad
        simp only [Bool.or_eq_true, decide_eq_true_eq] at bad
        have bad : ((ackOf r h).triggerOrd ≥ (ackOf r h).cackOrd + (conf r s).reorderPackets ∨
            (ackOf r h).cackOrd > (ackOf r h).triggerOrd + (conf r s).reorderPackets) ∨
            h.sack_offset.val ≥ (conf r s).reorderPackets := bad
        have : (ackOf r h).sackBaseOrd = (ackOf r h).cackOrd + h.sack_offset.val := rfl
        omega
      · rfl

/-- **The row of an ACK passes.** -/
theorem ack_passes {parent : Event} {h : RoceSelectiveAckHeader} {stage full : Bool} {stop : U64}
    {out : scalar.selective.SelectiveFeedbackResult} {k : DcqcnAdvance}
    (acks : Acks node parent flow h priority stage full stop g r s out g' r' s' k) (phase : parent.key.phase = 0#u16)
    (shown : Shows m parent.key node flow .Ack priority g r s g' r' s' (some h) none (some h.ce_echo) none none) :
    Passes (senderRow m line) g r s g' r' s' := by
  refine passes shown acks.reacts.moved ?_
  intro row key kind config after ack nack echo emitted ends
  constructor
  · unfold checkSenderShape
    simp [at_last, kind, rowKind, key, phase, EventProof.key]
  · intro q fits
    have step := acks.step
    simp only [onAck, Option.map_eq_some_iff, Prod.mk.injEq, Prod.exists] at step
    obtain ⟨z, t, applied_, state, -⟩ := step
    rw [after, ← state] at fits
    simp only [replaySenderStep, kind, rowKind, config, key, EventProof.key, emitted, ack, Option.map_some, Option.bind_some,
      wire_ack acks.offset applied_, onAck, applied_, Option.map_none]
    rw [settle_free fits, state]

/-- **The row of a NACK passes.** -/
theorem nack_passes {parent : Event} {h : RoceSelectiveNackHeader} {full : Bool} {stop : U64}
    {out : scalar.selective.SelectiveFeedbackResult} {k : DcqcnAdvance} (stands : Stands g r s)
    (nacks : Nacks node parent flow h priority full stop g r s out g' r' s' k) (phase : parent.key.phase = 0#u16)
    (shown : Shows m parent.key node flow .Nack priority g r s g' r' s' none (some h.acknowledgment) (some h.ce_echo) none none) :
    Passes (senderRow m line) g r s g' r' s' := by
  refine passes shown nacks.reacts.moved ?_
  intro row key kind config after ack nack echo emitted ends
  constructor
  · unfold checkSenderShape
    simp [at_last, kind, rowKind, key, phase, EventProof.key]
  · intro q fits
    have step := nacks.step
    rw [clock_nack] at step
    simp only [Option.map_eq_some_iff, Prod.mk.injEq, Prod.exists] at step
    obtain ⟨_, _, ⟨z, t, applied_, rfl, rfl⟩, state, -⟩ := step
    rw [after, ← state] at fits
    have mtu : (conf r s).sender.mtuBytes ≠ 0 := stands.inv.facts.mtu.ne'
    have whole : h.acknowledgment.val % (conf r s).sender.mtuBytes = 0 := by
      by_contra odd
      have bad : (decide ((nackOf r h).targetOrd ≥ (selectiveSenderState g r s).highOrd) ||
          (nackOf r h).targetPsn != psnOfOrd (conf r s).sender.mtuBytes (nackOf r h).targetOrd) = true := by
        rw [Bool.or_eq_true, bne_iff_ne]
        refine .inr fun same => odd ?_
        have : h.acknowledgment.val = h.acknowledgment.val / r.pacer.mtu_bytes.val * r.pacer.mtu_bytes.val := same
        exact Nat.mod_eq_zero_of_dvd ⟨h.acknowledgment.val / r.pacer.mtu_bytes.val, this.trans (Nat.mul_comm _ _)⟩
      unfold applyNack at applied_
      dsimp only at applied_
      rw [ite_eq_left bad] at applied_
      cases applied_
    have read : (⟨h.acknowledgment.val / (conf r s).sender.mtuBytes, h.acknowledgment.val, h.ce_echo⟩ : SelectiveNack) = nackOf r h := rfl
    simp only [replaySenderStep, kind, rowKind, config, key, EventProof.key, emitted, nack, echo, Option.map_some, Option.bind_some,
      mtu, whole, decide_false, Bool.false_or, bne_self_eq_false, Bool.false_eq_true, ite_false, Option.getD_some, read, onNack,
      applied_, Option.map_none]
    exact congrArg (fun w => some (w, none)) ((settle_free fits).trans state)

/-- **The row of a timeout passes.** -/
theorem timeout_passes {parent : Event} {full : Bool} {stop bound : U64} {out : scalar.selective.SelectiveTimeoutResult}
    {k : DcqcnAdvance} (live : Live g r s parent) (expires : Expires node parent flow priority full stop g r s out g' r' s' bound k)
    (phase : parent.key.phase = 1#u16)
    (shown : Shows m parent.key node flow .Timeout priority g r s g' r' s' none none none none none) :
    Passes (senderRow m line) g r s g' r' s' := by
  refine passes shown expires.reacts.moved ?_
  intro row key kind config after ack nack echo emitted ends
  have live := live.1
  constructor
  · unfold checkSenderShape
    simp only [at_last, kind, rowKind, key, phase, EventProof.key, Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨rfl, live⟩
  · intro q fits
    have step := congrArg Prod.fst expires.step
    rw [onTimeout, ite_eq_left live] at step
    have state : settle (conf r s) (rate r') parent.key.time_ns.val stop.val
        (onClock (applyTimeout (conf r s) parent.key.time_ns.val (selectiveSenderState g r s))).1 =
          selectiveSenderState g' r' s' := step
    rw [after, ← state] at fits
    simp only [replaySenderStep, kind, rowKind, config, key, EventProof.key, emitted, Option.map_none]
    rw [onTimeout, ite_eq_left (show liveTimeout (selectiveSenderState g r s) parent.key.time_ns.val
      (selectiveSenderState g r s).timerGeneration = true from live)]
    exact congrArg (fun z => some (z, none)) ((settle_free fits).trans state)

/-! ## The rate -/

open RoceProof (rateAfter controllerRow)

theorem Ticks.join {context : scalar.host.pair.Context} {tick : Option U64} {rows : scalar.host.RoceRows}
    (h : Ticks context g r s tick g' r' rows) (full : context.full = true) : rateAfter rows.controller line (rate r) = rate r' :=
  (full ▸ h.controller).join

theorem Frames.join {context : scalar.host.pair.Context} {link : LinkDescriptor} {next sourced next' sourced' end_ : U64}
    {frame : scalar.host.pair.Frame} {rows : scalar.host.RoceRows} {packet : RoceEmission}
    (h : Frames context link g r s next sourced frame g' r' s' next' sourced' rows end_ packet) (full : context.full = true) :
    rateAfter rows.controller line (rate r) = rate r' :=
  (full ▸ h.controller).join

/-- After a reply or a timeout. -/
theorem Reacts.join {echo : Bool} {bound : U64} {tick : Option U64} {k : DcqcnAdvance} (stands : Stands g r s)
    (h : Reacts g r s echo bound tick g' r' s' k) :
    rateAfter (controlRow key node flow true (cuts r s s' echo) (finishes r s s') bound r.controller r'.controller k) line (rate r) =
      rate r' := by
  unfold controlRow
  split
  · rfl
  · rename_i none_
    have controller := h.controller
    rw [control_split g g' r r' s s' echo bound stands.ready] at controller
    exact (RoceProof.reacted_join controller (by simpa only [Bool.true_and, Bool.not_eq_true] using none_)).symm

/-! ## The next state of the checker -/

/-- **The checker accepts the row of each step and goes on with the new state of the sender.** The premises are about what lies
outside the row:

* `continues`: the checker knows the state before the step (`knownFlow`). It has it from the row before this one, or this is the
  first tick of the sender.
* `join`: the row of the controller leaves the present rate, and without one the rate has not changed (`Ticks.join`, `Frames.join`,
  `Reacts.join`). -/
theorem Passes.accepted {row : SenderRow} {stop : Nat} {track : SenderTrack} {d : Option LeanGuard.Days.DcqcnEventLog.Row}
    (passes : Passes row g r s g' r' s') (traced : Traced (conf r s) stop (selectiveSenderState g' r' s'))
    (continues : knownFlow row (track.flows.get? (row.nodeId, row.flowId)) = ⟨conf r s, selectiveSenderState g r s, RoceProof.rate r⟩)
    (join : (d.map (·.after.currentRateBps)).getD (RoceProof.rate r) = RoceProof.rate r') :
    ∃ after, checkSenderItem track row d = .ok after ∧
      after.flows.get? (row.nodeId, row.flowId) = some ⟨conf r' s', selectiveSenderState g' r' s', RoceProof.rate r'⟩ := by
  have within : row.after.pacer.Within stop := by rw [passes.after]; exact traced.within
  obtain ⟨bounds, limits⟩ := RoceProof.stop_bounds (known := none) (line := row.srcLine) (bounds := track.stop) (.inl rfl) within
  have step := passes.step _ (RoceProof.stop_free (known := none) (.inl rfl) within fun t pacer =>
    RoceProof.armed_small (by rw [passes.after] at pacer; exact pacer))
  let old : FlowState := ⟨conf r s, selectiveSenderState g r s, RoceProof.rate r⟩
  let new : FlowState := ⟨row.config, selectiveSenderState g' r' s', RoceProof.rate r'⟩
  have accepts : Guard.Accepts track row d ⟨track.flows.insert (row.nodeId, row.flowId) new, bounds⟩ old new := {
    prior := continues.symm
    config := ⟨by rw [passes.config.1]; exact traced.config, passes.config.1.symm, rfl⟩
    before := by rw [passes.config.1]; exact passes.before
    shape := passes.shape
    rate := ⟨passes.rate, join.symm⟩
    step := step
    shown := by rw [passes.config.1]; exact passes.after
    stop := limits
    flows := rfl }
  refine ⟨_, (Guard.accepts_iff ..).mpr ⟨old, new, accepts⟩, ?_⟩
  simp only [new, Std.HashMap.get?_eq_getElem?, Std.HashMap.getElem?_insert_self, passes.config.1, passes.config.2]

end SelectiveProof
