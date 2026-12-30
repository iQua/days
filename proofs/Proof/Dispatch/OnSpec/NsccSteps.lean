import Proof.Dispatch.OnSpec.NsccHistory
import Proof.Nscc.Reply

/-!
# The steps of one pair with NSCC in a run

Each theorem is about one successful call of the program at the sender of a pair, or at its receiver. The caller gives what holds before
the call (`Known`), the event, and the packet that has arrived. It gets the step of the specification and what holds after the call. The
bounds that the theorems of the group Nscc ask for, on the round trip, the counters and the bytes of the receiver, are gone: they follow
from the history.

`Accept/NsccStart.lean` has the start: `Known` holds for a pair that has sent nothing in an image that the validator accepts, and for a
pair whose stage starts in the run. A pair of a saved state that has already sent needs `Known` at that state as a premise.
-/

namespace DispatchProof.OnSpec.Nscc

open Aeneas Aeneas.Std Result Protocols RustTime RustTime.event RustTime.image RustTime.roce_selective
open SelectiveSpec (sizeOfOrd minAckSizeBytes totalPackets)
open SelectiveProof (selectiveSenderState conf nackOf ackOf Moved Live receiverState)
open RoceProof (note freshPayload emission)
open NsccProof (Holds configOf stateOf ackSpend nackSpend timeoutSpend onClock mostEvents)

variable {g g' : FlowGeneratorState} {r r' : RoceGenerator} {s s' : RoceSelectiveSenderState} {n : nscc.NsccSender}
  {stop budget at_ : Nat} {H : Sent} {q : NsccSpec.Sender}

/-- **What a run knows of one sender with NSCC between two of its steps.** -/
structure Known (g : FlowGeneratorState) (r : RoceGenerator) (s : RoceSelectiveSenderState) (n : nscc.NsccSender) (stop : Nat) (H : Sent)
    (budget at_ : Nat) (q : NsccSpec.Sender) : Prop where
  /-- The rows of the program are the sender of the specification. -/
  holds : Holds g r s n (flowBytes r) budget q
  /-- This sender has done what the history says. -/
  story : Story (conf r s) (configOf n.config) stop H budget at_ q
  /-- What the pair can send until the end of the run leaves room in the counters. -/
  limits : Limits (conf r s) (configOf n.config) stop

/-! ## What the history gives -/

theorem Known.sound (h : Known g r s n stop H budget at_ q) : Sound (conf r s) q := by
  have stands := h.holds.stands
  refine ⟨?_, fun o low below new none_ => ?_⟩
  · rw [stands.recovery]
    exact NsccProof.valid_of_inv minAckSizeBytes stands.recovered
  · have known := stands.known o
    have una : q.recovery.unaOrd = s.una_ord.val := by rw [stands.recovery]; rfl
    have high : q.recovery.highOrd = s.high_ord.val := by rw [stands.recovery]; rfl
    rw [ite_eq_left ⟨by omega, by omega, new⟩, none_] at known
    cases known

/-- The configuration of a pair stays in the run. -/
theorem Known.after {n' : nscc.NsccSender} {budget' at_' : Nat} {H' : Sent} {q' : NsccSpec.Sender} (h : Known g r s n stop H budget at_ q)
    {g₀ : FlowGeneratorState} (moved : Moved g₀ r s g' r' s') (config : n'.config = n.config)
    (holds : Holds g' r' s' n' (flowBytes r) budget' q')
    (story : Story (conf r s) (configOf n.config) stop H' budget' at_' q') : Known g' r' s' n' stop H' budget' at_' q' := by
  have same : conf r' s' = conf r s := moved.same_config _
  have bytes : flowBytes r' = flowBytes r := by unfold flowBytes; rw [moved.sender]
  exact ⟨by rw [bytes]; exact holds, by rw [same, config]; exact story, by rw [same, config]; exact h.limits⟩

/-! ## The five steps of the sender -/

/-- **The tick.** -/
theorem tick_step {context : scalar.host.pair.Context} {rows rows' : scalar.host.RoceRows} {tick : Option U64}
    {control : Option nscc.NsccSender} (h : Known g r s n context.stop_time_ns.val H budget at_ q)
    (run : scalar.host.pair.selective_tick context g r s (some n) rows = ok (.Ok tick, g', r', control, rows')) :
    let q' := NsccSpec.tick (conf r s) (configOf n.config) context.parent.key.time_ns.val context.stop_time_ns.val q
    control = some n ∧ Known g' r' s n context.stop_time_ns.val H budget (max at_ context.parent.key.time_ns.val) q' ∧
      tick.map (·.val) = q'.recovery.pacer.due ∧ Moved g r s g' r' s := by
  obtain ⟨rfl, holds, due, moved⟩ := NsccProof.tick_spec h.holds run
  exact ⟨rfl, h.after moved rfl holds (h.story.tick _), due, moved⟩

/-- **What the caller says about the card when it serves the pair.** -/
structure Serves (q : NsccSpec.Sender) (at_ now stop : Nat) : Prop where
  /-- The card chooses only a pair that waits: `CardProof.choose_spec`. -/
  chosen : q.recovery.pacer = .waiting
  /-- The card is free: the last frame of the pair has left it, and the events come in the order of their times. -/
  free : at_ ≤ now
  /-- The run handles no event after its end. -/
  early : now ≤ stop

/-- **A frame.** The history grows by this frame, and the packet names it. -/
theorem frame_step {context : scalar.host.pair.Context} {link : LinkDescriptor} {next sourced next' sourced' : U64}
    {rows rows' : scalar.host.RoceRows} {frame : scalar.host.pair.Frame} {control : Option nscc.NsccSender}
    (h : Known g r s n context.stop_time_ns.val H budget at_ q)
    (serves : Serves q at_ context.parent.key.time_ns.val context.stop_time_ns.val)
    (run : scalar.host.pair.selective_frame context g r s (some n) next sourced link rows =
      ok (.Ok frame, g', r', s', control, next', sourced', rows')) :
    ∃ (end_ : U64) (packet : roce.RoceEmission) (n' : nscc.NsccSender) (q' : NsccSpec.Sender) (ord : Nat),
      control = some n' ∧ n'.config = n.config ∧
      Known g' r' s' n' context.stop_time_ns.val ((ord, context.parent.key.time_ns.val) :: H) (budget + packet.bytes.val) end_.val q' ∧
      Names (conf r s) ((ord, context.parent.key.time_ns.val) :: H) packet.psn.val context.parent.key.time_ns.val packet.retransmission ∧
      packet.bytes.val = sizeOfOrd r.pacer.mtu_bytes.val r.pacer.total_bytes.val ord ∧
      end_.val = context.parent.key.time_ns.val + DaysExecutor.serializationTimeNs packet.bytes.val link.rate_bps.val ∧
      NsccSpec.frame (conf r s) (configOf n.config) context.parent.key.time_ns.val end_.val context.stop_time_ns.val q =
        some (q', emission packet, frame.timer_ns.map (·.val)) ∧
      frame.data = ⟨packet.payload, context.flow, packet.bytes, false,
        .RoceData ⟨packet.psn, context.parent.key.time_ns, packet.retransmission⟩⟩ ∧
      freshPayload context.node context.node_count next sourced packet.payload next' sourced' ∧
      frame.tick_ns.map (·.val) = q'.recovery.pacer.due ∧ Moved g r s g' r' s' := by
  obtain ⟨end_, packet, n', q', rfl, config, holds, -, -, ends, step, data, fresh, due, moved⟩ := NsccProof.frame_spec h.holds
    serves.chosen (h.story.frame_room h.limits serves.chosen serves.free serves.early) run
  obtain ⟨ord, psn, bytes, copy, story⟩ := h.story.frame h.sound serves.chosen serves.free serves.early
    (by rw [ends]; exact Nat.le_add_right _ _) step
  exact ⟨end_, packet, n', q', ord, rfl, config, h.after moved config holds story, ⟨ord, psn, copy⟩, bytes, ends, step, data, fresh, due,
    moved⟩

/-- **What the caller says about an ACK that arrives.** -/
structure AckArrives (c : SelectiveSpec.Config) (H : Sent) (mtu total : U64) (packet : PacketDescriptor) (now stop : Nat) (t : Trip)
    (left : Nat) (hdr : nscc.RoceNsccAckHeader) (reply : RoceSelectiveAckHeader) : Prop where
  /-- The host reads the kind of the packet. -/
  kind : packet.kind = .RoceNsccAck hdr
  /-- The ACK left its host with these words (`AckWaits.leaves`), and no node on its way changes them. -/
  words : AckLeft mtu total t left hdr reply
  /-- It answers a copy of this history (`data_step`), and stays such an answer while more frames leave (`Trip.Of.later`). -/
  trip : t.Of c H
  /-- The run handles no event after its end. -/
  early : now ≤ stop

/-- **An ACK.** The step is that of the ACK which the receiver of the specification has made. -/
theorem ack_step {node : NodeId} {parent : Event} {packet : PacketDescriptor} {hdr : nscc.RoceNsccAckHeader}
    {reply : RoceSelectiveAckHeader} {priority : U8} {stop : U64} {stage full : Bool}
    {out : scalar.selective.SelectiveFeedbackResult} {control : Option nscc.NsccSender} {t : Trip} {left : Nat}
    (h : Known g r s n stop.val H budget at_ q)
    (arrives : AckArrives (conf r s) H r.pacer.mtu_bytes r.pacer.total_bytes packet parent.key.time_ns.val stop.val t left hdr reply)
    (run : scalar.selective.feedback_ack g r s (some n) node parent packet priority stop stage full =
      ok (.Ok out, g', r', s', control)) :
    ∃ count n' q' budget', count.val = g.feedback.arrivals.val + 1 ∧ control = some n' ∧ n'.config = n.config ∧
      Known g' r' s' n' stop.val H budget' (max at_ parent.key.time_ns.val) q' ∧
      NsccSpec.ack (conf r s) (configOf n.config) parent.key.time_ns.val stop.val (t.packet left) q =
        some (q', ⟨out.timers.superseded_ns.map (·.val), out.timers.timer_ns.map (·.val)⟩) ∧
      out.timers.tick_ns.map (·.val) = q.recovery.pacer.scheduled q'.recovery.pacer ∧
      Moved (note g count) r s g' r' s' ∧ out.dcqcn = none ∧
      ∃ size : U64, size.val = sizeOfOrd r.pacer.mtu_bytes.val r.pacer.total_bytes.val t.ord ∧
        out.completed_stage = if stage = true ∧ r.snd_una.val < r.pacer.total_bytes.val ∧ r.pacer.total_bytes.val ≤ r'.snd_una.val
          then some (r'.snd_una, s'.first_send_time_ns.getD 0#u64, size) else none := by
  obtain ⟨wire, sack, -, time, trigger, said, reads⟩ := arrives.words
  have stands := h.holds.stands
  have reported : (t.packet left).rcvdUnits ≤ NsccSpec.rcvdUnits (sentBytes (conf r s) H) := units_mono arrives.trip.sent
  have spend : ∀ y, ackSpend r s (selectiveSenderState g r s) y (t.packet left).rcvdUnits n.state.prev_rcvd_units.val =
      NsccProof.ackCharge q.recovery.exhausted (bytesOf (conf r s) q.recovery.pendingRepairs) (bytesOf (conf r s) y.pendingRepairs)
        (t.packet left).rcvdUnits q.control.prevRcvdUnits := fun y => by
    rw [stands.recovery, stands.control]; rfl
  obtain ⟨count, n', q', counted, rfl, config, holds, step, due, moved, quiet, stage'⟩ := NsccProof.ack_spec h.holds arrives.kind wire
    sack.symm said
    (fun x is counts => by
      rw [reads.time, ← arrives.trip.copy.meant (h.story.records _ x is) counts]
      rfl)
    (arrives.early.trans h.limits.early) (Nat.mul_le_mul_left 256 (units_mono arrives.trip.total)) run
    (fun y _ applied => by
      rw [spend]
      refine h.story.room h.limits (h.story.ack_charges h.sound (units := (t.packet left).rcvdUnits) (by rw [stands.recovery]; exact applied)) ?_
      have := h.story.reported
      split <;> omega)
  refine ⟨count, n', q', _, counted, rfl, config, h.after moved config holds ?_, step, due, moved, quiet, stage'⟩
  rw [spend, ← holds.stands.recovery]
  exact h.story.ack h.sound reported step

/-- **What the caller says about a NACK that arrives.** -/
structure NackArrives (c : SelectiveSpec.Config) (H : Sent) (hdr : RoceSelectiveNackHeader) (now stop : Nat) : Prop where
  /-- It echoes a copy of this history: the frame names the copy (`frame_step`), the switch that trims the packet keeps the three words
  (`trimmed_keeps`), the receiver echoes them (`trimmed_answers`), and `Names.later` holds while more frames leave. -/
  names : Names c H hdr.acknowledgment.val hdr.echoed_sent_time_ns.val hdr.retransmission
  /-- The run handles no event after its end. -/
  early : now ≤ stop

/-- **A NACK.** -/
theorem nack_step {node : NodeId} {parent : Event} {packet : PacketDescriptor} {hdr : RoceSelectiveNackHeader} {priority : U8}
    {stop : U64} {full : Bool} {out : scalar.selective.SelectiveFeedbackResult} {control : Option nscc.NsccSender}
    (reason : NsccSpec.TrimReason) (h : Known g r s n stop.val H budget at_ q)
    (arrives : NackArrives (conf r s) H hdr parent.key.time_ns.val stop.val)
    (run : scalar.selective.feedback_nack g r s (some n) node parent packet hdr priority stop full =
      ok (.Ok out, g', r', s', control)) :
    ∃ count n' q' budget', count.val = g.feedback.arrivals.val + 1 ∧ control = some n' ∧ n'.config = n.config ∧
      Known g' r' s' n' stop.val H budget' (max at_ parent.key.time_ns.val) q' ∧
      (NsccSpec.nack (conf r s) (configOf n.config) parent.key.time_ns.val stop.val reason hdr.retransmission (nackOf r hdr) q).map onClock =
        some (q', ⟨out.timers.superseded_ns.map (·.val), out.timers.timer_ns.map (·.val)⟩) ∧
      out.timers.tick_ns.map (·.val) = q.recovery.pacer.scheduled q'.recovery.pacer ∧
      Moved (note g count) r s g' r' s' ∧ out.dcqcn = none ∧ out.completed_stage = none := by
  have stands := h.holds.stands
  obtain ⟨ord, psn, copy⟩ := arrives.names
  have target : (nackOf r hdr).targetOrd = ord := by
    show hdr.acknowledgment.val / r.pacer.mtu_bytes.val = ord
    rw [psn]
    exact Nat.mul_div_cancel _ h.limits.mtu
  obtain ⟨count, n', q', counted, rfl, config, holds, step, due, moved, quiet, none_⟩ := NsccProof.nack_spec reason h.holds
    (fun x is counts => by
      rw [target] at is
      exact (copy.meant (h.story.records _ x is) counts).symm)
    (arrives.early.trans h.limits.early) run
    (fun y _ applied => h.story.room h.limits (h.story.nack_charges h.sound (by rw [stands.recovery]; exact applied)) h.story.reported |>
      fun room => by rw [stands.recovery] at room; exact room)
  refine ⟨count, n', q', _, counted, rfl, config, h.after moved config holds ?_, step, due, moved, quiet, none_⟩
  obtain ⟨⟨q₁, timers⟩, exact_, clock⟩ := Option.map_eq_some_iff.mp step
  have story := (h.story.nack h.sound exact_).clocked (t := timers)
  have is : (onClock (q₁, timers)).1 = q' := congrArg Prod.fst clock
  have repairs : q₁.recovery.pendingRepairs = (selectiveSenderState g' r' s').pendingRepairs := by
    rw [← holds.stands.recovery, ← is]; rfl
  have spend : nackSpend r (nackOf r hdr).targetOrd (selectiveSenderState g r s) (selectiveSenderState g' r' s') =
      nackBytes (conf r s) (nackOf r hdr).targetOrd q.recovery q₁.recovery := by
    unfold nackSpend nackBytes
    rw [← repairs, stands.recovery]
    rfl
  rw [spend, ← is]
  exact story

/-- **The retransmission timeout.** An older timer than the last one that the pair has set changes nothing. -/
theorem timeout_step {node : NodeId} {parent : Event} {flow : FlowId} {priority : U8} {stop : U64} {full : Bool}
    {out : Option scalar.selective.SelectiveTimeoutResult} {control : Option nscc.NsccSender} (h : Known g r s n stop.val H budget at_ q)
    (run : scalar.selective.timeout g r s (some n) node parent flow priority stop full = ok (.Ok out, g', r', s', control)) :
    match out with
    | none => ¬Live g r s parent ∧ g' = g ∧ r' = r ∧ s' = s ∧ control = some n
    | some out => Live g r s parent ∧ ∃ n' q' budget', control = some n' ∧ n'.config = n.config ∧
        Known g' r' s' n' stop.val H budget' (max at_ parent.key.time_ns.val) q' ∧
        onClock (NsccSpec.timeout (conf r s) (configOf n.config) parent.key.time_ns.val stop.val s.timer_generation.val q) =
          (q', ⟨none, out.timer_ns.map (·.val)⟩) ∧
        out.tick_ns.map (·.val) = q.recovery.pacer.scheduled q'.recovery.pacer ∧ Moved g r s g' r' s' ∧ out.dcqcn = none := by
  have stands := h.holds.stands
  have result := NsccProof.timeout_spec h.holds run fun up => by
    have up' : q.recovery.exhausted = false := by rw [stands.recovery]; exact up
    have room := h.story.room h.limits (h.story.timeout_charges parent.key.time_ns.val h.sound up') h.story.reported
    rw [stands.recovery] at room
    exact room
  cases out with
  | none => exact result
  | some out =>
  obtain ⟨live, n', q', rfl, config, holds, step, due, moved, quiet⟩ := result
  refine ⟨live, n', q', _, rfl, config, h.after moved config holds ?_, step, due, moved, quiet⟩
  generalize exact_ : NsccSpec.timeout (conf r s) (configOf n.config) parent.key.time_ns.val stop.val s.timer_generation.val q = after at step
  obtain ⟨q₁, timers⟩ := after
  have story := (h.story.timeout h.sound (by rw [stands.recovery]; exact live.1) exact_).clocked (t := timers)
  have is : (onClock (q₁, timers)).1 = q' := congrArg Prod.fst step
  have repairs : q₁.recovery.pendingRepairs = (selectiveSenderState g' r' s').pendingRepairs := by
    rw [← holds.stands.recovery, ← is]; rfl
  have spend : timeoutSpend r (selectiveSenderState g r s) (selectiveSenderState g' r' s') =
      bytesOf (conf r s) q₁.recovery.pendingRepairs - bytesOf (conf r s) q.recovery.pendingRepairs := by
    rw [repairs, stands.recovery]
    rfl
  rw [spend, ← is]
  exact story

/-! ## The receiver -/

/-- **What a run knows of the receiver of the pair.** `c` is the configuration of its sender, and `H` the frames that this sender has
sent. -/
structure Hears (c : SelectiveSpec.Config) (H : Sent) (p : RoceSelectiveReceiverState) (count : U64) : Prop where
  /-- The row is valid, and its counter has what it holds. -/
  row : Receiver p count
  /-- The validator pairs each sender with a receiver of the same flow, packet size and window. No step changes these. -/
  mtu : c.sender.mtuBytes = p.mtu_bytes.val
  total : c.sender.totalBytes = p.total_bytes.val
  window : c.reorderPackets = p.reorder_packets.val
  /-- What it holds has left the sender. -/
  sent : Receives c H (receiverState p) count.val

theorem Hears.later {c : SelectiveSpec.Config} {H H' : Sent} {p : RoceSelectiveReceiverState} {count : U64} (h : Hears c H p count)
    (more : H <:+ H') : Hears c H' p count := { h with sent := h.sent.later more }

/-- **What the caller says about a data packet that arrives.** -/
structure DataArrives (c : SelectiveSpec.Config) (H : Sent) (packet : PacketDescriptor) (header : RoceDataHeader) : Prop where
  /-- The host reads the kind of the packet. -/
  kind : packet.kind = .RoceData header
  /-- The frame names its copy (`frame_step`). No switch changes the three words, and `Names.later` holds while more frames leave. -/
  names : Names c H header.psn.val header.sent_time_ns.val header.retransmission

/-- **A data packet at the receiver.** The history does not grow. If there is an answer, it is an ACK that waits for the link
(`AckWaits.leaves`), and its trip belongs to the history (`AckArrives`). -/
theorem data_step {c : SelectiveSpec.Config} {node : NodeId} {nodes : U64} {key : EventKey} {packet : PacketDescriptor}
    {header : RoceDataHeader} {p p' : RoceSelectiveReceiverState} {count received next sourced received' next' sourced' : U64}
    {counted : Option U64} {idle pending full ready pending' : Bool} {arrival : scalar.selective.SelectiveArrival}
    {feedback : Option scalar.selective.SelectiveFeedback} {trace : Option mechanism_trace.MechanismTransitionRecord}
    (h : Hears c H p count) (arrives : DataArrives c H packet header)
    (arrive : scalar.selective.arrive p packet header = ok (.Ok arrival, p'))
    (answer : scalar.selective.answer node nodes key packet header p' arrival (some count) received next sourced idle pending full =
      ok (.Ok (feedback, ready, trace), counted, received', next', sourced', pending')) :
    ∃ count' out, counted = some count' ∧ Hears c H p' count' ∧
      SelectiveSpec.onData c.sender.mtuBytes c.sender.totalBytes c.reorderPackets (receiverState p)
        ⟨header.psn.val, packet.size_bytes.val, packet.ecn_marked⟩ = some out ∧
      receiverState p' = out.state ∧ count'.val = NsccSpec.countRcvd count.val packet.size_bytes.val out.action ∧
      p' = { p with expected_ord := p'.expected_ord, expected_psn := p'.expected_psn, high_ord := p'.high_ord, received := p'.received } ∧
      received'.val = received.val + 1 ∧
      match out.reply, feedback with
      | none, none => ready = false ∧ next' = next ∧ sourced' = sourced ∧ pending' = pending
      | some ack, some f => ∃ hdr, f.kind = .RoceNsccAck hdr ∧ f.bytes = p.ack_size_bytes ∧
          freshPayload node nodes next sourced f.payload next' sourced' ∧ ready = (idle && !pending) ∧ pending' = (pending || ready) ∧
          AckWaits p.mtu_bytes p.total_bytes ⟨ack, header.sent_time_ns.val, header.retransmission, key.time_ns.val, count'.val⟩ hdr ∧
          Trip.Of c H ⟨ack, header.sent_time_ns.val, header.retransmission, key.time_ns.val, count'.val⟩
      | _, _ => False := by
  obtain ⟨count', out, rfl, row, step, state, value, keeps, grown, both⟩ := answers h.row arrives.kind arrive answer
  rw [← h.mtu, ← h.total, ← h.window] at step
  obtain ⟨sent, about⟩ := h.sent.data (arrived := key.time_ns.val)
    (SelectiveProof.validReceiverState_of_ReceiverInv h.mtu h.total h.window h.row.inv) arrives.names step
  rw [← value, ← state] at sent
  refine ⟨count', out, rfl, ⟨row, by rw [keeps]; exact h.mtu, by rw [keeps]; exact h.total, by rw [keeps]; exact h.window, sent⟩, step,
    state, value, keeps, grown, ?_⟩
  cases said : out.reply with
  | none => rw [said] at both; cases feedback with
    | none => exact both
    | some => exact both.elim
  | some ack =>
    rw [said] at both
    cases feedback with
    | none => exact both.elim
    | some f =>
      obtain ⟨hdr, kind, bytes, fresh, wakes, waits, -, words⟩ := both
      refine ⟨hdr, kind, bytes, fresh, wakes, waits, words, ?_⟩
      have trip := about ack said
      rw [← value] at trip
      exact trip

end DispatchProof.OnSpec.Nscc
