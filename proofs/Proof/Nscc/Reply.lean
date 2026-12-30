import Proof.Roce.Feedback
import Proof.Nscc.Holds
import Proof.Selective.Nack

/-!
# An ACK and a NACK at a sender with NSCC

`selective::feedback_ack` with the ACK of NSCC is `NsccSpec.ack`, and `selective::feedback_nack` is `NsccSpec.nack`. Both first do the
step of selective recovery. A deadline that is later than the last ns of the clock is stored as this last ns (`onClock`).
-/

namespace NsccProof

open Aeneas Aeneas.Std Result Protocols RustTime RustTime.event RustTime.image
open SelectiveSpec (mem sizeOfOrd totalPackets SelectiveSenderState minAckSizeBytes TimerChange)
open SelectiveProof (SenderInv sliceSet selectiveConfig selectiveSenderState conf CursorLeMin facts_iff Moved applied ackOf nackOf
  uses_dcqcn echo_call halt_spec prior_same)
open RoceProof (rate Ready enabled note note_spec prior_refines)
open CardProof (ran)

variable {g g' : FlowGeneratorState} {r r₁ r' : RoceGenerator} {s s₁ s' : roce_selective.RoceSelectiveSenderState}
  {n : nscc.NsccSender} {bytes budget : Nat} {q : NsccSpec.Sender}

theorem Holds.noted (h : Holds g r s n bytes budget q) (k : U64) : Holds (note g k) r s n bytes budget q :=
  ⟨h.kind, by
    have moved := h.stands.move (g' := note g k) (facts_iff.mpr {h.stands.recovered.facts with}) rfl
    have same : ({ q with recovery := selectiveSenderState (note g k) r s } : NsccSpec.Sender) = q := by
      rw [show selectiveSenderState (note g k) r s = selectiveSenderState g r s from rfl, ← h.stands.recovery]
    rwa [same] at moved, h.few, h.cursor, h.ready, h.mode, h.window, h.line, h.kept, h.outstanding, h.unacknowledged⟩

/-- The first call of each reply and each timeout: the DCQCN controller has nothing to do. -/
theorem idle_controller {halt : Bool} {now : U64} {c : dcqcn.DcqcnController} {x : dcqcn.DcqcnAdvance}
    {o : Option (dcqcn.DcqcnController × dcqcn.DcqcnAdvance)} (h : Holds g r s n bytes budget q)
    (first : scalar.dcqcn_materialize r.controller halt now = ok (o, c))
    (count : (match (generalizing := false) o with
      | none => dcqcn.DcqcnAdvance.Insts.CoreDefaultDefault.default
      | some p => let (_, applied) := p; ok applied) = ok x) : c = r.controller ∧ x = DcqcnProof.zeroAdvance := by
  obtain ⟨a, d, prior⟩ := prior_refines halt r now h.ready
  obtain ⟨rfl, rfl⟩ := prior_same prior first count
  exact quiet h.ready h.off prior

theorem idle_rate : dcqcn.DcqcnAdvance.applied_rate_change DcqcnProof.zeroAdvance = ok false := by
  rw [DcqcnProof.applied_rate_change_refines]
  simp [DcqcnProof.counts, DcqcnProof.zeroAdvance]

theorem waiting_same (same : r₁.pacer = r.pacer) (x : SelectiveSenderState) : waiting r₁ x = waiting r x := by
  unfold waiting; rw [same]

theorem ack_config {n n' : nscc.NsccSender} {total now : U64} {before : nscc.BeforeAck} {header : nscc.RoceNsccAckHeader}
    (run : nscc.NsccSender.ack n total s before header now = ok n') : n'.config = n.config := by
  unfold nscc.NsccSender.ack at run
  split at run
  · cases CardProof.same run; rfl
  · iterate 9 obtain ⟨_, -, run⟩ := ran run
    cases CardProof.same run; rfl

theorem nack_config {n n' : nscc.NsccSender} {total target sent now : U64} {again : Bool}
    (run : nscc.NsccSender.nack n total target sent again now = ok n') : n'.config = n.config := by
  unfold nscc.NsccSender.nack at run
  iterate 4 obtain ⟨_, -, run⟩ := ran run
  cases CardProof.same run; rfl

/-- The bytes that an ACK adds to the budget. -/
def ackSpend (r : RoceGenerator) (s : roce_selective.RoceSelectiveSenderState) (before after : SelectiveSenderState) (units prev : Nat) : Nat :=
  ackCharge s.exhausted (waiting r before) (waiting r after) units prev

/-- **`feedback_ack` with an ACK of NSCC is `ack`.** `wire`, `sack` and `said`: what the ACK says is what its header has
(`ack_carries`). `meant`: if the round trip counts, its time is that of the last copy (`last_copy`). `early`: the present is before the
last time that NSCC admits. `known`: the receiver has not counted more than the bytes of the flow. `few`: the budget has room,
whatever the ACK does to the recovery. -/
theorem ack_spec {node : NodeId} {parent : Event} {packet : PacketDescriptor} {hdr : nscc.RoceNsccAckHeader}
    {reply : roce_selective.RoceSelectiveAckHeader} {priority : U8} {stop : U64} {stage full : Bool}
    {out : scalar.selective.SelectiveFeedbackResult} {control : Option nscc.NsccSender} {a : NsccSpec.AckPacket} {time trigger : U64}
    (h : Holds g r s n bytes budget q) (kind : packet.kind = .RoceNsccAck hdr)
    (wire : nscc.RoceNsccAckHeader.selective hdr r.pacer.mtu_bytes r.pacer.total_bytes = ok reply) (sack : a.sack = ackOf r reply)
    (said : Says hdr a time trigger)
    (meant : ∀ x ∈ q.record a.sack.triggerOrd, x.resends = a.retx.toNat → time.val = x.sentNs + a.serviceNs)
    (early : parent.key.time_ns.val ≤ maxTimeNs) (known : 256 * a.rcvdUnits ≤ bytes)
    (run : scalar.selective.feedback_ack g r s (some n) node parent packet priority stop stage full =
      ok (.Ok out, g', r', s', control))
    (few : ∀ y t, SelectiveSpec.applyAck (conf r s) parent.key.time_ns.val a.sack (selectiveSenderState g r s) = some (y, t) →
      budget + ackSpend r s (selectiveSenderState g r s) y a.rcvdUnits n.state.prev_rcvd_units.val < mostEvents) :
    ∃ count n' q', count.val = g.feedback.arrivals.val + 1 ∧ control = some n' ∧ n'.config = n.config ∧
      Holds g' r' s' n' bytes (budget + ackSpend r s (selectiveSenderState g r s) (selectiveSenderState g' r' s') a.rcvdUnits
        n.state.prev_rcvd_units.val) q' ∧
      NsccSpec.ack (conf r s) (configOf n.config) parent.key.time_ns.val stop.val a q =
        some (q', ⟨out.timers.superseded_ns.map (·.val), out.timers.timer_ns.map (·.val)⟩) ∧
      out.timers.tick_ns.map (·.val) = q.recovery.pacer.scheduled q'.recovery.pacer ∧
      Moved (note g count) r s g' r' s' ∧ out.dcqcn = none ∧
      ∃ size : U64, size.val = sizeOfOrd r.pacer.mtu_bytes.val r.pacer.total_bytes.val a.sack.triggerOrd ∧
        out.completed_stage = if stage = true ∧ r.snd_una.val < r.pacer.total_bytes.val ∧ r.pacer.total_bytes.val ≤ r'.snd_una.val
          then some (r'.snd_una, s'.first_send_time_ns.getD 0#u64, size) else none := by
  unfold scalar.selective.feedback_ack at run
  obtain ⟨⟨res, g₁⟩, counted, run⟩ := ran run
  simp only [uncurry_apply_pair] at run
  pass run as none_
  obtain ⟨k, rfl, count⟩ := note_spec counted
  clear counted
  replace h := h.noted k
  change (note g k).feedback.arrivals.val = _ at count
  suffices ∃ n' q', control = some n' ∧ n'.config = n.config ∧
      Holds g' r' s' n' bytes (budget + ackSpend r s (selectiveSenderState (note g k) r s) (selectiveSenderState g' r' s') a.rcvdUnits
        n.state.prev_rcvd_units.val) q' ∧
      NsccSpec.ack (conf r s) (configOf n.config) parent.key.time_ns.val stop.val a q =
        some (q', ⟨out.timers.superseded_ns.map (·.val), out.timers.timer_ns.map (·.val)⟩) ∧
      out.timers.tick_ns.map (·.val) = q.recovery.pacer.scheduled q'.recovery.pacer ∧
      Moved (note g k) r s g' r' s' ∧ out.dcqcn = none ∧
      ∃ size : U64, size.val = sizeOfOrd r.pacer.mtu_bytes.val r.pacer.total_bytes.val a.sack.triggerOrd ∧
        out.completed_stage = if stage = true ∧ r.snd_una.val < r.pacer.total_bytes.val ∧ r.pacer.total_bytes.val ≤ r'.snd_una.val
          then some (r'.snd_una, s'.first_send_time_ns.getD 0#u64, size) else none by
    obtain ⟨n', q', rest⟩ := this
    exact ⟨k, n', q', count, rest⟩
  replace few : ∀ y t, SelectiveSpec.applyAck (conf r s) parent.key.time_ns.val a.sack (selectiveSenderState (note g k) r s) =
      some (y, t) → budget + ackSpend r s (selectiveSenderState (note g k) r s) y a.rcvdUnits n.state.prev_rcvd_units.val <
        mostEvents := few
  clear count
  generalize note g k = g at h run few ⊢
  obtain ⟨before, -, run⟩ := ran run
  obtain ⟨b, asked, run⟩ := ran run
  obtain ⟨⟨s₀, frozen⟩, choice, run⟩ := ran run
  obtain ⟨rfl, rfl⟩ := halt_spec h.stands.recovered (by rw [asked, bind_ok]; exact choice)
  simp only [uncurry_apply_pair] at run
  obtain ⟨⟨o, c'⟩, first, run⟩ := ran run
  simp only [uncurry_apply_pair] at run
  obtain ⟨x', counting, run⟩ := ran run
  obtain ⟨rfl, rfl⟩ := idle_controller h first counting
  -- the acknowledgment
  simp only [kind, wire, bind_ok] at run
  obtain ⟨prior, asked', run⟩ := ran run
  obtain ⟨⟨res, r₁, s₁⟩, acked, run⟩ := ran run
  simp only [uncurry_apply_pair] at run
  cases res with
  | Err e => simp at run
  | Ok u =>
  cases u with
  | none => simp at run
  | some u =>
  dsimp only at run
  obtain ⟨n', told, run⟩ := ran run
  obtain ⟨state, inv, cursor, same, ⟨old, trig, near, far⟩, up, rise⟩ :=
    SelectiveProof.ack_applied minAckSizeBytes h.stands.recovered h.cursor acked
  have pacer₁ : r₁.pacer = r.pacer := by obtain ⟨⟨_, _, eq⟩, -⟩ := same; rw [eq]
  have off₁ : enabled r₁ = false := by
    have := h.off
    obtain ⟨⟨_, _, eq⟩, -⟩ := same; rw [eq]; exact this
  have old : u.old_snd_una = r.snd_una := old
  -- DCQCN has no part in any of the next steps
  obtain ⟨⟨r₂, froze⟩, step, run⟩ := ran run
  simp only [uses_dcqcn, off₁, ite_self, bind_ok] at step
  cases CardProof.same step
  simp only [uncurry_apply_pair, Bool.false_eq_true, ite_false, bind_ok] at run
  obtain ⟨⟨r₄, s₄, fed⟩, step, run⟩ := ran run
  obtain ⟨rfl, rfl, fed'⟩ := echo_call (SelectiveProof.is_complete_refines (ackSize := 0) inv) step
  obtain rfl : fed = false := by rw [fed', off₁, Bool.and_false]
  simp only [uncurry_apply_pair, Bool.false_eq_true, ite_false, bind_ok, idle_rate, ite_self] at run
  -- the next turn
  obtain ⟨⟨res, g₂, r₇, k₂⟩, decided, run⟩ := ran run
  simp only [uncurry_apply_pair] at run
  pass run as found
  -- the controller of NSCC
  have spend : ackCharge s₀.exhausted (waiting r (selectiveSenderState g r s₀)) (waiting r₄ (selectiveSenderState g r₄ s₄)) a.rcvdUnits
      n.state.prev_rcvd_units.val = ackSpend r s₀ (selectiveSenderState g r s₀) (selectiveSenderState g r₄ s₄) a.rcvdUnits
        n.state.prev_rcvd_units.val := by
    unfold ackSpend; rw [waiting_same pacer₁]
  obtain ⟨⟨g₃, r₈, s₅, ended', back⟩, step, rest⟩ := ran run
  simp only [uncurry_apply_pair] at rest
  obtain ⟨size, sized, value⟩ := SelectiveProof.size_of_ord_refines r.pacer.mtu_bytes r.pacer.total_bytes u.trigger_ord
    (SelectiveProof.packet_start h.stands.recovered.facts.mtu (by have := h.stands.recovered.facts.high; omega)).le
  have untouched : s' = s₅ := by
    cases before with
    | none => cases CardProof.same rest; rfl
    | some v =>
      obtain ⟨_, -, rest⟩ := ran rest
      obtain ⟨_, -, rest⟩ := ran rest
      cases CardProof.same rest; rfl
  have kept : g₃ = g₂ ∧ s₅ = s₄ ∧ r₈ = r₇ ∧ back = some (k₂.getD n') ∧
      ∀ size, roce_selective.size_of_ord r₇.pacer.mtu_bytes r₇.pacer.total_bytes u.trigger_ord = ok size →
        ended' = if stage = true ∧ r.snd_una.val < r.pacer.total_bytes.val ∧ r.pacer.total_bytes.val ≤ r₇.snd_una.val
          then some (r₇.snd_una, s₄.first_send_time_ns.getD 0#u64, size) else none := by
    rw [old] at step
    split at step
    · rename_i before'
      have before' : r.snd_una.val < r.pacer.total_bytes.val := before'
      obtain ⟨⟨a₁, a₂, a₃, a₄, a₅⟩, inner, step⟩ := ran step
      simp only [uncurry_apply_pair] at step
      obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ : a₁ = g₃ ∧ { r₇ with pacer := a₂ } = r₈ ∧ a₃ = s₅ ∧ a₄ = ended' ∧ a₅ = back := by
        have e := CardProof.same step
        simpa only [Prod.mk.injEq] using e
      split at inner
      · rename_i after'
        have after' : r.pacer.total_bytes.val ≤ r₇.snd_una.val := after'
        split at inner
        · rename_i asked
          obtain ⟨size', sized', inner⟩ := ran inner
          obtain ⟨⟨o₄, i₄, b₄⟩, picked, inner⟩ := ran inner
          have picked : o₄ = s₄.first_send_time_ns ∧ i₄ = s₄.first_send_time_ns.getD 0#u64 ∧ b₄ = some (k₂.getD n') := by
            split at picked <;> rename_i first' <;> have e := CardProof.same picked <;> simp only [Prod.mk.injEq] at e <;>
              obtain ⟨rfl, rfl, rfl⟩ := e <;> exact ⟨by rw [first'], by rw [first']; rfl, by cases k₂ <;> rfl⟩
          obtain ⟨rfl, rfl, rfl⟩ := picked
          have e := CardProof.same inner
          simp only [Prod.mk.injEq] at e
          obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := e
          refine ⟨rfl, rfl, rfl, rfl, fun size sized => ?_⟩
          obtain rfl := CardProof.same (sized'.symm.trans sized)
          simp [asked, before', after']
        · rename_i asked
          have e := CardProof.same inner
          simp only [Prod.mk.injEq] at e
          obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := e
          exact ⟨rfl, rfl, rfl, by cases k₂ <;> rfl, fun _ _ => by simp [asked]⟩
      · rename_i after'
        have after' : ¬r.pacer.total_bytes.val ≤ r₇.snd_una.val := after'
        have e := CardProof.same inner
        simp only [Prod.mk.injEq] at e
        obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := e
        exact ⟨rfl, rfl, rfl, by cases k₂ <;> rfl, fun _ _ => by simp [after']⟩
    · rename_i before'
      have before' : ¬r.snd_una.val < r.pacer.total_bytes.val := before'
      have e := CardProof.same step
      simp only [Prod.mk.injEq] at e
      obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := e
      exact ⟨rfl, rfl, rfl, by cases k₂ <;> rfl, fun _ _ => by simp [before']⟩
  obtain ⟨rfl, rfl, rfl, isBack, ends⟩ := kept
  subst untouched
  have few' : budget + ackSpend r s₀ (selectiveSenderState g r s₀) (selectiveSenderState g r₄ s') a.rcvdUnits
      n.state.prev_rcvd_units.val < mostEvents := by
    rw [sack] at few
    have := few _ _ state
    exact this
  obtain ⟨prior', n'', seen, answered, after⟩ := ack_refines h.stands minAckSizeBytes parent.key.time_ns hdr a said inv same
    (sack ▸ state) meant early known (by rw [spend]; exact few')
  obtain rfl := CardProof.same (asked'.symm.trans seen)
  rw [pacer₁] at answered
  obtain rfl := CardProof.same (told.symm.trans answered)
  have config := ack_config told
  rw [spend] at after
  obtain ⟨rfl, holds, tick, moved⟩ := reacted_spec h after few' config cursor same rise decided
  have stage' := ends size (by
    have mtu : r₈.pacer.mtu_bytes = r.pacer.mtu_bytes := by rw [moved.sender]
    have total : r₈.pacer.total_bytes = r.pacer.total_bytes := by rw [moved.sender]
    rw [mtu, total]; exact sized)
  have result : control = some n' ∧ out.timers = ⟨u.superseded_deadline_ns, u.armed_deadline_ns, found⟩ ∧ out.completed_stage = ended' ∧
      out.dcqcn = none ∧ g' = g₃ ∧ r' = r₈ := by
    cases before with
    | none => cases CardProof.same rest; exact ⟨isBack, rfl, rfl, rfl, rfl, rfl⟩
    | some v =>
      obtain ⟨_, -, rest⟩ := ran rest
      obtain ⟨_, -, rest⟩ := ran rest
      cases CardProof.same rest; exact ⟨isBack, rfl, rfl, rfl, rfl, rfl⟩
  obtain ⟨rfl, timers, stage'', quiet', rfl, rfl⟩ := result
  refine ⟨n', _, rfl, config, holds, ?_, by rw [timers]; exact tick, moved, quiet', size, value.trans (by rw [trig, sack]),
    by rw [stage'', stage']⟩
  unfold NsccSpec.ack
  rw [h.stands.recovery, sack, state, timers]
  rfl

/-! ## The clock -/

/-- A step of the specification, as the stored state shows it: see `SelectiveProof.onClock`. -/
def onClock (step : NsccSpec.Sender × TimerChange) : NsccSpec.Sender × TimerChange :=
  let shown := SelectiveProof.onClock (step.1.recovery, step.2)
  ({ step.1 with recovery := shown.1 }, shown.2)

/-- The bytes that a NACK adds to the budget: those of its packet, if this packet now newly waits to be sent again. -/
def nackSpend (r : RoceGenerator) (target : Nat) (before after : SelectiveSenderState) : Nat :=
  if mem target after.pendingRepairs = true ∧ mem target before.pendingRepairs = false then
    sizeOfOrd r.pacer.mtu_bytes.val r.pacer.total_bytes.val target else 0

/-- **`feedback_nack` is `nack`.** The controller does not use the reason. `meant`: if the round trip counts, the NACK has the send time
of the last copy. `few`: the budget has room, whatever the NACK does to the recovery. -/
theorem nack_spec {node : NodeId} {parent : Event} {packet : PacketDescriptor} {hdr : RoceSelectiveNackHeader} {priority : U8}
    {stop : U64} {full : Bool} {out : scalar.selective.SelectiveFeedbackResult} {control : Option nscc.NsccSender}
    (reason : NsccSpec.TrimReason) (h : Holds g r s n bytes budget q)
    (meant : ∀ x ∈ q.record (nackOf r hdr).targetOrd, x.resends = hdr.retransmission.toNat → hdr.echoed_sent_time_ns.val = x.sentNs)
    (early : parent.key.time_ns.val ≤ maxTimeNs)
    (run : scalar.selective.feedback_nack g r s (some n) node parent packet hdr priority stop full =
      ok (.Ok out, g', r', s', control))
    (few : ∀ y t, SelectiveSpec.applyNack (conf r s) parent.key.time_ns.val (nackOf r hdr) (selectiveSenderState g r s) = some (y, t) →
      budget + nackSpend r (nackOf r hdr).targetOrd (selectiveSenderState g r s) y < mostEvents) :
    ∃ count n' q', count.val = g.feedback.arrivals.val + 1 ∧ control = some n' ∧ n'.config = n.config ∧
      Holds g' r' s' n' bytes (budget + nackSpend r (nackOf r hdr).targetOrd (selectiveSenderState g r s) (selectiveSenderState g' r' s')) q' ∧
      (NsccSpec.nack (conf r s) (configOf n.config) parent.key.time_ns.val stop.val reason hdr.retransmission (nackOf r hdr) q).map onClock =
        some (q', ⟨out.timers.superseded_ns.map (·.val), out.timers.timer_ns.map (·.val)⟩) ∧
      out.timers.tick_ns.map (·.val) = q.recovery.pacer.scheduled q'.recovery.pacer ∧
      Moved (note g count) r s g' r' s' ∧ out.dcqcn = none ∧ out.completed_stage = none := by
  unfold scalar.selective.feedback_nack at run
  obtain ⟨⟨res, g₁⟩, counted, run⟩ := ran run
  simp only [uncurry_apply_pair] at run
  pass run as none_
  obtain ⟨k, rfl, count⟩ := note_spec counted
  clear counted
  replace h := h.noted k
  suffices ∃ n' q', control = some n' ∧ n'.config = n.config ∧
      Holds g' r' s' n' bytes (budget + nackSpend r (nackOf r hdr).targetOrd (selectiveSenderState (note g k) r s) (selectiveSenderState g' r' s')) q' ∧
      (NsccSpec.nack (conf r s) (configOf n.config) parent.key.time_ns.val stop.val reason hdr.retransmission (nackOf r hdr) q).map onClock =
        some (q', ⟨out.timers.superseded_ns.map (·.val), out.timers.timer_ns.map (·.val)⟩) ∧
      out.timers.tick_ns.map (·.val) = q.recovery.pacer.scheduled q'.recovery.pacer ∧
      Moved (note g k) r s g' r' s' ∧ out.dcqcn = none ∧ out.completed_stage = none by
    obtain ⟨n', q', rest⟩ := this
    exact ⟨k, n', q', count, rest⟩
  replace few : ∀ y t, SelectiveSpec.applyNack (conf r s) parent.key.time_ns.val (nackOf r hdr) (selectiveSenderState (note g k) r s) =
      some (y, t) → budget + nackSpend r (nackOf r hdr).targetOrd (selectiveSenderState (note g k) r s) y < mostEvents := few
  clear count
  generalize note g k = g at h run few ⊢
  obtain ⟨before, -, run⟩ := ran run
  obtain ⟨b, asked, run⟩ := ran run
  obtain ⟨⟨s₀, frozen⟩, choice, run⟩ := ran run
  obtain ⟨rfl, rfl⟩ := halt_spec h.stands.recovered (by rw [asked, bind_ok]; exact choice)
  simp only [uncurry_apply_pair] at run
  obtain ⟨⟨o, c'⟩, first, run⟩ := ran run
  simp only [uncurry_apply_pair] at run
  obtain ⟨x', counting, run⟩ := ran run
  obtain ⟨rfl, rfl⟩ := idle_controller h first counting
  -- the packet that the NACK names
  obtain ⟨⟨res, r₁, s₁⟩, acked, run⟩ := ran run
  simp only [uncurry_apply_pair] at run
  cases res with
  | Err e => simp at run
  | Ok u =>
  cases u with
  | none => simp at run
  | some u =>
  dsimp only at run
  obtain ⟨⟨k₁, back⟩, told, run⟩ := ran run
  simp only [uncurry_apply_pair] at run
  obtain ⟨state, inv, cursor, same, una, gone, named, queued⟩ :=
    SelectiveProof.nack_applied minAckSizeBytes h.stands.recovered h.cursor acked
  have pacer₁ : r₁.pacer = r.pacer := by obtain ⟨⟨_, _, eq⟩, -⟩ := same; rw [eq]
  have off₁ : enabled r₁ = false := by
    have := h.off
    obtain ⟨⟨_, _, eq⟩, -⟩ := same; rw [eq]; exact this
  -- DCQCN has no part in any of the next steps
  obtain ⟨⟨dc, s₂, x₂, froze⟩, step, run⟩ := ran run
  have step : dc = r₁.controller ∧ s₂ = s₁ ∧ x₂ = DcqcnProof.zeroAdvance ∧ froze = false := by
    cases over : u.exhausted_now <;>
      simp only [over, uses_dcqcn, off₁, Bool.false_eq_true, ite_true, ite_false, bind_ok, uncurry_apply_pair] at step <;>
      cases CardProof.same step <;> exact ⟨rfl, rfl, rfl, rfl⟩
  obtain ⟨rfl, rfl, rfl, rfl⟩ := step
  simp only [uncurry_apply_pair] at run
  obtain ⟨⟨s₄, fed⟩, step, run⟩ := ran run
  obtain ⟨rfl, fed'⟩ := SelectiveProof.echo_apart (q := r₁) (SelectiveProof.is_complete_refines (ackSize := 0) inv) step
  obtain rfl : fed = false := by rw [fed', off₁, Bool.and_false]
  simp only [uncurry_apply_pair, Bool.false_eq_true, ite_false, bind_ok, idle_rate, ite_self] at run
  -- the next turn
  obtain ⟨⟨res, g₂, r₇, k₂⟩, decided, run⟩ := ran run
  simp only [uncurry_apply_pair] at run
  pass run as found
  have shape : g' = g₂ ∧ r' = r₇ ∧ s' = s₄ ∧ control = back k₂ ∧
      out.timers = ⟨u.superseded_deadline_ns, u.armed_deadline_ns, found⟩ ∧ out.completed_stage = none ∧ out.dcqcn = none := by
    cases before with
    | none => cases CardProof.same run; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    | some v =>
      obtain ⟨_, -, run⟩ := ran run
      obtain ⟨_, -, run⟩ := ran run
      cases CardProof.same run; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  obtain ⟨rfl, rfl, rfl, isBack, timers, stage, quiet'⟩ := shape
  -- the controller of NSCC
  have few' : budget + nackSpend r (nackOf r hdr).targetOrd (selectiveSenderState g r s₀) (selectiveSenderState g r₁ s') < mostEvents := by
    obtain ⟨⟨t, w⟩, exact_, clock⟩ := Option.map_eq_some_iff.mp state
    have same_ : (selectiveSenderState g r₁ s').pendingRepairs = t.pendingRepairs := by
      have := congrArg (·.1.pendingRepairs) clock
      exact this.symm
    unfold nackSpend
    rw [same_]
    exact few _ _ exact_
  have new : ∃ n', k₁ = some n' ∧ (∀ x, back (some x) = some x) ∧ n'.config = n.config ∧
      Stands g r₁ s' n' bytes (budget + nackSpend r (nackOf r hdr).targetOrd (selectiveSenderState g r s₀) (selectiveSenderState g r₁ s'))
        ⟨selectiveSenderState g r₁ s', NsccSpec.controlNack (conf r s₀) (configOf n.config) parent.key.time_ns.val reason
          hdr.retransmission (nackOf r hdr).targetOrd (applied g r s₀ r₁ s') q, q.records⟩ := by
    unfold nackSpend at few' ⊢
    by_cases now_ : u.scheduled_repair = true
    · have waits := queued.mp now_
      rw [ite_eq_left waits] at few' ⊢
      obtain ⟨n', call, stands⟩ := nack_refines h.stands minAckSizeBytes parent.key.time_ns u.target_ord hdr.echoed_sent_time_ns
        reason hdr.retransmission (nackOf r hdr) named inv same state waits meant early few'
      simp only [scalar.selective.nacked, now_, ite_true, pacer₁, call, bind_ok] at told
      cases CardProof.same told
      exact ⟨n', rfl, fun _ => rfl, nack_config call, stands⟩
    · have waits := fun x => now_ (queued.mpr x)
      rw [ite_eq_right waits, Nat.add_zero]
      simp only [scalar.selective.nacked, now_, ite_false] at told
      cases CardProof.same told
      have idle := nack_idle h.stands minAckSizeBytes parent.key.time_ns.val reason hdr.retransmission (nackOf r hdr) state waits
      refine ⟨n, rfl, fun _ => rfl, rfl, ?_⟩
      obtain ⟨una', high, acks, -⟩ := clocked_nack state
      have una' : s'.una_ord.val = s₀.una_ord.val := una'
      have high : s'.high_ord.val = s₀.high_ord.val := high
      have acks : sliceSet s'.acked s'.una_ord.val s'.high_ord.val = sliceSet s₀.acked s₀.una_ord.val s₀.high_ord.val := acks
      have words : s'.acked.length = s₀.acked.length := by
        rw [inv.facts.ackedWords, h.stands.recovered.facts.ackedWords]
        obtain ⟨_, _, _, _, _, _, _, _, _, e⟩ := same.selective
        rw [e]
      refine ⟨inv, h.stands.good, by rw [pacer₁]; exact h.stands.mtu, rfl, ?_, h.stands.room, words ▸ h.stands.rings, ?_⟩
      · exact idle.trans h.stands.control
      · intro x
        have old := h.stands.known x
        rw [h.stands.recovery] at old
        show Option.map _ (q.record x) = if s'.una_ord.val ≤ x ∧ x < s'.high_ord.val ∧
          mem x (sliceSet s'.acked s'.una_ord.val s'.high_ord.val) = false then _ else _
        rw [acks, una', high]
        exact old
  obtain ⟨n', rfl, back', config, after⟩ := new
  obtain ⟨rfl, holds, tick, moved⟩ := reacted_spec h after few' config cursor same (by rw [una]) decided
  refine ⟨n', _, isBack.trans (back' n'), config, holds, ?_, by rw [timers]; exact tick, moved, quiet', stage⟩
  unfold NsccSpec.nack
  rw [h.stands.recovery, timers]
  obtain ⟨⟨t, w⟩, exact_, clock⟩ := Option.map_eq_some_iff.mp state
  have exact' : SelectiveSpec.applyNack (conf r s₀) parent.key.time_ns.val (nackOf r hdr) (selectiveSenderState g r s₀) = some (t, w) :=
    exact_
  rw [exact']
  obtain ⟨here, there⟩ := (Prod.mk.injEq ..).mp clock
  rw [← here]
  simp only [Option.map_some]
  have there' : (SelectiveProof.onClock (t, w)).2 = _ := there
  rw [show u.superseded_deadline_ns.map (·.val) = (SelectiveProof.onClock (t, w)).2.cancelledDeadlineNs by rw [there'],
    show u.armed_deadline_ns.map (·.val) = (SelectiveProof.onClock (t, w)).2.armedDeadlineNs by rw [there']]
  rfl

end NsccProof
