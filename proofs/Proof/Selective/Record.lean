import LeanGuard.Days.RoceSelectiveEventLog
import Proof.Selective.Stands

/-!
# The rows of a sender with selective recovery in a full trace

With a full trace, each step of such a sender writes one row. It shows the sender before and after the step.
-/

namespace SelectiveProof

open Aeneas Aeneas.Std Result Protocols RustTime RustTime.event RustTime.image RustTime.roce SelectiveSpec
open RustTime.roce_selective hiding need
open RoceProof (senderConfig rate)
open CardProof (ran statusOf pacerOf)
open LeanGuard.Days.RoceSelectiveEventLog (SenderView viewOfSender)

/-- What the pacer of a row of the trace says. -/
def pacerView (v : RoceSelectiveSenderView) : LeanGuard.Days.Turn.Pacer :=
  match v.pacer with
  | .Armed => .armed ((v.next_tick_ns.map (·.val)).getD 0)
  | .Stopped => .stopped ((v.next_tick_ns.map (·.val)).getD 0)
  | .Waiting => .waiting
  | .Parked => .resting

/-- A sender in a row of the trace, as the checker reads it. -/
def viewed (v : RoceSelectiveSenderView) : SenderView where
  unaOrd := v.una_ord.val
  sndUna := v.snd_una.val
  highOrd := v.high_ord.val
  bytesEmitted := v.bytes_emitted.val
  packetsEmitted := v.packets_emitted.val
  ackedCount := v.acked_count.val
  pendingRepairCount := v.pending_repair_count.val
  timerGeneration := v.timer_generation.val
  activeTimerGeneration := v.active_timer_generation.val
  rtoDeadlineNs := v.rto_deadline_ns.map (·.val)
  retryCount := v.retry_count.val
  exhausted := v.exhausted
  lastFrameNs := v.last_frame_ns.val
  pacer := pacerView v
  status := statusOf v.status

variable {g g' : FlowGeneratorState} {r r' : RoceGenerator} {s s' : RoceSelectiveSenderState}

/-- **A row shows the sender as the checker expects it.** -/
theorem sender_view_refines (h : Stands g r s) :
    ∃ v, RoceSelectiveSenderView.of g r s = ok v ∧
      viewed v = viewOfSender (conf r s) (rate r) (selectiveSenderState g r s) ∧
      ((v.pacer = .Armed ∨ v.pacer = .Stopped) ↔ v.next_tick_ns.isSome) := by
  obtain ⟨n, count, all⟩ := bitmap_popcount_refines s.acked h.inv.acked_ring_full
  have f := h.inv.facts
  have status := h.status
  have deadline : ∀ b : Bool, core.bool.Bool.then_some b r.rto_deadline_ns =
      ok (if b then some r.rto_deadline_ns else none) := fun b => by cases b <;> rfl
  -- A sender that has given up does not wait at the card.
  have given : s.exhausted = true → r.pacer_armed = false → g.next_emission.status ≠ .Scheduled := by
    intro up off on
    have shown := h.status
    unfold SelectiveSpec.status at shown
    rw [(need_exhausted h.inv).mpr up] at shown
    simp [selectiveSenderState, pacerOf, up, off, on, statusOf, LeanGuard.Days.Turn.Pacer.status] at shown
  have active : (s.active_timer_generation != 0#u64) = decide (s.active_timer_generation.val ≠ 0) := by
    rw [Bool.eq_iff_iff]
    simp [UScalar.eq_equiv]
  have bytes : g.bytes_emitted.val = frontierBytes r.pacer.mtu_bytes.val r.pacer.total_bytes.val s.high_ord.val :=
    f.bytes.trans f.next
  have acks : n.val = (selectiveSenderState g r s).acked.length := all
  have repairs : s.pending_repair_count.val = (selectiveSenderState g r s).pendingRepairs.length := f.count
  have timer : s.active_timer_generation.val =
      (match (selectiveSenderState g r s).activeTimer with | some t => t.generation | none => 0) := by
    simp only [selectiveSenderState]
    split_ifs with on
    · rfl
    · exact not_not.mp on
  have due : (if decide (s.active_timer_generation.val ≠ 0) = true then some r.rto_deadline_ns else none).map (·.val) =
      (selectiveSenderState g r s).activeTimer.map (·.deadlineNs) := by
    simp only [selectiveSenderState, decide_eq_true_eq]
    split_ifs <;> rfl
  unfold RoceSelectiveSenderView.of RocePacerState.of
  simp only [deadline, count, bind_ok, active]
  cases armed : r.pacer_armed <;> cases shown : g.next_emission.status <;> cases ended : s.exhausted <;>
    first | exact absurd shown (given ended armed) | skip
  all_goals
    simp only [Bool.false_eq_true, ite_true, ite_false, bind_ok, uncurry_apply_pair] <;>
    refine ⟨_, rfl, ?_, by simp⟩ <;>
    simp only [viewed, viewOfSender, SenderView.mk.injEq] <;>
    exact ⟨rfl, f.una, rfl, bytes, f.packets, acks, repairs, rfl, timer, due, rfl, ended.symm, rfl,
      by simp [pacerView, selectiveSenderState, pacerOf, armed, shown, ended], status⟩

/-- **What a row says.** `before` and `after` are the views that the checker computes from the sender of the specification. -/
structure Shows (x : RoceSelectiveSenderRecord) (key : EventKey) (node : NodeId) (flow : FlowId) (kind : RoceSelectiveSenderKind)
    (priority : U8) (g : FlowGeneratorState) (r : RoceGenerator) (s : RoceSelectiveSenderState) (g' : FlowGeneratorState)
    (r' : RoceGenerator) (s' : RoceSelectiveSenderState) (ack : Option RoceSelectiveAckHeader) (nack : Option U64)
    (echo : Option Bool) (emitted : Option RoceEmission) (end_ : Option U64) : Prop where
  key : x.key = key
  node : x.node = node
  flow : x.flow = flow
  kind : x.kind = kind
  priority : x.data_class = priority
  config : (⟨⟨x.mtu_bytes.val, x.total_bytes.val, x.rto_ns.val, x.window_bytes.val, x.variable_window, x.maximum_rate_bps.val,
    x.initial_rate_bps.val, match x.congestion_control with | .Dcqcn => .dcqcn | .None | .Nscc => .none⟩, minAckSizeBytes,
    x.reorder_packets.val, x.retry_limit.val⟩ : Config) = conf r' s'
  rate : x.rate_bps.val = rate r'
  ack : x.input_ack = ack
  nack : x.input_nack_psn = nack
  echo : x.input_ce_echo = echo
  emitted : x.emitted = emitted
  leaves : x.end_ns = end_
  before : viewed x.before = viewOfSender (conf r s) (RoceProof.rate r) (selectiveSenderState g r s) ∧
    ((x.before.pacer = .Armed ∨ x.before.pacer = .Stopped) ↔ x.before.next_tick_ns.isSome)
  after : viewed x.after = viewOfSender (conf r' s') (RoceProof.rate r') (selectiveSenderState g' r' s') ∧
    ((x.after.pacer = .Armed ∨ x.after.pacer = .Stopped) ↔ x.after.next_tick_ns.isSome)

/-- One row with a full trace, and none without. -/
def Rowed (full : Bool) (row : Option mechanism_trace.MechanismTransitionRecord) (shown : RoceSelectiveSenderRecord → Prop) : Prop :=
  if full then ∃ x, row = some (.RoceSelective (.Sender x)) ∧ shown x else row = none

/-- `selective::snapshot` before a step. -/
theorem seen_spec {full : Bool} {before : Option RoceSelectiveSenderView} (h : Stands g r s)
    (seen : scalar.selective.snapshot full g r s = ok before) :
    if full then ∃ v, before = some v ∧ viewed v = viewOfSender (conf r s) (rate r) (selectiveSenderState g r s) ∧
      ((v.pacer = .Armed ∨ v.pacer = .Stopped) ↔ v.next_tick_ns.isSome) else before = none := by
  unfold scalar.selective.snapshot at seen
  obtain ⟨v, read, view, tick⟩ := sender_view_refines h
  cases full
  · exact (CardProof.same seen).symm
  · simp only [ite_true, read, bind_ok] at seen
    exact ⟨v, (CardProof.same seen).symm, view, tick⟩

/-- `selective::sender_record` after a step, with `RoceSelectiveSenderView::of` before it. -/
theorem written_spec {key : EventKey} {node : NodeId} {flow : FlowId} {kind : RoceSelectiveSenderKind} {priority : U8}
    {ack : Option RoceSelectiveAckHeader} {nack : Option U64} {echo : Option Bool} {emitted : Option RoceEmission} {end_ : Option U64}
    {v : RoceSelectiveSenderView} {row : mechanism_trace.MechanismTransitionRecord} (stands : Stands g' r' s')
    (before : viewed v = viewOfSender (conf r s) (rate r) (selectiveSenderState g r s) ∧
      ((v.pacer = .Armed ∨ v.pacer = .Stopped) ↔ v.next_tick_ns.isSome))
    (run : (do
      let v' ← RoceSelectiveSenderView.of g' r' s'
      scalar.selective.sender_record key node flow kind priority r' s' end_ ack nack echo emitted v v') = ok row) :
    ∃ x, row = .RoceSelective (.Sender x) ∧ Shows x key node flow kind priority g r s g' r' s' ack nack echo emitted end_ := by
  obtain ⟨v', read, view, tick⟩ := sender_view_refines stands
  rw [read, bind_ok] at run
  cases CardProof.same run
  exact ⟨_, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, before, view, tick⟩

end SelectiveProof
