import Proof.Selective.Ack

/-!
# A NACK at a sender with selective recovery

`selective::feedback_nack` is `onNack` of the specification, together with `control` for the rate. A NACK names one packet. The
sender schedules at most that packet for repair and keeps its current retry count.
-/

namespace SelectiveProof

open Aeneas Aeneas.Std Result Protocols RustTime RustTime.event RustTime.image RustTime.roce RustTime.dcqcn SelectiveSpec
open RustTime.roce_selective hiding need
open RoceProof (senderConfig rate enabled note note_spec prior_refines action_refines Combined)
open CardProof (ran)
open DcqcnProof (counts)

variable {g g' : FlowGeneratorState} {r r' : RoceGenerator} {s s' : RoceSelectiveSenderState}

/-- **What a NACK does.** `k` counts the timers of the controller. -/
structure Nacks (node : NodeId) (parent : Event) (flow : FlowId) (hdr : RoceSelectiveNackHeader) (priority : U8) (full : Bool)
    (stop : U64) (g : FlowGeneratorState) (r : RoceGenerator) (s : RoceSelectiveSenderState)
    (out : scalar.selective.SelectiveFeedbackResult) (g' : FlowGeneratorState) (r' : RoceGenerator) (s' : RoceSelectiveSenderState)
    (k : DcqcnAdvance) : Prop where
  step : (onNack (conf r s) (rate r') parent.key.time_ns.val stop.val (nackOf r hdr)
    (selectiveSenderState g r s)).map onClock =
    some (selectiveSenderState g' r' s', ⟨out.timers.superseded_ns.map (·.val), out.timers.timer_ns.map (·.val)⟩)
  reacts : Reacts g r s hdr.ce_echo parent.key.time_ns out.timers.tick_ns g' r' s' k
  line : out.dcqcn = controlRow parent.key node flow full (cuts r s s' hdr.ce_echo) (finishes r s s') parent.key.time_ns
    r.controller r'.controller k
  row : Rowed full out.record fun x => Shows x parent.key node flow .Nack priority g r s g' r' s' none (some hdr.acknowledgment)
    (some hdr.ce_echo) none none
  stage : out.completed_stage = none

/-- A pair without NSCC has no controller to tell. -/
theorem nacked_none (total : U64) (u : SelectiveNackUpdate) (hdr : RoceSelectiveNackHeader) (now : U64) :
    scalar.selective.nacked none total u hdr now = ok (none, fun _ => none) := rfl

/-- **`selective::feedback_nack` is `onNack`**, with `control` for the rate, and the sender stands. The generator first counts one more
reply (`note`). The pair has no NSCC. -/
theorem nack_spec {node : NodeId} {parent : Event} {packet : PacketDescriptor} {hdr : RoceSelectiveNackHeader} {priority : U8}
    {stop : U64} {full : Bool} {out : scalar.selective.SelectiveFeedbackResult}
    {control : Option nscc.NsccSender} (stands : Stands g r s)
    (run : scalar.selective.feedback_nack g r s none node parent packet hdr priority stop full =
      ok (.Ok out, g', r', s', control)) :
    control = none ∧ ∃ n, n.val = g.feedback.arrivals.val + 1 ∧ Stands g' r' s' ∧
      ∃ k, Nacks node parent packet.flow hdr priority full stop (note g n) r s out g' r' s' k := by
  unfold scalar.selective.feedback_nack at run
  obtain ⟨⟨res, g₁⟩, counted, run⟩ := ran run
  simp only [uncurry_apply_pair] at run
  pass run as none_
  obtain ⟨n, rfl, count⟩ := note_spec counted
  suffices control = none ∧ Stands g' r' s' ∧
      ∃ k, Nacks node parent packet.flow hdr priority full stop (note g n) r s out g' r' s' k from
    ⟨this.1, n, count, this.2⟩
  clear counted count
  have stands := stands.noted n
  generalize note g n = g at stands run
  obtain ⟨before, seen, run⟩ := ran run
  have seen := seen_spec stands seen
  obtain ⟨b, asked, run⟩ := ran run
  obtain ⟨⟨s₀, frozen⟩, choice, run⟩ := ran run
  obtain ⟨rfl, rfl⟩ := halt_spec stands.inv (by rw [asked, bind_ok]; exact choice)
  simp only [uncurry_apply_pair] at run
  -- the controller up to the present
  obtain ⟨⟨o, c'⟩, first, run⟩ := ran run
  simp only [uncurry_apply_pair] at run
  obtain ⟨x', counting, run⟩ := ran run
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
  rw [nacked_none] at run
  simp only [bind_ok, uncurry_apply_pair] at run
  -- the end of the sender, or a cut of the rate, or neither
  have prior := prior_refines (ended r s₀) r parent.key.time_ns stands.ready
  obtain ⟨a₀, c₀, prior₀⟩ := prior
  obtain ⟨rfl, rfl⟩ := prior_same prior₀ first counting
  have inv₀ : SenderInv g { r with controller := c' } s₀ :=
    facts_iff.mpr {stands.inv.facts with rate := by rw [prior₀.config]; exact stands.inv.facts.rate}
  obtain ⟨state, inv, cursor, same, una, gone, -⟩ := nack_applied minAckSizeBytes inv₀ stands.cursor acked
  obtain ⟨x, c, d, k, acted⟩ := action_refines r (ended r s₀) (finishes r s₀ s₁) (cuts r s₀ s₁ hdr.ce_echo) parent.key.time_ns
    stands.ready finishes_live cuts_live
  obtain ⟨rfl, rfl⟩ := prior_same acted.prior first counting
  obtain ⟨e, y, ends, feeds⟩ := action_calls acted.action finishes_apart
  have ctrl₁ : r₁.controller = c' := by obtain ⟨⟨_, _, eq⟩, -⟩ := same; rw [eq]
  have pacer₁ : r₁.pacer = r.pacer := by obtain ⟨⟨_, _, eq⟩, -⟩ := same; rw [eq]
  have mode₁ : enabled r₁ = enabled r := by obtain ⟨⟨_, _, eq⟩, -⟩ := same; rw [eq]; rfl
  have crossing : (u.exhausted_now && enabled r) = finishes r s₀ s₁ := by rw [gone]; rfl
  obtain ⟨⟨dc, s₂, x₂, froze⟩, step, run⟩ := ran run
  have step : e = dc ∧ s₂ = s₁ ∧ x₂ = y ∧ froze = finishes r s₀ s₁ := by
    rw [← crossing] at ends ⊢
    cases over : u.exhausted_now <;> simp only [over, Bool.false_eq_true, ite_true, ite_false, Bool.false_and, Bool.true_and] at ends step ⊢
    · cases CardProof.same step
      exact ⟨by rw [ends.1, ← ctrl₁], rfl, ends.2.symm, rfl⟩
    · rw [uses_dcqcn, mode₁] at step
      simp only [bind_ok] at step
      cases on : enabled r <;> simp only [on, Bool.false_eq_true, ite_true, ite_false, bind_ok, uncurry_apply_pair] at ends step
      · cases CardProof.same step
        exact ⟨by rw [ends.1, ← ctrl₁], rfl, ends.2.symm, rfl⟩
      · obtain ⟨b, call, one, two, three, -⟩ := ends
        simp only [ctrl₁, call, bind_ok, uncurry_apply_pair, one, two, three] at step
        cases CardProof.same step
        exact ⟨rfl, rfl, rfl, rfl⟩
  obtain ⟨rfl, rfl, rfl, rfl⟩ := step
  simp only [uncurry_apply_pair] at run
  obtain ⟨⟨s₄, fed⟩, step, run⟩ := ran run
  have step : s₄ = s₂ ∧ fed = cuts r s₀ s₂ hdr.ce_echo := by
    have complete : is_complete { r₁ with controller := e } s₂ =
        ok (decide (totalPackets r.pacer.mtu_bytes.val r.pacer.total_bytes.val ≤ s₂.una_ord.val)) := by
      rw [← pacer₁]
      exact (rfl : _ = is_complete r₁ s₂).trans (complete_spec inv)
    have open' : ended r s₂ = false → ended r s₀ = false := by
      rw [ended_off, ended_off, una]
      exact fun h => ⟨h.1, Bool.eq_false_iff.mpr fun yes => by have := same.sticks yes; rw [h.2] at this; cases this⟩
    obtain ⟨b, both⟩ := echo_apart complete step
    refine ⟨b, both.trans ?_⟩
    rw [show enabled { r₁ with controller := e } = enabled r from mode₁]
    unfold cuts
    cases live : ended r s₂
    · rw [open' live]
      obtain ⟨more, up'⟩ := ended_off.mp live
      simp [Nat.not_le.mpr more, up', Bool.and_comm]
    · rcases (ended_iff r s₂).mp live with all | gone
      · simp [all]
      · simp [gone]
  obtain ⟨rfl, rfl⟩ := step
  simp only [uncurry_apply_pair] at run
  obtain ⟨⟨dc', x₅⟩, step, run⟩ := ran run
  have step : d = dc' ∧ x₅ = k := by
    cases on : cuts r s₀ s₄ hdr.ce_echo <;> simp only [on, Bool.false_eq_true, ite_true, ite_false] at feeds step
    · cases CardProof.same step
      exact ⟨feeds.1, feeds.2.symm⟩
    · obtain ⟨b, call, one, two, three, -⟩ := feeds
      simp only [call, bind_ok, uncurry_apply_pair, one, two, three] at step
      cases CardProof.same step
      exact ⟨rfl, rfl⟩
  obtain ⟨rfl, rfl⟩ := step
  simp only [uncurry_apply_pair] at run
  -- the row of the controller
  obtain ⟨⟨packet', line⟩, step, run⟩ := ran run
  have step : packet' = packet ∧ line = controlRow parent.key node packet.flow full
      (cuts r s₀ s₄ hdr.ce_echo) (finishes r s₀ s₄) parent.key.time_ns r.controller d x₅ := by
    unfold controlRow
    simp only [scalar.dcqcn_record, bind_ok, DcqcnProof.applied_rate_change_refines] at step
    cases full
    · cases CardProof.same step
      simp
    · cases cut : cuts r s₀ s₄ hdr.ce_echo <;> cases done : finishes r s₀ s₄ <;>
        by_cases some_ : 0 < (counts x₅).increaseFires + (counts x₅).decreaseCuts <;>
        simp only [cut, done, some_, ite_true, Bool.false_eq_true, ite_false, bind_ok, decide_true, decide_false] at step <;>
        cases CardProof.same step <;> simp [some_]
  obtain ⟨rfl, rfl⟩ := step
  simp only [uncurry_apply_pair] at run
  -- the next turn
  obtain ⟨⟨res, g₂, r₇, k₂⟩, decided, run⟩ := ran run
  simp only [uncurry_apply_pair] at run
  pass run as found
  obtain ⟨-, stands', here, after, reacts⟩ := reacted_spec stands inv cursor same (by rw [una]) acted decided
  -- the row of the sender
  have result : control = none ∧ out.timers = ⟨u.superseded_deadline_ns, u.armed_deadline_ns, found⟩ ∧ out.completed_stage = none ∧
      out.dcqcn = controlRow parent.key node packet'.flow full (cuts r s₀ s₄ hdr.ce_echo) (finishes r s₀ s₄) parent.key.time_ns
        r.controller d x₅ ∧ g' = g₂ ∧ r' = r₇ ∧ s' = s₄ ∧
      Rowed full out.record fun x => Shows x parent.key node packet'.flow .Nack priority g r s₀ g₂ r₇ s₄ none (some hdr.acknowledgment)
        (some hdr.ce_echo) none none := by
    cases full <;> simp only [Bool.false_eq_true, ite_true, ite_false] at seen
    · subst seen
      cases CardProof.same run
      exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    · obtain ⟨v, rfl, view⟩ := seen
      obtain ⟨w, made, run⟩ := ran run
      obtain ⟨m, wrote, run⟩ := ran run
      cases CardProof.same run
      refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_⟩
      obtain ⟨x, rfl, shows⟩ := written_spec (row := m) stands' view (by rw [made, bind_ok]; exact wrote)
      exact ⟨x, rfl, shows⟩
  obtain ⟨away, timers, stage, line, rfl, rfl, rfl, row⟩ := result
  refine ⟨away, stands', x₅, ⟨?_, by rw [timers]; exact reacts, by rw [here]; exact line, row, stage⟩⟩
  have same : conf r s₀ = conf { r with controller := c' } s₀ := by
    simp [conf, selectiveConfig, senderConfig, prior₀.config]
  have state := (congrArg (fun q =>
    (applyNack q parent.key.time_ns.val (nackOf r hdr) (selectiveSenderState g r s₀)).map onClock) same).trans state
  rw [clock_nack, state, Option.map_some, after, timers]
  rfl

end SelectiveProof
