import Proof.Roce.Feedback
import Proof.Selective.Control

/-!
# An ACK at a sender with selective recovery

`selective::feedback_ack` is `onAck` of the specification, together with `control` for the rate.
-/

namespace SelectiveProof

open Aeneas Aeneas.Std Result Protocols RustTime RustTime.event RustTime.image RustTime.roce RustTime.dcqcn SelectiveSpec
open RustTime.roce_selective hiding need
open RoceProof (senderConfig rate enabled note note_spec prior_refines action_refines Combined)
open CardProof (ran)
open DcqcnProof (counts)

variable {g g' : FlowGeneratorState} {r r' : RoceGenerator} {s s' : RoceSelectiveSenderState}

theorem Stands.noted (h : Stands g r s) (n : U64) : Stands (note g n) r s :=
  ⟨h.kind, facts_iff.mpr {h.inv.facts with}, h.cursor, h.ready, h.kept, h.outstanding, h.unacknowledged⟩

theorem uses_dcqcn (a : RoceGenerator) :
    RoceCongestionControl.Insts.CoreCmpPartialEqRoceCongestionControl.eq a.congestion_control .Dcqcn = ok (enabled a) := by
  cases kind : a.congestion_control <;> simp [enabled, senderConfig, kind,
    RoceCongestionControl.Insts.CoreCmpPartialEqRoceCongestionControl.eq, RoceCongestionControl.read_discriminant]

/-- The test of an echo: it reaches the controller only if the sender is not at its end. -/
theorem echo_call {q r₄ : RoceGenerator} {z s₄ : RoceSelectiveSenderState} {echo done fed : Bool}
    (complete : is_complete q z = ok done)
    (run : (if echo then do
        let b1 ← is_complete q z
        if b1 then ok (q, z, false) else do
          let (rg, b2) ← if z.exhausted then ok (q, false) else do
            let cc ← RoceCongestionControl.Insts.CoreCmpPartialEqRoceCongestionControl.eq q.congestion_control .Dcqcn
            ok (q, cc)
          ok (rg, z, b2)
      else ok (q, z, false)) = ok (r₄, s₄, fed)) :
    r₄ = q ∧ s₄ = z ∧ fed = (echo && !done && !z.exhausted && enabled q) := by
  simp only [complete, uses_dcqcn, bind_ok] at run
  cases echo <;> cases done <;> cases up : z.exhausted <;>
    simp only [up, Bool.false_eq_true, ite_true, ite_false, bind_ok, uncurry_apply_pair] at run <;>
    cases CardProof.same run <;> simp

/-- The same test in the answer to a NACK, which carries the controller apart from its sender. -/
theorem echo_apart {q : RoceGenerator} {z s₄ : RoceSelectiveSenderState} {echo done fed : Bool}
    (complete : is_complete q z = ok done)
    (run : (if echo then do
        let b1 ← is_complete q z
        if b1 then ok (z, false) else do
          let b2 ← if z.exhausted then ok false else
            RoceCongestionControl.Insts.CoreCmpPartialEqRoceCongestionControl.eq q.congestion_control .Dcqcn
          ok (z, b2)
      else ok (z, false)) = ok (s₄, fed)) :
    s₄ = z ∧ fed = (echo && !done && !z.exhausted && enabled q) := by
  simp only [complete, uses_dcqcn, bind_ok] at run
  cases echo <;> cases done <;> cases up : z.exhausted <;>
    simp only [up, Bool.false_eq_true, ite_true, ite_false, bind_ok] at run <;>
    cases CardProof.same run <;> simp

/-- The first test of a reply: whether the sender is at its end. -/
theorem halt_spec {frozen : Bool} (h : SenderInv g r s)
    (run : (do
      let b ← is_complete r s
      if b then ok (s, true) else ok (s, s.exhausted)) = ok (s', frozen)) : s' = s ∧ frozen = ended r s := by
  rw [complete_spec h, bind_ok] at run
  unfold ended
  split at run <;> cases CardProof.same run <;> rename_i done
  · exact ⟨rfl, by rw [done]; rfl⟩
  · exact ⟨rfl, by rw [Bool.eq_false_iff.mpr done]; rfl⟩

/-- All bytes are acknowledged just if all packets are. -/
theorem complete_bytes (h : SenderInv g r s) : r.pacer.total_bytes.val ≤ r.snd_una.val ↔
    totalPackets r.pacer.mtu_bytes.val r.pacer.total_bytes.val ≤ s.una_ord.val := by
  have f := h.facts
  have una := f.una
  unfold frontierBytes at una
  constructor
  · intro done
    by_contra more
    have := packet_start (total := r.pacer.total_bytes.val) f.mtu (Nat.lt_of_not_le more)
    omega
  · intro done
    have full : r.pacer.total_bytes.val ≤ totalPackets r.pacer.mtu_bytes.val r.pacer.total_bytes.val * r.pacer.mtu_bytes.val := by
      unfold totalPackets
      have := Nat.lt_div_mul_add (a := r.pacer.total_bytes.val + r.pacer.mtu_bytes.val - 1) f.mtu
      omega
    have := full.trans (Nat.mul_le_mul_right _ done)
    omega

/-- **What an ACK does.** `k` counts the timers of the controller, and `bytes` is the size of the packet that the ACK answers. A
stage of a collective ends with the ACK that acknowledges its last packet. -/
structure Acks (node : NodeId) (parent : Event) (flow : FlowId) (hdr : RoceSelectiveAckHeader) (priority : U8) (stage full : Bool)
    (stop : U64) (g : FlowGeneratorState) (r : RoceGenerator) (s : RoceSelectiveSenderState)
    (out : scalar.selective.SelectiveFeedbackResult) (g' : FlowGeneratorState) (r' : RoceGenerator) (s' : RoceSelectiveSenderState)
    (k : DcqcnAdvance) : Prop where
  /-- The packet that the ACK answers is one of the flow. -/
  offset : 0 ≤ ((ackOf r hdr).cackOrd : Int) + hdr.trigger_offset.val
  step : onAck (conf r s) (rate r') parent.key.time_ns.val stop.val (ackOf r hdr) (selectiveSenderState g r s) =
    some (selectiveSenderState g' r' s', ⟨out.timers.superseded_ns.map (·.val), out.timers.timer_ns.map (·.val)⟩)
  reacts : Reacts g r s hdr.ce_echo parent.key.time_ns out.timers.tick_ns g' r' s' k
  line : out.dcqcn = controlRow parent.key node flow full (cuts r s s' hdr.ce_echo) (finishes r s s') parent.key.time_ns
    r.controller r'.controller k
  row : Rowed full out.record fun x => Shows x parent.key node flow .Ack priority g r s g' r' s' (some hdr) none (some hdr.ce_echo)
    none none
  stage : ∃ bytes : U64, bytes.val = sizeOfOrd r.pacer.mtu_bytes.val r.pacer.total_bytes.val (ackOf r hdr).triggerOrd ∧
    out.completed_stage = if stage = true ∧ r.snd_una.val < r.pacer.total_bytes.val ∧ r.pacer.total_bytes.val ≤ r'.snd_una.val
      then some (r'.snd_una, s'.first_send_time_ns.getD 0#u64, bytes) else none

/-- **`selective::feedback_ack` is `onAck`**, with `control` for the rate, and the sender stands. The generator first counts one more
reply (`note`). The pair has no NSCC. -/
theorem ack_spec {node : NodeId} {parent : Event} {packet : PacketDescriptor} {hdr : RoceSelectiveAckHeader} {priority : U8}
    {stop : U64} {stage full : Bool} {out : scalar.selective.SelectiveFeedbackResult}
    {control : Option nscc.NsccSender} (stands : Stands g r s) (kind : packet.kind = .RoceSelectiveAck hdr)
    (run : scalar.selective.feedback_ack g r s none node parent packet priority stop stage full =
      ok (.Ok out, g', r', s', control)) :
    control = none ∧ ∃ n, n.val = g.feedback.arrivals.val + 1 ∧ Stands g' r' s' ∧
      ∃ k, Acks node parent packet.flow hdr priority stage full stop (note g n) r s out g' r' s' k := by
  unfold scalar.selective.feedback_ack at run
  obtain ⟨⟨res, g₁⟩, counted, run⟩ := ran run
  simp only [uncurry_apply_pair] at run
  pass run as none_
  obtain ⟨n, rfl, count⟩ := note_spec counted
  suffices control = none ∧ Stands g' r' s' ∧
      ∃ k, Acks node parent packet.flow hdr priority stage full stop (note g n) r s out g' r' s' k from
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
  -- the acknowledgment
  simp only [kind] at run
  obtain ⟨⟨res, r₁, s₁⟩, acked, run⟩ := ran run
  simp only [uncurry_apply_pair] at run
  cases res with
  | Err e => simp at run
  | Ok u =>
  cases u with
  | none => simp at run
  | some u =>
  dsimp only at run
  -- the end of the sender, or a cut of the rate, or neither
  have prior := prior_refines (ended r s₀) r parent.key.time_ns stands.ready
  obtain ⟨a₀, c₀, prior₀⟩ := prior
  obtain ⟨rfl, rfl⟩ := prior_same prior₀ first counting
  have inv₀ : SenderInv g { r with controller := c' } s₀ :=
    facts_iff.mpr {stands.inv.facts with rate := by rw [prior₀.config]; exact stands.inv.facts.rate}
  obtain ⟨state, inv, cursor, same, ⟨old, trig, near, far⟩, up, rise⟩ := ack_applied minAckSizeBytes inv₀ stands.cursor acked
  obtain ⟨x, c, d, k, acted⟩ := action_refines r (ended r s₀) (finishes r s₀ s₁) (cuts r s₀ s₁ hdr.ce_echo) parent.key.time_ns
    stands.ready finishes_live cuts_live
  obtain ⟨rfl, rfl⟩ := prior_same acted.prior first counting
  obtain ⟨e, y, ends, feeds⟩ := action_calls acted.action finishes_apart
  have ctrl₁ : r₁.controller = c' := by obtain ⟨⟨_, _, eq⟩, -⟩ := same; rw [eq]
  have pacer₁ : r₁.pacer = r.pacer := by obtain ⟨⟨_, _, eq⟩, -⟩ := same; rw [eq]
  have mode₁ : enabled r₁ = enabled r := by obtain ⟨⟨_, _, eq⟩, -⟩ := same; rw [eq]; rfl
  have old : u.old_snd_una = r.snd_una := old
  have done₀ := complete_bytes stands.inv
  have done₁ : r.pacer.total_bytes.val ≤ r₁.snd_una.val ↔ _ := pacer₁ ▸ complete_bytes inv
  have alive : totalPackets r.pacer.mtu_bytes.val r.pacer.total_bytes.val ≤ s₁.una_ord.val → s₁.exhausted = false := fun full =>
    Bool.eq_false_iff.mpr fun yes => by have := (inv.facts.ended yes).2.2.2; rw [pacer₁] at this; omega
  have crossing : (decide (r.snd_una.val < r.pacer.total_bytes.val) && decide (r.pacer.total_bytes.val ≤ r₁.snd_una.val) &&
      enabled r) = finishes r s₀ s₁ := by
    unfold finishes ended
    rw [Bool.eq_iff_iff]
    simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true', Bool.or_eq_false_iff, decide_eq_false_iff_not, Bool.or_eq_true,
      done₁, ← Nat.not_le, done₀]
    constructor
    · rintro ⟨⟨a, b⟩, c⟩
      exact ⟨⟨⟨a, by rw [← up]; exact alive b⟩, .inl b⟩, c⟩
    · rintro ⟨⟨⟨a, a'⟩, b⟩, c⟩
      exact ⟨⟨a, b.resolve_right (by rw [up, a']; simp)⟩, c⟩
  obtain ⟨⟨r₂, s₂, froze⟩, step, run⟩ := ran run
  have step : r₂ = r₁ ∧ s₂ = s₁ ∧ froze = finishes r s₀ s₁ := by
    rw [← crossing, ← mode₁]
    simp only [uses_dcqcn, old, ge_iff_le, UScalar.le_equiv, UScalar.lt_equiv] at step
    by_cases a : r.snd_una.val < r.pacer.total_bytes.val
    · by_cases b : r.pacer.total_bytes.val ≤ r₁.snd_una.val <;> simp only [a, b, ite_true, ite_false, bind_ok] at step <;>
        cases CardProof.same step <;> simp [a, b]
    · simp only [a, ite_false] at step
      cases CardProof.same step
      simp [a]
  obtain ⟨rfl, rfl, rfl⟩ := step
  simp only [uncurry_apply_pair] at run
  obtain ⟨⟨r₃, x₃⟩, step, run⟩ := ran run
  have step : r₃ = { r₂ with controller := e } ∧ x₃ = y := by
    cases on : finishes r s₀ s₂ <;> simp only [on, Bool.false_eq_true, ite_true, ite_false] at ends step
    · cases CardProof.same step
      exact ⟨by rw [ends.1, ← ctrl₁], ends.2.symm⟩
    · obtain ⟨b, call, one, two, three, -⟩ := ends
      simp only [ctrl₁, call, bind_ok, uncurry_apply_pair, one, two, three] at step
      cases CardProof.same step
      exact ⟨rfl, rfl⟩
  obtain ⟨rfl, rfl⟩ := step
  simp only [uncurry_apply_pair] at run
  obtain ⟨⟨r₄, s₄, fed⟩, step, run⟩ := ran run
  have step : r₄ = { r₂ with controller := e } ∧ s₄ = s₂ ∧ fed = cuts r s₀ s₂ hdr.ce_echo := by
    have complete : is_complete { r₂ with controller := e } s₂ =
        ok (decide (totalPackets r.pacer.mtu_bytes.val r.pacer.total_bytes.val ≤ s₂.una_ord.val)) := by
      rw [← pacer₁]
      exact (rfl : _ = is_complete r₂ s₂).trans (complete_spec inv)
    have open' : ended r s₂ = false → ended r s₀ = false := by
      rw [ended_off, ended_off, up]
      exact fun h => ⟨by omega, h.2⟩
    obtain ⟨a, b, both⟩ := echo_call complete step
    refine ⟨a, b, both.trans ?_⟩
    rw [show enabled { r₂ with controller := e } = enabled r from mode₁]
    unfold cuts
    cases live : ended r s₂
    · rw [open' live]
      obtain ⟨more, up'⟩ := ended_off.mp live
      simp [Nat.not_le.mpr more, up', Bool.and_comm]
    · rcases (ended_iff r s₂).mp live with all | gone
      · simp [all]
      · simp [gone]
  obtain ⟨rfl, rfl, rfl⟩ := step
  simp only [uncurry_apply_pair] at run
  obtain ⟨⟨r₅, x₅⟩, step, run⟩ := ran run
  have step : r₅ = { r₂ with controller := d } ∧ x₅ = k := by
    cases on : cuts r s₀ s₄ hdr.ce_echo <;> simp only [on, Bool.false_eq_true, ite_true, ite_false] at feeds step
    · cases CardProof.same step
      exact ⟨by rw [feeds.1], feeds.2.symm⟩
    · obtain ⟨b, call, one, two, three, -⟩ := feeds
      simp only [call, bind_ok, uncurry_apply_pair, one, two, three] at step
      cases CardProof.same step
      exact ⟨rfl, rfl⟩
  obtain ⟨rfl, rfl⟩ := step
  simp only [uncurry_apply_pair] at run
  -- the row of the controller
  obtain ⟨⟨r₆, line⟩, step, run⟩ := ran run
  have step : r₆ = { r₂ with controller := d } ∧ line = controlRow parent.key node packet.flow full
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
  obtain ⟨-, stands', here, after, reacts⟩ := reacted_spec stands inv cursor same rise acted decided
  have mtu : r₇.pacer.mtu_bytes = r.pacer.mtu_bytes := by rw [reacts.moved.sender]
  have total : r₇.pacer.total_bytes = r.pacer.total_bytes := by rw [reacts.moved.sender]
  obtain ⟨bytes, sized, size⟩ := size_of_ord_refines r.pacer.mtu_bytes r.pacer.total_bytes u.trigger_ord
    (packet_start stands.inv.facts.mtu (by have := stands.inv.facts.high; omega)).le
  -- the end of a stage
  obtain ⟨⟨g₃, r₈, s₅, ended'⟩, step, rest⟩ := ran run
  simp only [uncurry_apply_pair] at rest
  have step : g₃ = g₂ ∧ r₈ = r₇ ∧ s₅ = s₄ ∧ ended' = if stage = true ∧ r.snd_una.val < r.pacer.total_bytes.val ∧
      r.pacer.total_bytes.val ≤ r₇.snd_una.val then some (r₇.snd_una, s₄.first_send_time_ns.getD 0#u64, bytes) else none := by
    rw [old] at step
    split at step
    · rename_i before'
      have before' : r.snd_una.val < r.pacer.total_bytes.val := before'
      split at step
      · rename_i after'
        have after' : r.pacer.total_bytes.val ≤ r₇.snd_una.val := after'
        cases stage
        · simp only [Bool.false_eq_true, ite_false, bind_ok, uncurry_apply_pair] at step
          cases CardProof.same step
          simp
        · simp only [ite_true, mtu, total, sized, bind_ok] at step
          cases first' : s₄.first_send_time_ns <;> simp only [first', bind_ok, uncurry_apply_pair] at step <;>
            cases CardProof.same step <;>
            exact ⟨rfl, rfl, by rw [← first'], by simp [before', after']⟩
      · rename_i after'
        have after' : ¬r.pacer.total_bytes.val ≤ r₇.snd_una.val := after'
        simp only [bind_ok, uncurry_apply_pair] at step
        cases CardProof.same step
        simp [after']
    · rename_i before'
      have before' : ¬r.snd_una.val < r.pacer.total_bytes.val := before'
      cases CardProof.same step
      simp [before']
  obtain ⟨rfl, rfl, rfl, stage'⟩ := step
  -- the row of the sender
  have result : control = none ∧ out.timers = ⟨u.superseded_deadline_ns, u.armed_deadline_ns, found⟩ ∧ out.completed_stage = ended' ∧
      out.dcqcn = controlRow parent.key node packet.flow full (cuts r s₀ s₅ hdr.ce_echo) (finishes r s₀ s₅) parent.key.time_ns
        r.controller d x₅ ∧ g' = g₃ ∧ r' = r₈ ∧ s' = s₅ ∧
      Rowed full out.record fun x => Shows x parent.key node packet.flow .Ack priority g r s₀ g₃ r₈ s₅ (some hdr) none
        (some hdr.ce_echo) none none := by
    cases full <;> simp only [Bool.false_eq_true, ite_true, ite_false] at seen
    · subst seen
      cases CardProof.same rest
      exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    · obtain ⟨v, rfl, view⟩ := seen
      obtain ⟨w, made, rest⟩ := ran rest
      obtain ⟨m, wrote, rest⟩ := ran rest
      cases CardProof.same rest
      refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_⟩
      obtain ⟨x, rfl, shows⟩ := written_spec (row := m) stands' view (by rw [made, bind_ok]; exact wrote)
      exact ⟨x, rfl, shows⟩
  obtain ⟨gone, timers, stage'', line, rfl, rfl, rfl, row⟩ := result
  refine ⟨gone, stands', x₅, ⟨far ▸ Int.natCast_nonneg _, ?_, by rw [timers]; exact reacts, by rw [here]; exact line, row, bytes, size.trans (by rw [trig]; rfl), by rw [stage'', stage']⟩⟩
  have same : conf r s₀ = conf { r with controller := c' } s₀ := by
    simp [conf, selectiveConfig, senderConfig, prior₀.config]
  have state := (congrArg (fun q => applyAck q parent.key.time_ns.val (ackOf r hdr) (selectiveSenderState g r s₀)) same).trans state
  rw [onAck, state, Option.map_some, after, timers]
  rfl

end SelectiveProof
