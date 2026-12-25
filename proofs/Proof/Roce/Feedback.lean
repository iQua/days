import Proof.Roce.Control
import Proof.Roce.Stands

/-!
# An ACK or a NACK at a sender with Go-back-N

`qp::feedback` is `onFeedback` of the specification, together with `control` for the rate.
-/

namespace RoceProof

open Aeneas Aeneas.Std Result RustTime RustTime.event RustTime.image LeanGuard.Days LeanGuard.Days.Roce
open CardProof (ran)

variable {g g' : FlowGeneratorState} {r r' : RoceGenerator}

/-- The generator has counted one more reply. -/
def note (g : FlowGeneratorState) (n : U64) : FlowGeneratorState := { g with feedback := { g.feedback with arrivals := n } }

/-- `qp::note_feedback` -/
theorem note_spec {node : NodeId} (run : scalar.qp.note_feedback g node = ok (.Ok (), g')) :
    ∃ n, g' = note g n ∧ n.val = g.feedback.arrivals.val + 1 := by
  unfold scalar.qp.note_feedback at run
  sum run as n value
  cases CardProof.same run
  exact ⟨n, rfl, value⟩

theorem Stands.noted (h : Stands g r) (n : U64) : Stands (note g n) r := ⟨h.kind, h.order, h.ready, h.kept, h.outstanding, h.unacknowledged⟩

/-- What a reply changes in the Rust sender before it looks at its next turn. -/
structure Moves (g : FlowGeneratorState) (r : RoceGenerator) (ack now : U64) (nack : Bool) (superseded timer : Option U64)
    (r' : RoceGenerator) : Prop where
  bound : ack.val ≤ g.bytes_emitted.val
  sender : r' = { r with next_psn := r'.next_psn, snd_una := r'.snd_una, rto_deadline_ns := r'.rto_deadline_ns }
  una : r'.snd_una.val = max r.snd_una.val ack.val
  state : senderState g r' = if fresh (senderState g r) ack.val nack then
      advance (senderConfig r) now.val ack.val nack (senderState g r) else senderState g r
  timers : (⟨superseded.map (·.val), timer.map (·.val)⟩ : RoceSpec.Replacement) =
    RoceSpec.replace (senderConfig r) (senderState g r) ack.val now.val nack
  quiet : Quiet g r → Quiet g r'

theorem fresh_iff (s : SenderState) (ack : Nat) (nack : Bool) :
    fresh s ack nack = true ↔ s.sndUna < ack ∨ nack = true ∧ ack = s.sndUna := by simp [fresh]

/-- The part of `qp::acknowledge` that a fresh reply runs. -/
private theorem moved {packet : PacketDescriptor} {ack now : U64} {nack : Bool} {superseded timer : Option U64}
    (bound : ack.val ≤ g.bytes_emitted.val) (new : fresh (senderState g r) ack.val nack = true)
    (run : (do
      let i ← lift (core.cmp.impls.OrdU64.max r.snd_una ack)
      let i1 ← lift (core.cmp.impls.OrdU64.max r.next_psn i)
      let i2 ← if nack then ok i else ok i1
      if r.rto_ns != 0#u64 then do
        let superseded_ns ← if r.snd_una < g.bytes_emitted then ok (some r.rto_deadline_ns) else ok none
        if i < g.bytes_emitted then do
          let o ← lift (U64.checked_add now r.rto_ns)
          let res ← core.option.Option.ok_or o (scalar.ExecutionError.GeneratorTimeOverflow packet.flow)
          let cf ← core.result.Result.Insts.CoreOpsTry.branch res
          match cf with
          | core.ops.control_flow.ControlFlow.Continue val =>
            ok (core.result.Result.Ok (superseded_ns, some val), g,
              { r with next_psn := i2, snd_una := i, rto_deadline_ns := val })
          | core.ops.control_flow.ControlFlow.Break residual => do
            let r1 ← core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
              ((Option Std.U64) × (Option Std.U64)) (core.convert.FromSame scalar.ExecutionError) residual
            ok (r1, g, { r with next_psn := i2, snd_una := i })
        else ok (core.result.Result.Ok (superseded_ns, none), g, { r with next_psn := i2, snd_una := i, rto_deadline_ns := 0#u64 })
      else ok (core.result.Result.Ok (none, none), g, { r with next_psn := i2, snd_una := i })) =
      ok (.Ok (superseded, timer), g', r')) : g' = g ∧ Moves g r ack now nack superseded timer r' := by
  have none_ : r.rto_ns != 0#u64 ↔ r.rto_ns.val ≠ 0 := by simp [UScalar.eq_equiv]
  obtain ⟨i, e, run⟩ := ran run
  cases CardProof.same e
  obtain ⟨i1, e, run⟩ := ran run
  cases CardProof.same e
  have una : (core.cmp.impls.OrdU64.max r.snd_una ack).val = max r.snd_una.val ack.val := by simp [core.cmp.impls.OrdU64.max_val]
  have next : (core.cmp.impls.OrdU64.max r.next_psn (core.cmp.impls.OrdU64.max r.snd_una ack)).val =
      max r.next_psn.val (max r.snd_una.val ack.val) := by simp [core.cmp.impls.OrdU64.max_val]
  generalize core.cmp.impls.OrdU64.max r.next_psn (core.cmp.impls.OrdU64.max r.snd_una ack) = i1 at next run
  generalize core.cmp.impls.OrdU64.max r.snd_una ack = i at una next run
  have cursor : ∃ i2, (if nack then ok i else ok i1 : Result U64) = ok i2 ∧
      i2.val = if nack then max r.snd_una.val ack.val else max r.next_psn.val (max r.snd_una.val ack.val) := by
    cases nack
    · exact ⟨i1, rfl, next⟩
    · exact ⟨i, rfl, una⟩
  obtain ⟨i2, pick, cursor⟩ := cursor
  obtain ⟨i3, e, run⟩ := ran run
  cases CardProof.same (e.symm.trans pick)
  have top : max r.snd_una.val ack.val = ack.val := by
    have new : r.snd_una.val < ack.val ∨ ack.val = r.snd_una.val := ((fresh_iff _ _ _).mp new).imp id (·.2)
    clear cursor
    omega
  have state : ∀ (deadline : U64) (timer : Option Nat),
      (if r.rto_ns.val ≠ 0 ∧ i.val < g.bytes_emitted.val then some deadline.val else none) = timer →
      timer = (if r.rto_ns.val ≠ 0 ∧ i.val < g.bytes_emitted.val then some (now.val + r.rto_ns.val) else none) →
      senderState g { r with next_psn := i2, snd_una := i, rto_deadline_ns := deadline } =
        advance (senderConfig r) now.val ack.val nack (senderState g r) := by
    intro deadline timer h h'
    have h := h.trans h'
    rw [una, top] at h
    rw [top] at cursor
    simp only [senderState, advance, senderConfig, una, top, cursor, h, bne_iff_ne, ne_eq, Bool.and_eq_true, decide_eq_true_eq]
  split at run
  · rename_i on
    have on := none_.mp on
    obtain ⟨old, first, run⟩ := ran run
    have old_ : old.map (·.val) = (senderState g r).rtoDeadlineNs := by
      split at first <;> cases CardProof.same first
      · rename_i before; exact (ite_eq_left (show r.rto_ns.val ≠ 0 ∧ r.snd_una.val < g.bytes_emitted.val from ⟨on, before⟩)).symm
      · rename_i before; exact (ite_eq_right (fun h => before h.2)).symm
    split at run
    · rename_i more
      have more : i.val < g.bytes_emitted.val := more
      sum run as due value
      cases CardProof.same run
      refine ⟨rfl, bound, rfl, una, ?_, ?_, fun _ => quiet_live on more⟩
      · rw [ite_eq_left new]
        exact state _ _ (ite_eq_left ⟨on, more⟩) (by rw [ite_eq_left ⟨on, more⟩, value])
      · rw [una, top] at more
        simp only [RoceSpec.replace, new, ite_true, old_, Option.map_some, value]
        rw [ite_eq_left (show (senderConfig r).rtoNs ≠ 0 ∧ ack.val < (senderState g r).bytesEmitted from ⟨on, more⟩)]
        rfl
    · rename_i more
      have more : ¬i.val < g.bytes_emitted.val := more
      cases CardProof.same run
      refine ⟨rfl, bound, rfl, una, ?_, ?_, fun _ _ => rfl⟩
      · rw [ite_eq_left new]
        exact state _ _ (ite_eq_right (fun h => more h.2)) (by rw [ite_eq_right (fun h => more h.2)])
      · rw [una, top] at more
        simp only [RoceSpec.replace, new, ite_true, old_, Option.map_none]
        rw [ite_eq_right (show ¬((senderConfig r).rtoNs ≠ 0 ∧ ack.val < (senderState g r).bytesEmitted) from fun h => more h.2)]
  · rename_i off
    have off : r.rto_ns.val = 0 := by simpa [UScalar.eq_equiv] using off
    cases CardProof.same run
    refine ⟨rfl, bound, rfl, una, ?_, ?_, fun q => quiet_off q off rfl⟩
    · rw [ite_eq_left new]
      exact state r.rto_deadline_ns _ (ite_eq_right (fun h => h.1 off)) (by rw [ite_eq_right (fun h => h.1 off)])
    · simp only [RoceSpec.replace, new, ite_true, Option.map_none]
      rw [ite_eq_right (show ¬((senderConfig r).rtoNs ≠ 0 ∧ ack.val < (senderState g r).bytesEmitted) from fun h => h.1 off),
        show (senderState g r).rtoDeadlineNs = none from ite_eq_right (fun h => h.1 off)]

/-- **`qp::acknowledge`**: a fresh reply is `advance`, and a stale one changes nothing. -/
theorem acknowledge_spec {packet : PacketDescriptor} {ack now : U64} {nack : Bool} {superseded timer : Option U64}
    (run : scalar.qp.acknowledge g r packet ack nack now = ok (.Ok (superseded, timer), g', r')) :
    g' = g ∧ Moves g r ack now nack superseded timer r' := by
  have stale (bound : ack.val ≤ g.bytes_emitted.val) (old : fresh (senderState g r) ack.val nack = false)
      (le : ack.val ≤ r.snd_una.val) : Moves g r ack now nack none none r :=
    ⟨bound, rfl, (max_eq_left le).symm, by simp [old], by simp [RoceSpec.replace, old], id⟩
  unfold scalar.qp.acknowledge at run
  split at run
  · simp at run
  rename_i bound
  have bound : ack.val ≤ g.bytes_emitted.val := Nat.le_of_not_lt bound
  split at run
  · rename_i newer
    have newer : r.snd_una.val < ack.val := newer
    exact moved bound (by simp [fresh, senderState, newer]) run
  · rename_i older
    have older : ack.val ≤ r.snd_una.val := Nat.le_of_not_lt older
    have not_ : ¬r.snd_una.val < ack.val := Nat.not_lt.mpr older
    split at run
    · rename_i asks
      split at run
      · rename_i same
        subst asks
        exact moved (nack := true) bound (by simp [fresh, senderState, same]) run
      · rename_i other
        have other : ack.val ≠ r.snd_una.val := fun h => other (UScalar.eq_of_val_eq h)
        cases CardProof.same run
        exact ⟨rfl, stale bound (by simp [fresh, senderState, not_, other]) older⟩
    · rename_i asks
      cases CardProof.same run
      exact ⟨rfl, stale bound (by simp [fresh, senderState, not_, asks]) older⟩

/-! ## The whole reply -/

private theorem uses_dcqcn (a : RoceGenerator) :
    RoceCongestionControl.Insts.CoreCmpPartialEqRoceCongestionControl.eq a.congestion_control .Dcqcn = ok (enabled a) := by
  cases ha : a.congestion_control <;> simp [enabled, senderConfig, ha,
    RoceCongestionControl.Insts.CoreCmpPartialEqRoceCongestionControl.eq, RoceCongestionControl.read_discriminant]

private theorem freeze_test (h : RoceAckHeader) (j : FlowGeneratorState) (a : RoceGenerator)
    (una : a.snd_una.val = frontier r h) (mode : enabled a = enabled r) :
    (if r.snd_una < r.pacer.total_bytes then do
      let b ← if a.snd_una >= r.pacer.total_bytes then
        RoceCongestionControl.Insts.CoreCmpPartialEqRoceCongestionControl.eq a.congestion_control .Dcqcn else ok false
      ok (j, a, b)
    else ok (j, a, false)) = ok (j, a, freeze r h) := by
  simp only [freeze, uses_dcqcn a, mode, ge_iff_le, UScalar.le_equiv, UScalar.lt_equiv, una]
  split_ifs <;> simp_all

private theorem feed_test (h : RoceAckHeader) (a : RoceGenerator)
    (una : a.snd_una.val = frontier r h) (mode : enabled a = enabled r) :
    (if h.ce_echo then do
      let b ← if a.snd_una < r.pacer.total_bytes then
        RoceCongestionControl.Insts.CoreCmpPartialEqRoceCongestionControl.eq a.congestion_control .Dcqcn else ok false
      ok (a, b)
    else ok (a, false)) = ok (a, feed r h) := by
  simp only [feed, uses_dcqcn a, mode, UScalar.lt_equiv, una]
  split_ifs <;> simp_all

/-- The row of the controller for a reply: one if the reply changes or freezes the controller, or if a timer has come. -/
def replyRow (node : NodeId) (parent : Event) (flow : FlowId) (full : Bool) (r : RoceGenerator) (h : RoceAckHeader)
    (d : dcqcn.DcqcnController) (k : dcqcn.DcqcnAdvance) : Option dcqcn.DcqcnTransitionRecord :=
  if full && (feed r h || freeze r h || (0 < (DcqcnProof.counts k).increaseFires + (DcqcnProof.counts k).decreaseCuts)) then
    some ⟨parent.key, node, flow, if feed r h then .Feedback else .Advance, parent.key.time_ns, k, freeze r h, r.controller, d⟩
  else none

/-- **What a reply does.** `k` counts the timers of the controller. -/
structure Replies (node : NodeId) (parent : Event) (flow : FlowId) (h : RoceAckHeader) (nack full : Bool) (stop : U64)
    (g : FlowGeneratorState) (r : RoceGenerator) (timers : scalar.qp.Timers) (row : Option dcqcn.DcqcnTransitionRecord)
    (g' : FlowGeneratorState) (r' : RoceGenerator) (k : dcqcn.DcqcnAdvance) : Prop where
  bound : h.acknowledgment.val ≤ g.bytes_emitted.val
  controller : (DcqcnProof.state r'.controller, DcqcnProof.counts k) = controlAt g r h parent.key.time_ns
  row : row = replyRow node parent flow full r h r'.controller k
  state : senderState g' r' = onFeedback (senderConfig r) (rate r') parent.key.time_ns.val h.acknowledgment.val stop.val nack
    (senderState g r)
  timeouts : (⟨timers.superseded_ns.map (·.val), timers.timer_ns.map (·.val)⟩ : RoceSpec.Replacement) =
    RoceSpec.replace (senderConfig r) (senderState g r) h.acknowledgment.val parent.key.time_ns.val nack
  tick : timers.tick_ns.map (·.val) = (senderState g r).pacer.scheduled (senderState g' r').pacer
  moved : Moved g r g' r'

/-- **`qp::feedback` is `onFeedback`**, with `control` for the rate, and the sender stands. `mark`: the reply names the end of a
packet, because the receiver takes only whole packets. -/
theorem feedback_spec {node : NodeId} {parent : Event} {packet : PacketDescriptor} {h : RoceAckHeader} {nack full : Bool}
    {stop una : U64} {timers : scalar.qp.Timers} {row : Option dcqcn.DcqcnTransitionRecord} (stands : Stands g r)
    (mark : boundary (senderConfig r) h.acknowledgment.val = true)
    (run : scalar.qp.feedback g r node parent packet h nack stop full = ok (.Ok (timers, row, una), g', r')) :
    una = r.snd_una ∧ Stands g' r' ∧ ∃ k, Replies node parent packet.flow h nack full stop g r timers row g' r' k := by
  obtain ⟨x, c, d, y, acted, control⟩ := control_refines g r h parent.key.time_ns stands.ready
  have same_test : (decide (r.snd_una ≥ r.pacer.total_bytes)) = frozen r := by simp [frozen, ge_iff_le, UScalar.le_equiv]
  unfold scalar.qp.feedback at run
  rw [same_test] at run
  -- the controller up to the present
  obtain ⟨⟨o, c'⟩, first, run⟩ := ran run
  obtain ⟨x', count, run⟩ := ran run
  have both : c' = c ∧ x' = x := by
    rcases acted.prior.run with ⟨mat, zero⟩ | mat
    · cases CardProof.same (first.symm.trans mat)
      exact ⟨rfl, by rw [zero]; exact CardProof.same (count.symm.trans DcqcnProof.default_eq)⟩
    · cases CardProof.same (first.symm.trans mat)
      exact ⟨rfl, (CardProof.same count).symm⟩
  obtain ⟨rfl, rfl⟩ := both
  -- the acknowledgment
  obtain ⟨⟨res, g₁, r₁⟩, ack, run⟩ := ran run
  pass run as both
  obtain ⟨superseded, timer⟩ := both
  obtain ⟨same, moves⟩ := acknowledge_spec ack
  obtain rfl : g = g₁ := same.symm
  have una₁ : r₁.snd_una.val = frontier r h := moves.una
  have ctrl₁ : r₁.controller = c' := by rw [moves.sender]
  have mode₁ : enabled r₁ = enabled r := by rw [moves.sender]; rfl
  simp only [uncurry] at run
  rw [freeze_test h g r₁ una₁ mode₁] at run
  simp only [bind_ok] at run
  -- the reply ends the flow, or cuts the rate, or neither
  obtain ⟨⟨r₂, x₂⟩, ends, run⟩ := ran run
  have after : ∃ e, r₂ = { r₁ with controller := e } ∧ e.config = c'.config ∧
      (if feed r h then (∃ b, e.on_feedback parent.key.time_ns = ok (b, d) ∧ Combined x₂ b y) else d = e ∧ y = x₂) := by
    have action := acted.action
    unfold Action at action
    split at action
    · rename_i done
      obtain ⟨b, call, sums⟩ := action
      simp only [done, ite_true, ctrl₁, call, bind_ok, uncurry, sums.1, sums.2.1, sums.2.2.1] at ends
      cases CardProof.same ends
      exact ⟨d, rfl, acted.fixed, by simp [exclusive done]⟩
    · rename_i done
      simp only [done, Bool.false_eq_true, ite_false] at ends
      cases CardProof.same ends
      refine ⟨c', by rw [← ctrl₁], rfl, ?_⟩
      split at action <;> rename_i cut <;> simp only [cut, ite_true, Bool.false_eq_true, ite_false] <;> exact action
  obtain ⟨e, rfl, fixed, action⟩ := after
  simp only [uncurry] at run
  rw [feed_test h { r₁ with controller := e } una₁ mode₁] at run
  simp only [bind_ok] at run
  obtain ⟨⟨r₃, x₃⟩, cuts, run⟩ := ran run
  have after : r₃ = { r₁ with controller := d } ∧ x₃ = y := by
    split at action
    · rename_i cut
      obtain ⟨b, call, sums⟩ := action
      simp only [cut, ite_true, call, bind_ok, uncurry, sums.1, sums.2.1, sums.2.2.1] at cuts
      cases CardProof.same cuts
      exact ⟨rfl, rfl⟩
    · rename_i cut
      simp only [cut, Bool.false_eq_true, ite_false] at cuts
      cases CardProof.same cuts
      obtain ⟨rfl, rfl⟩ := action
      exact ⟨rfl, rfl⟩
  obtain ⟨rfl, rfl⟩ := after
  -- the next turn
  obtain ⟨⟨res, g₂, r₄⟩, decided, run⟩ := ran run
  pass run as found
  have order := stands.order
  have cfg : senderConfig { r₁ with controller := d } = senderConfig r := by
    rw [moves.sender]
    simp [senderConfig, acted.fixed, acted.prior.config]
  have ready : Ready { r₁ with controller := d } := acted.ready stands.ready (fun yes => ((feed_iff r h).mp yes).2.2.2) cfg rfl
  have state : senderState g { r₁ with controller := d } =
      if fresh (senderState g r) h.acknowledgment.val nack then
        advance (senderConfig r) parent.key.time_ns.val h.acknowledgment.val nack (senderState g r)
      else senderState g r := by
    have same : senderConfig { r with controller := c' } = senderConfig r := by simp [senderConfig, acted.prior.config]
    have := moves.state
    rw [same] at this
    exact this
  have order₁ : Prefix (senderConfig { r₁ with controller := d }) (senderState g { r₁ with controller := d }) := by
    rw [cfg, state]
    split
    · exact order.advanced moves.bound mark
    · exact order
  have calm : r₁.snd_una.val < r₁.pacer.total_bytes.val →
      g.next_emission.status ≠ .Finished ∧ (r₁.pacer_armed = true → g.next_emission.status = .Scheduled) := by
    intro more
    have total : r₁.pacer.total_bytes = r.pacer.total_bytes := by rw [moves.sender]
    rw [show r₁.pacer_armed = r.pacer_armed by rw [moves.sender]]
    apply stands.live
    have : r₁.snd_una.val = max r.snd_una.val h.acknowledgment.val := moves.una
    rw [total] at more
    omega
  obtain ⟨stands', after, timer', settled⟩ := Stands.settled order₁ ready calm decided
  have same : r₄.controller = d := by rw [settled.sender]
  have pacer : (senderState g { r₁ with controller := d }).pacer = (senderState g r).pacer := by
    rw [state]; split <;> rfl
  -- the rows
  have result : timers = ⟨superseded, timer, found⟩ ∧ una = r.snd_una ∧ g' = g₂ ∧ r' = r₄ ∧
      row = replyRow node parent packet.flow full r h r₄.controller x₃ := by
    unfold replyRow
    simp only [scalar.dcqcn_record, bind_ok, DcqcnProof.applied_rate_change_refines] at run
    cases full
    · cases CardProof.same run
      simp
    · cases cut : feed r h <;> cases done : freeze r h <;>
        by_cases some_ : 0 < (DcqcnProof.counts x₃).increaseFires + (DcqcnProof.counts x₃).decreaseCuts <;>
        simp only [cut, done, some_, ite_true, Bool.false_eq_true, ite_false, bind_ok, decide_true, decide_false] at run <;>
        cases CardProof.same run <;> simp [some_]
  obtain ⟨rfl, rfl, rfl, rfl, rows⟩ := result
  refine ⟨rfl, stands', x₃, ⟨moves.bound, ?_, rows, ?_, moves.timers, ?_, ⟨?_, ?_, ?_, settled.departure, fun q => ?_⟩⟩⟩
  · rw [same]; exact control
  · rw [after, state, cfg, onFeedback, rate, rate, same]
  · rw [timer', pacer]
  · rw [settled.sender, moves.sender]
  · rw [same, acted.fixed, acted.prior.config]
  · rw [settled.generator]
  · have q : Quiet g { r₁ with controller := d } := moves.quiet q
    rw [settled.sender, settled.generator]
    exact q

end RoceProof
