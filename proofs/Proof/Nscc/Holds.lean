import Proof.Nscc.Sender
import Proof.Selective.Control

/-!
# A sender with NSCC between two of its steps

`Holds` is what `SelectiveProof.Stands` is for a sender without NSCC. The difference is the rule of what the sender can do: with NSCC
the congestion window counts too, and it holds back a repair as well as a new packet. So a sender with NSCC does not satisfy
`SelectiveProof.Stands`, whose rule has no congestion window. The other facts are the same.

The rate of the pacer is the rate of the link, and the DCQCN controller of the pair never changes.
-/

namespace NsccProof

open Aeneas Aeneas.Std Result Protocols RustTime RustTime.event RustTime.image RustTime.roce_selective
open SelectiveSpec (mem isSortedNodup sizeOfOrd totalPackets SelectiveSenderState isComplete hasSendWork)
open SelectiveProof (SenderInv sliceSet selectiveConfig selectiveSenderState conf CursorLeMin facts_iff Settled Moved Applied applied)
open RoceProof (senderConfig rate Ready enabled Prior prior_refines)
open CardProof (ran pacerOf Kept)

/-- **What holds of a sender with NSCC between two of its steps.** `q` is the sender of the specification. -/
structure Holds (g : FlowGeneratorState) (r : RoceGenerator) (s : RoceSelectiveSenderState) (n : nscc.NsccSender)
    (bytes budget : Nat) (q : NsccSpec.Sender) : Prop where
  kind : g.kind = .Roce r
  stands : Stands g r s n bytes budget q
  few : budget < mostEvents
  cursor : CursorLeMin s
  ready : Ready r
  mode : r.congestion_control = .Nscc
  window : r.window_bytes = 0#u64
  line : r.controller.current_rate_bps.val = n.config.link_bps.val
  kept : Kept (NsccSpec.need (conf r s) (configOf n.config) q) g.next_emission r.pacer_armed
  outstanding : g.feedback.outstanding_bytes.val = g.bytes_emitted.val - r.snd_una.val
  unacknowledged : g.feedback.unacknowledged_bytes = g.feedback.outstanding_bytes

variable {g g' : FlowGeneratorState} {r r₁ r' : RoceGenerator} {s s' : RoceSelectiveSenderState} {n n' : nscc.NsccSender}
  {bytes budget : Nat} {q : NsccSpec.Sender}

/-! ## The DCQCN controller of such a pair -/

theorem Holds.off (h : Holds g r s n bytes budget q) : enabled r = false := by
  simp [enabled, senderConfig, h.mode]

/-- `dcqcn_materialize` does nothing. -/
theorem quiet {halt : Bool} {now : U64} {a : dcqcn.DcqcnAdvance} {c : dcqcn.DcqcnController}
    (ready : Ready r) (off : enabled r = false) (prior : Prior halt r now a c) : c = r.controller ∧ a = DcqcnProof.zeroAdvance :=
  prior.off (.inr (ready.fixed off))

/-- `pfc::host::phase_one` does nothing either. -/
theorem phase_quiet {parent : Event} {id : FlowId} {full frozen : Bool} {row : Option dcqcn.DcqcnTransitionRecord}
    {d : dcqcn.DcqcnController} (ready : Ready r) (off : enabled r = false)
    (run : scalar.pfc.host.phase_one parent id full frozen r.controller = ok (row, d)) : d = r.controller := by
  obtain ⟨a, c, prior⟩ := prior_refines frozen r (core.num.U64.saturating_add parent.key.time_ns 1#u64) ready
  obtain ⟨rfl, -⟩ := quiet ready off prior
  simp only [scalar.pfc.host.phase_one, lift, bind_ok] at run
  rcases prior.run with ⟨call, -⟩ | call
  · rw [call] at run
    simp only [bind_ok] at run
    exact ((Prod.mk.injEq ..).mp (CardProof.same run)).2.symm
  · rw [call] at run
    simp only [bind_ok, uncurry_apply_pair] at run
    split at run
    · obtain ⟨changed, -, run⟩ := ran run
      split at run
      · obtain ⟨_, -, run⟩ := ran run
        exact ((Prod.mk.injEq ..).mp (CardProof.same run)).2.symm
      · exact ((Prod.mk.injEq ..).mp (CardProof.same run)).2.symm
    · exact ((Prod.mk.injEq ..).mp (CardProof.same run)).2.symm

/-! ## The rule of what the sender can do -/

/-- Neither the pacer nor the time of the last frame is part of what a sender needs. -/
theorem need_of (c : SelectiveSpec.Config) (k : NsccSpec.Config) (x : NsccSpec.Sender) (p : LeanGuard.Days.Turn.Pacer) :
    NsccSpec.need c k { x with recovery.pacer := p } = NsccSpec.need c k x := rfl

/-- The need depends on the recovery and on the controller only. -/
theorem need_records (c : SelectiveSpec.Config) (k : NsccSpec.Config) (x y : NsccSpec.Sender) (e : x.recovery = y.recovery)
    (e' : x.control = y.control) : NsccSpec.need c k x = NsccSpec.need c k y := by
  unfold NsccSpec.need; rw [e, e']

/-- Who has the need `exhausted` has given up. -/
theorem need_exhausted (h : Stands g r s n bytes budget q) :
    NsccSpec.need (conf r s) (configOf n.config) q = .exhausted ↔ s.exhausted = true := by
  have open' := h.recovered.facts.ended
  have gone : (selectiveSenderState g r s).exhausted = s.exhausted := rfl
  have whole : isComplete (conf r s) (selectiveSenderState g r s) =
      decide (totalPackets r.pacer.mtu_bytes.val r.pacer.total_bytes.val ≤ s.una_ord.val) := rfl
  unfold NsccSpec.need
  rw [h.recovery]
  dsimp only
  rw [gone, whole]
  cases on : s.exhausted
  · split
    · simp
    · simp only [Bool.false_eq_true, ite_false]
      split <;> simp
  · have := (open' on).2.2.2
    rw [ite_eq_right (by simp; omega)]
    simp

/-- A sender that can go on is not at its end. -/
theorem need_live (h : Stands g r s n bytes budget q)
    (which : NsccSpec.need (conf r s) (configOf n.config) q = .rest ∨ NsccSpec.need (conf r s) (configOf n.config) q = .send) :
    s.una_ord.val < totalPackets r.pacer.mtu_bytes.val r.pacer.total_bytes.val ∧ s.exhausted = false := by
  constructor
  · by_contra done
    have : NsccSpec.need (conf r s) (configOf n.config) q = .finished := by
      unfold NsccSpec.need
      rw [h.recovery]
      exact ite_eq_left (decide_eq_true (Nat.le_of_not_lt done))
    rw [this] at which
    rcases which with x | x <;> cases x
  · have ended := need_exhausted h
    rcases which with x | x <;> rw [x] at ended <;> simpa using ended

theorem need_more {c : SelectiveSpec.Config} {k : NsccSpec.Config} {x : NsccSpec.Sender}
    (more : isComplete c x.recovery = false) (up : x.recovery.exhausted = false) :
    NsccSpec.need c k x = .rest ∨ NsccSpec.need c k x = .send := by
  unfold NsccSpec.need
  dsimp only
  rw [more, up]
  simp only [Bool.false_eq_true, ite_false]
  split <;> simp

/-- A sender that is not at its end has not finished, and its tick shows in its status. -/
theorem Holds.live (h : Holds g r s n bytes budget q)
    (more : s.una_ord.val < totalPackets r.pacer.mtu_bytes.val r.pacer.total_bytes.val) (up : s.exhausted = false) :
    g.next_emission.status ≠ .Finished ∧ (r.pacer_armed = true → g.next_emission.status = .Scheduled) :=
  h.kept.live (need_more (by rw [h.stands.recovery]; exact decide_eq_false (Nat.not_le.mpr more)) (by rw [h.stands.recovery]; exact up))

/-- **A sender that waits has a packet to send, and the congestion window has room for it.** So the card can always serve it. -/
theorem Holds.can_send (h : Holds g r s n bytes budget q) (waits : q.recovery.pacer = .waiting) :
    NsccSpec.need (conf r s) (configOf n.config) q = .send := by
  have fits := h.kept.fits
  rw [h.stands.recovery] at waits
  simp only [selectiveSenderState] at waits
  generalize NsccSpec.need (conf r s) (configOf n.config) q = k at fits
  cases armed : r.pacer_armed <;> cases status : g.next_emission.status <;> cases ended : s.exhausted <;> cases k <;>
    simp_all [pacerOf, LeanGuard.Days.Turn.Pacer.Fits]

/-- The window of selective recovery is open too: the pair has none of its own, and the reorder window is part of the rule. -/
theorem Holds.open_ (h : Holds g r s n bytes budget q) (sends : NsccSpec.need (conf r s) (configOf n.config) q = .send) :
    SelectiveSpec.selectiveWindowBound (conf r s) (rate r) (selectiveSenderState g r s) = false ∧
      NsccSpec.canSend (configOf n.config) q.control = true := by
  unfold NsccSpec.need at sends
  rw [h.stands.recovery] at sends
  dsimp only at sends
  split at sends
  · cases sends
  split at sends
  · cases sends
  split at sends
  · cases sends
  rename_i free
  simp only [Bool.or_eq_true, not_or, Bool.not_eq_true, Bool.not_eq_false', Bool.and_eq_false_iff,
    decide_eq_false_iff_not] at free
  obtain ⟨⟨-, can⟩, room⟩ := free
  have none_ : (conf r s).sender.windowBytes = 0 := by
    show r.window_bytes.val = 0
    rw [h.window]; rfl
  refine ⟨?_, can⟩
  unfold SelectiveSpec.selectiveWindowBound SelectiveSpec.freshWindowBound LeanGuard.Days.Roce.window
  rw [none_]
  rcases room with some_ | wide
  · simp [some_]
  · simp only [ite_true, Option.any_none, Bool.or_false, decide_eq_false wide, Bool.and_false]

/-! ## The end of a step -/

/-- The same sender with another pacer, another DCQCN controller or another generator: NSCC sees none of these. -/
theorem Stands.move (h : Stands g r s n bytes budget q) (inv : SenderInv g' r' s) (mtu : r'.pacer.mtu_bytes = r.pacer.mtu_bytes) :
    Stands g' r' s n bytes budget { q with recovery := selectiveSenderState g' r' s } := by
  refine ⟨inv, h.good, h.mtu.trans mtu.symm, rfl, h.control, h.room, h.rings, ?_⟩
  have known := h.known
  rw [h.recovery] at known
  exact known

/-- **The end of a step is `settle`.** `was`: the sender had given up before the step. `q` has the controller and the records after
the step. The pacer is the one from before the step, or it rests. -/
theorem settled_spec {was : Bool} {by_ stop : U64} {tick : Option U64} {control : Option nscc.NsccSender}
    (stands : Stands g r s n bytes budget q) (few : budget < mostEvents) (cursor : CursorLeMin s) (ready : Ready r)
    (mode : r.congestion_control = .Nscc) (window : r.window_bytes = 0#u64)
    (line : r.controller.current_rate_bps.val = n.config.link_bps.val) (sticks : was = true → s.exhausted = true)
    (live : s.una_ord.val < totalPackets r.pacer.mtu_bytes.val r.pacer.total_bytes.val → s.exhausted = false →
      g.next_emission.status ≠ .Finished ∧ (r.pacer_armed = true → g.next_emission.status = .Scheduled))
    (run : scalar.selective.settle g r s (some n) by_ stop = ok (.Ok tick, g', r', control)) :
    let before := { q with recovery.pacer := pacerOf was g.next_emission r.pacer_armed }
    let after := NsccSpec.settle (conf r s) (configOf n.config) by_.val stop.val before
    control = some n ∧ Holds g' r' s n bytes budget after ∧
      tick.map (·.val) = before.recovery.pacer.scheduled after.recovery.pacer ∧ Settled g r s g' r' := by
  intro before after
  obtain ⟨k, asked, alike⟩ := need_refines SelectiveSpec.minAckSizeBytes stands few
  obtain ⟨rfl, state, kept, timer, settled⟩ := SelectiveProof.settle_by SelectiveSpec.minAckSizeBytes stands.recovered
    (control := some n) ⟨k, asked, alike⟩ (need_exhausted stands) (need_live stands) sticks live run
  have ctrl : r'.controller = r.controller := by rw [settled.sender]
  have una : r'.snd_una = r.snd_una := by rw [settled.sender]
  have cfg : conf r' s = conf r s := by rw [settled.sender]; rfl
  have pace : rate r = (configOf n.config).linkBps := line
  have inv : SenderInv g' r' s := by
    rw [settled.sender, settled.generator]
    exact facts_iff.mpr {stands.recovered.facts with}
  have moved := stands.move inv (by rw [settled.sender])
  have here : after = { q with recovery := selectiveSenderState g' r' s } := by
    show NsccSpec.settle _ _ _ _ { q with recovery.pacer := _ } = _
    rw [state]
    obtain ⟨old, _, _⟩ := q
    obtain rfl : old = selectiveSenderState g r s := stands.recovery
    unfold NsccSpec.settle
    dsimp only
    rw [← pace]
    rfl
  have same : NsccSpec.need (conf r' s) (configOf n.config) after = NsccSpec.need (conf r s) (configOf n.config) q := by
    rw [cfg]; exact need_of _ _ q _
  refine ⟨rfl, ⟨by rw [settled.generator], here ▸ moved, few, cursor, ?_, by rw [settled.sender]; exact mode,
    by rw [settled.sender]; exact window, by rw [ctrl]; exact line, by rw [same]; exact kept, ?_, by rw [settled.generator]⟩, ?_, settled⟩
  · exact ready.follows (by rw [settled.sender]; rfl) ctrl rfl ready.alpha ready.dormant ready.fixed
  · rw [settled.outstanding, una, show g'.bytes_emitted = g.bytes_emitted by rw [settled.generator]]
  · rw [timer, here]

/-- **The end of a reply and of a timeout.** The step has changed `r` to `r₁`, `s` to `s'`, and the controller to `n'`. `q'` has the
recovery before the end of the step (`applied`), the controller and the records. -/
theorem reacted_spec {by_ stop : U64} {tick : Option U64} {control : Option nscc.NsccSender} {budget' : Nat}
    {state : NsccSpec.State} {records : List (Nat × NsccSpec.SendRecord)} (h : Holds g r s n bytes budget q)
    (after : Stands g r₁ s' n' bytes budget' ⟨selectiveSenderState g r₁ s', state, records⟩) (few : budget' < mostEvents)
    (config : n'.config = n.config) (cursor : CursorLeMin s') (same : Applied r r₁ s s')
    (rise : s.una_ord.val ≤ s'.una_ord.val)
    (run : scalar.selective.settle g r₁ s' (some n') by_ stop = ok (.Ok tick, g', r', control)) :
    let q' := NsccSpec.settle (conf r s) (configOf n.config) by_.val stop.val ⟨applied g r s r₁ s', state, records⟩
    control = some n' ∧ Holds g' r' s' n' bytes budget' q' ∧
      tick.map (·.val) = q.recovery.pacer.scheduled q'.recovery.pacer ∧ Moved g r s g' r' s' := by
  obtain ⟨⟨u, w, sender⟩, ⟨_, _, _, _, _, _, _, _, _, sel⟩, sticks⟩ := same
  have ctrl : r₁.controller = r.controller := by rw [sender]
  have cfg : conf r₁ s' = conf r s := by rw [sender, sel]; rfl
  have live : s'.una_ord.val < totalPackets r₁.pacer.mtu_bytes.val r₁.pacer.total_bytes.val → s'.exhausted = false →
      g.next_emission.status ≠ .Finished ∧ (r₁.pacer_armed = true → g.next_emission.status = .Scheduled) := by
    intro more up
    have flat : r₁.pacer = r.pacer ∧ r₁.pacer_armed = r.pacer_armed := by rw [sender]; exact ⟨rfl, rfl⟩
    rw [flat.2]
    rw [flat.1] at more
    exact h.live (by omega) (Bool.eq_false_iff.mpr fun yes => by rw [sticks yes] at up; cases up)
  obtain ⟨rfl, holds, timer, settled⟩ := settled_spec after few cursor
    (h.ready.follows (by rw [sender]; rfl) ctrl rfl h.ready.alpha h.ready.dormant h.ready.fixed)
    (by rw [sender]; exact h.mode) (by rw [sender]; exact h.window) (by rw [ctrl, config]; exact h.line) sticks live run
  have before : ({ selectiveSenderState g r₁ s' with pacer := pacerOf s.exhausted g.next_emission r₁.pacer_armed } :
      SelectiveSenderState) = applied g r s r₁ s' := by
    rw [show r₁.pacer_armed = r.pacer_armed by rw [sender]]; rfl
  dsimp only at holds timer
  rw [before, cfg, config] at holds timer
  refine ⟨rfl, holds, ?_, ⟨?_, by rw [settled.sender, ctrl], ?_, by rw [sel]; exact ⟨rfl, rfl, rfl⟩, settled.departure⟩⟩
  · rw [timer, h.stands.recovery, show r₁.pacer_armed = r.pacer_armed by rw [sender]]; rfl
  · rw [settled.sender, sender]
  · rw [settled.generator]

end NsccProof
